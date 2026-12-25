-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.EC.Sampling
public import OAI.NumberTheory.RankCircuits.EC.Regular

/-!
# Maximum modulus on an open disk

The metric of a regular section is bounded by its values towards
the edge. Requires standard (good) metric in a finite world.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

open Filter Topology

lemma World.exists_between (w : World) {a b : ℝ} (ha : 0 < a) (h : a < b) :
    ∃ z, a < w.v z ∧ w.v z < b := by
  obtain ⟨c,u⟩ : ∃ c, 1 < w.v c := by
    cases w with
    | inf g => exact ⟨2,by (set_option backward.isDefEq.respectTransparency false in
                            have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                            let q3 := DFunLike.coe (v (inf g)) 2
                            have q4 := Mist.Rule.scale_row (Real.log (Mist.Rule.nat 2)) 100000
                            let q5 := Real.log q3
                            let q6 := Tropic.Step.one Mist.kit
                            let q7 := Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69314 q6)
                            let q8 := Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 q6)
                            let q9 : (Tropic.Basis Mist.kit) := { base := 9610492967, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit q5 (Real.log q6)) fun h => Real.log q6)
                                                                    (Tropic.fork Mist.kit 2 (fun h => q5) (Tropic.fork Mist.kit 3 (fun h => Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) fun h => Real.log (Mist.Rule.nat 2))))
                                                                    (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Mist.Rule.scale 69314 q6) fun h => q6) (Tropic.fork Mist.kit 7 (fun h => q7) (Tropic.fork Mist.kit 8 (fun h =>
                              Mist.Rule.scale 69315 q6) fun h => q8))) }
                            have q10 := Tropic.spot_intro Mist.kit q9 3 (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) 9610492967 rfl rfl
                            have q11 := Tropic.spot_intro Mist.kit q9 4 (Real.log (Mist.Rule.nat 2)) 9610492967 rfl rfl
                            have q12 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q10 _ _ q11 _ _ q4)
                            have q13 := Tropic.spot_intro Mist.kit q9 5 (Mist.Rule.scale 69314 q6) 9610492967 rfl rfl
                            have q14 := Tropic.spot_intro Mist.kit q9 6 q6 9610492967 rfl rfl
                            have q15 := Tropic.Lin.rscale Mist.kit q9 (Mist.Rule.scale 69314 q6) (Tropic.Pack.spot (Nat.pow 9610492967 5)) q13 q6 (Tropic.Pack.spot (Nat.pow 9610492967 6)) q14 1 69314 (Mist.Rule.scale_row q6 69314)
                            have q16 := Tropic.Lin.rzTimes Mist.kit q9 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610492967 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                              (Nat.pow 9610492967 6)) 69314))) q15 69315
                            have q17 := Tropic.spot_intro Mist.kit q9 1 (Real.log q6) 9610492967 rfl rfl
                            have q18 := Tropic.spot_intro Mist.kit q9 2 q5 9610492967 rfl rfl
                            have q19 := Tropic.spot_intro Mist.kit q9 0 (Tropic.Op.sub Mist.kit q5 (Real.log q6)) 9610492967 rfl rfl
                            have q20 := Tropic.Lin.radd _ _ _ _ q19 _ _ q17 _ _ q18 (Tropic.Op.subRow Mist.kit q5 (Real.log q6))
                            have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q20 100000) _ (Tropic.Lin.rzPlus _ _ _ q12 _ q16)
                            have q22 := Tropic.spot_intro Mist.kit q9 7 q7 9610492967 rfl rfl
                            have q23 := Tropic.Op.subRow Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69314 q6)
                            have q24 := Tropic.Lin.rzNeg Mist.kit q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610492967 7)) (Tropic.Pack.spot (Nat.pow 9610492967 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                              (Nat.pow 9610492967 3)))) (Tropic.Lin.radd _ _ _ _ q22 _ _ q13 _ _ q10 q23)
                            have q25 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q9 _ (@Tropic.Lin.rscale _ q9 _ _ (@Tropic.spot_intro _ q9 8 _ 9610492967 rfl rfl) q6 _ q14 1 69315 (@Mist.Rule.scale_row q6 69315))) 69314
                            have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q24 69315) _ q25
                            have q27 := Mist.Rule.eq_log _ (Mist.Rule.nat 2) (@inf_num g _ q2)
                            have q28 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.req _ _ _ _ q18 _ _ q11 q27) 100000
                            have q29 := Tropic.spot_intro Mist.kit q9 9 q8 9610492967 rfl rfl
                            have q30 := Tropic.spot_intro Mist.kit q9 8 (Mist.Rule.scale 69315 q6) 9610492967 rfl rfl
                            have q31 := Tropic.Op.subRow Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 q6)
                            have q32 := Tropic.Lin.rzTimes Mist.kit q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610492967 9)) (Tropic.Pack.spot (Nat.pow 9610492967 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                              (Nat.pow 9610492967 3)))) (Tropic.Lin.radd _ _ _ _ q29 _ _ q30 _ _ q10 q31) 69314
                            have q33 := Tropic.Lin.rzPlus _ _ _ q26 _ (Tropic.Lin.rzPlus _ _ _ q32 _ q28)
                            have q34 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q33)
                            have q35 := Tropic.Step.of_zero Mist.kit (Real.log q6) true Real.log_one
                            have q36 := Tropic.Lin.times Mist.kit q9 true q7 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610492967 1))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q17 q35) 100000
                            have q37 := Tropic.Lin.plus Mist.kit q9 true q7 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610492967 0)) (Tropic.Pack.spot
                              (Nat.pow 9610492967 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610492967 2)))) 100000) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                              (Nat.pow 9610492967 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610492967 4)) 100000)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                              (Nat.pow 9610492967 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610492967 6)) 69314))) 69315))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610492967 7)) (Tropic.Pack.spot (Nat.pow 9610492967 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610492967 3))))) 69315) (Tropic.Pack.times
                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610492967 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610492967 6)) 69315)))) 69314))
                              (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610492967 9)) (Tropic.Pack.spot (Nat.pow 9610492967 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                              (Nat.pow 9610492967 3)))) 69314) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610492967 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610492967 4)))) 100000)))) q34 (Tropic.Pack.times
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610492967 1))) 100000) q36
                            have q43 := Mist.Rule.eq_sign _ (Mist.Rule.nat 2) true (@inf_num g _ q2)
                            have q45 := fun (q42 : Tropic.Good Mist.kit true true q3) => have q44 := (@Iff.mp (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true (Mist.Rule.nat 2)) q43 q42 :); (Mist.Rule.pos_nat _ q44 :)
                            have q48 := Tropic.Step.sign_cover Mist.kit q8 Mist.Rule.log_two_upper
                            have q49 := Tropic.Lin.ofGood Mist.kit q9 true q7 true q8 (Tropic.Pack.spot (Nat.pow 9610492967 9)) q29 q48
                            have q50 := Tropic.Lin.times Mist.kit q9 true q7 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610492967 9))) q49 69314
                            have q53 := fun (q1 : ¬1 < q3) => have q40 := (fun (q38 : ¬Tropic.Op.le Mist.kit q3 q6) => have q39 := (@Iff.mpr (1 < q3) _ (Tropic.Op.ltNot Mist.kit q6 q3) q38 :); (q1 q39 :) :); have q41 := (@Iff.mp _
                              (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q6)) (Tropic.Op.leSub Mist.kit q3 q6) (Classical.byContradiction q40) :); have q46 := (Tropic.Lin.ofGood _ _ true q7 true _ _ q19
                              (Mist.Rule.bridge_lr q3 q6 false q41 q45) :); have q47 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610492967 0))) q46 100000 :); have q51 := (Tropic.Lin.plus Mist.kit q9 true q7
                              (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610492967 0))) 100000) q47 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610492967 9))) 69314) q50 :);
                              (Tropic.Lin.finish Mist.kit q9 true q7 true (Tropic.Pack.spot (Nat.pow 9610492967 7)) (@Tropic.spot_intro _ _ 7 _ 9610492967 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610492967 0)) (Tropic.Pack.spot (Nat.pow 9610492967 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                 (Nat.pow 9610492967 2)))) 100000) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610492967 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                 (Nat.pow 9610492967 4)) 100000)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610492967 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                 (Nat.pow 9610492967 6)) 69314))) 69315))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610492967 7))
                                 (Tropic.Pack.spot (Nat.pow 9610492967 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610492967 3))))) 69315) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                 (Nat.pow 9610492967 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610492967 6)) 69315)))) 69314)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.spot (Nat.pow 9610492967 9)) (Tropic.Pack.spot (Nat.pow 9610492967 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610492967 3)))) 69314) (Tropic.Pack.times (Tropic.Pack.plus
                                 (Tropic.Pack.spot (Nat.pow 9610492967 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610492967 4)))) 100000)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610492967 1))) 100000))
                                 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610492967 0))) 100000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610492967 9))) 69314)))
                                 (Tropic.Lin.plus _ _ _ _ _ q37 _ q51) 69314 (@Tropic.checked _ q9 _ 9610492967 rfl rfl) Mist.Rule.log_two_lower :)
                            exact Classical.byContradiction q53)⟩
    | @fin p e => exact ⟨(p.val:ℂ)⁻¹,by (set_option backward.isDefEq.respectTransparency false in
                                         let q2 := DFunLike.coe (v (fin e)) (Nat.cast p.val)⁻¹
                                         let q3 := Tropic.Step.one Mist.kit
                                         have q4 := Tropic.Op.subRow Mist.kit (Real.log (Mist.Rule.nat 1)) (Real.log q3)
                                         let q5 := Real.log q2
                                         let q6 : ℝ := Nat.cast p.val
                                         let q7 := Tropic.Op.sub Mist.kit (Real.log q6) (Real.log (Mist.Rule.nat 1))
                                         let q8 := DFunLike.coe (v (fin e)) (Nat.cast p.val)
                                         let q9 := Tropic.Op.inv Mist.kit q8
                                         let q10 := Tropic.Op.inv Mist.kit q6
                                         let q11 : (Tropic.Basis Mist.kit) := { base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit q5 (Real.log q3)) fun h =>
                                                                                  Real.log q3) (Tropic.fork Mist.kit 2 (fun h => q5) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log (Mist.Rule.nat 1)) (Real.log q3))
                                                                                  fun h => Real.log (Mist.Rule.nat 1)))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => q7) (Tropic.fork Mist.kit 6 (fun h => Real.log q6) fun h =>
                                           Real.log q9)) (Tropic.fork Mist.kit 8 (fun h => Real.log q8) (Tropic.fork Mist.kit 9 (fun h => Tropic.Step.zero Mist.kit) fun h => Real.log q10))) }
                                         have q12 := Tropic.spot_intro Mist.kit q11 3 (Tropic.Op.sub Mist.kit (Real.log (Mist.Rule.nat 1)) (Real.log q3)) 23 rfl rfl
                                         have q13 := Tropic.spot_intro Mist.kit q11 1 (Real.log q3) 23 rfl rfl
                                         have q14 := Tropic.spot_intro Mist.kit q11 4 (Real.log (Mist.Rule.nat 1)) 23 rfl rfl
                                         have q15 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ q14 q4)
                                         have q16 := Tropic.spot_intro Mist.kit q11 6 (Real.log q6) 23 rfl rfl
                                         have q17 := Tropic.Op.subRow Mist.kit (Real.log q6) (Real.log (Mist.Rule.nat 1))
                                         have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q11 5 q7 23 rfl rfl) _ _ q14 _ _ q16 q17
                                         have q19 := Tropic.Lin.rzNeg Mist.kit q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 23 6)))) q18
                                         have q20 := Tropic.spot_intro Mist.kit q11 0 (Tropic.Op.sub Mist.kit q5 (Real.log q3)) 23 rfl rfl
                                         have q21 := Tropic.Lin.radd _ _ _ _ q20 _ _ q13 _ _ (Tropic.spot_intro Mist.kit q11 2 q5 23 rfl rfl) (Tropic.Op.subRow Mist.kit q5 (Real.log q3))
                                         have q22 := Tropic.Lin.rzPlus _ _ _ q21 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q19)
                                         have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q11 _ _ (@Tropic.spot_intro _ q11 7 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ q11 8 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ q11 9 _ 23 rfl rfl)
                                           (@Mist.Rule.log_inv q8)) _ (@Tropic.Lin.req _ q11 q5 _ (Tropic.spot_intro Mist.kit q11 2 q5 23 rfl rfl) _ _ (@Tropic.spot_intro _ q11 7 _ 23 rfl rfl) (@Mist.Rule.eq_log q2 q9
                                           (@Mist.Abs.inv _ _ _ _)))
                                         have q24 := Tropic.spot_intro Mist.kit q11 10 (Real.log q10) 23 rfl rfl
                                         have q25 := Tropic.spot_intro Mist.kit q11 8 (Real.log q8) 23 rfl rfl
                                         have q26 := Tropic.Lin.req _ _ _ _ q25 _ _ q24 (Mist.Rule.eq_log _ _ (@v_p p e))
                                         have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q11 _ (@Tropic.Lin.radd _ q11 _ _ (@Tropic.spot_intro _ q11 10 _ 23 rfl rfl) _ _ q16 _ _ (@Tropic.spot_intro _ q11 9 _ 23 rfl rfl)
                                           (@Mist.Rule.log_inv q6))) _ (Tropic.Lin.rzNeg _ _ _ q26)
                                         have q28 := Tropic.Lin.rzPlus _ _ _ q22 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q27)
                                         have q34 := @Mist.DiscreteLift.lt ℕ Nat.instLinearOrder Mist.liftN 1 p.val
                                         have q35 := Nat.Prime.one_lt (@Subtype.prop ℕ (fun p => Nat.Prime p) p)
                                         have q38 := fun (q33 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 (Mist.Rule.nat 1))) => have q36 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6
                                           (Mist.Rule.nat 1))) (Tropic.Op.leSub Mist.kit q6 (Mist.Rule.nat 1)) q33 :); (@Iff.mp (Mist.liftN.f 1 < Mist.liftN.f p.val) _ (Tropic.Op.ltNot Mist.kit (Mist.Rule.nat 1) q6) (Iff.mp q34 q35) q36 :)
                                         have q39 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Mist.Rule.nat 1) q3) false Mist.Rule.nat_one
                                         have q42 := fun (q40 : ¬Tropic.Good Mist.kit true false q3) => Mist.Rule.bridge_np q8 q3 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q8 q3) (@Mist.Ultra.nat _ _ _ (@instUltraComplexVFin p e) _)) q40
                                           (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
                                         have q43 := Mist.Rule.bridge_nn (Mist.Rule.nat 1) q3 false q39 (Classical.byContradiction q42)
                                         have q44 := Tropic.Step.inv_good Mist.kit q6 q10 rfl true true
                                         have q45 := Tropic.Step.inv_good Mist.kit q8 q9 rfl true true
                                         have q46 := @Mist.Abs.inv ℂ Complex.instField (v (fin e)) (Nat.cast p.val)
                                         have q50 := fun (q32 : Tropic.Good Mist.kit true true q2) => have q47 := (@Iff.mp (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q9) (Mist.Rule.eq_sign _ _ true q46) q32 :);
                                           have q48 := (@Iff.mp (Tropic.Good Mist.kit true true q8) (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true (@v_p p e)) (Iff.mp q45 q47) :);
                                           (Mist.Rule.bridge_pn q6 (Mist.Rule.nat 1) false q38 q43 (Iff.mp q44 q48) :)
                                         have q52 := Mist.Rule.bridge_eq (Mist.Rule.nat 1) q3 Mist.Rule.nat_one
                                         have q53 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log (Mist.Rule.nat 1)) (Real.log q3)) false q52
                                         have q60 := fun (q56 : Tropic.Good Mist.kit true true q3) => have q57 := (Mist.Rule.bridge_nn q8 q3 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q8 q3) (@Mist.Ultra.nat _ _ _
                                           (@instUltraComplexVFin p e) _)) q56 :); have q58 := (@Iff.mp (Tropic.Good Mist.kit true true q8) (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true (@v_p p e)) q57 :);
                                           (Mist.Rule.bridge_pn q6 (Mist.Rule.nat 1) false q38 q43 (Iff.mp q44 q58) :)
                                         have q61 := Mist.Rule.bridge_np (Mist.Rule.nat 1) q3 false q39 q60
                                         have q62 := Mist.Rule.bridge_s q6 (Mist.Rule.nat 1) false q38 q61
                                         have q64 := fun (q1 : ¬1 < q2) => have q30 := (fun (q29 : ¬Tropic.Op.le Mist.kit q2 q3) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot _ q3 q2) q29) :); have q31 := (@Iff.mp _ (Tropic.Good Mist.kit true true
                                           (Tropic.Op.sub Mist.kit q2 q3)) (Tropic.Op.leSub Mist.kit q2 q3) (Classical.byContradiction q30) :); have q51 := (Tropic.Lin.ofGood _ _ true q7 true _ _ q20
                                           (Mist.Rule.bridge_lr q2 q3 false q31 q50) :); have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q51 (Tropic.Pack.spot (Nat.pow 23 3))
                                           (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q12 q53) :); have q55 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q28) _ q54 :);
                                           (Tropic.Lin.finish Mist.kit q11 true q7 true (Tropic.Pack.spot (Nat.pow 23 5)) (@Tropic.spot_intro _ _ 5 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                              (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10))
                                              (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 23 10)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.spot (Nat.pow 23 3)))) q55 0
                                              (@Tropic.checked _ q11 _ 23 rfl rfl) q62 :)
                                         exact Classical.byContradiction q64)⟩
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (w.v c) (one_lt_div ha |>.mpr h)
  have n0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; rw [pow_zero] at hn; exact u.not_gt hn)
  rw [div_pow,lt_div_iff₀ (pow_pos ha _)] at hn
  obtain ⟨m,l,r⟩ := exists_mem_Ico_zpow (pow_pos ha n) u
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (c ^ (m+1)) n0

  refine ⟨z,?_⟩
  rw [←pow_lt_pow_iff_left₀ ha.le (w.v.nonneg _) n0.ne',
    ←pow_lt_pow_iff_left₀ (w.v.nonneg _) (ha.trans h).le n0.ne',←map_pow,hz,map_zpow₀]
  refine ⟨r,?_⟩
  rw [zpow_add_one₀ (zero_lt_one.trans u).ne']
  exact (mul_le_mul_of_nonneg_right l (w.v.nonneg _)).trans_lt (by rwa [mul_comm])

lemma Model.exists_between (E : Model) (w : World) [Mist.Ultra w.v]
    {a b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (h : a < b) :
    ∃ P, a < E.rho w P ∧ E.rho w P < b := by
  obtain ⟨z,l,r⟩ := w.exists_between (a := max a (b/2)) (b := b)
    (by (set_option backward.isDefEq.respectTransparency false in
         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
         have q5 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) b
         have q7 := fun (q4 : Tropic.Good Mist.kit false false b) => @Iff.mp (0 < b) (¬Tropic.Good Mist.kit true true b) q5 hb (Tropic.Step.of_zero Mist.kit b true q4)
         have q11 := fun (q8 : Tropic.Good Mist.kit false false (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2))) => have q9 := (Mist.Rule.log_z _ (@Iff.mp _ _ (@Tropic.Step.inv_good _ _ _ rfl _ _) q8) :);
           have q10 := (Tropic.Step.of_zero Mist.kit (Real.log (Mist.Rule.nat 2)) true q9 :); (Mist.Rule.log_pos_nat _ q10 :)
         have q14 := fun (q12 : ¬Tropic.Good Mist.kit true false b) => @Iff.mp (0 < b) (¬Tropic.Good Mist.kit true true b) q5 hb (Tropic.Step.sign_cover _ _ q12)
         let q15 := Tropic.Op.div Mist.kit b (Mist.Rule.nat 2)
         have q19 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) (Tropic.Op.sup Mist.kit a q15)
         have q28 := fun (q1 : ¬0 < max a (b / 2)) => have q21 := (fun (q18 : ¬Tropic.Good Mist.kit true true (Tropic.Op.sup Mist.kit a q15)) => have q20 := (@Iff.mpr (0 < max a (b / 2)) (¬Tropic.Good Mist.kit true true
           (Tropic.Op.sup Mist.kit a q15)) q19 q18 :); (q1 q20 :) :); have q23 := (fun (q17 : ¬Tropic.Good Mist.kit true true q15) => Mist.Rule.bridge_np (Tropic.Op.sup Mist.kit a q15) q15 false (Tropic.Op.maxY Mist.kit a q15) q17
           (Classical.byContradiction q21) :); have q26 := (fun (q3 : Tropic.Good Mist.kit true false (Mist.Rule.nat 2)) => have q16 := (Tropic.Step.prod_sign _ _ _ q15 (Tropic.Op.divRow Mist.kit b (Mist.Rule.nat 2)) _ _
           (Classical.byContradiction q14) (@Iff.mpr _ _ (@Tropic.Step.inv_good _ _ _ rfl _ _) q3) :); have q24 := (Tropic.Step.sign_zero _ _ q16 (Classical.byContradiction q23) :); (Tropic.Step.prod_nz Mist.kit b (Tropic.Op.inv Mist.kit
           (Mist.Rule.nat 2)) q15 (Tropic.Op.divRow Mist.kit b (Mist.Rule.nat 2)) q7 q11 q24 :) :); (Mist.Rule.pos_nat _ (Tropic.Step.sign_cover _ _ q26) :)
         exact Classical.byContradiction q28)) (by (set_option backward.isDefEq.respectTransparency false in
                                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                    let q3 := Tropic.Op.div Mist.kit b (Mist.Rule.nat 2)
                                                    let q4 := Tropic.Op.sup Mist.kit a q3
                                                    let q5 := Real.log q4
                                                    let q6 := Tropic.Op.sub Mist.kit (Real.log b) (Real.log a)
                                                    let q7 := Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit))
                                                    let q8 := Tropic.Op.add Mist.kit (Real.log b) (Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)))
                                                    let q9 := Real.log q3
                                                    let q10 := Tropic.Op.sub Mist.kit q8 q9
                                                    let q11 : (Tropic.Basis Mist.kit) := { base := 9611692967, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h =>
                                                                                             Tropic.Op.sub Mist.kit q5 (Real.log a)) fun h => Real.log a) (Tropic.fork Mist.kit 2 (fun h => q5) fun h => Tropic.Op.sub Mist.kit
                                                                                             (Real.log b) q5)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log b) fun h => q6) (Tropic.fork Mist.kit 6 (fun h =>
                                                                                             Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Tropic.fork Mist.kit 7 (fun h => Real.log (Mist.Rule.nat 2)) fun h => Mist.Rule.scale 69314
                                                                                             (Tropic.Step.one Mist.kit))))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Step.one Mist.kit)
                                                      fun h => q7) (Tropic.fork Mist.kit 11 (fun h => Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000
                                                      (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit))) fun h => Real.log (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2))))) (Tropic.fork Mist.kit 15
                                                      (Tropic.fork Mist.kit 14 (fun h => Tropic.Step.zero Mist.kit) fun h => q8) (Tropic.fork Mist.kit 16 (fun h => q10) (Tropic.fork Mist.kit 17 (fun h => q9) fun h =>
                                                      Tropic.Op.sub Mist.kit q5 q9)))) }
                                                    have q12 := Tropic.spot_intro Mist.kit q11 3 (Tropic.Op.sub Mist.kit (Real.log b) q5) 9611692967 rfl rfl
                                                    have q13 := Tropic.spot_intro Mist.kit q11 2 q5 9611692967 rfl rfl
                                                    have q14 := Tropic.spot_intro Mist.kit q11 4 (Real.log b) 9611692967 rfl rfl
                                                    have q15 := Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ q14 (Tropic.Op.subRow Mist.kit (Real.log b) q5)
                                                    have q16 := Tropic.spot_intro Mist.kit q11 5 q6 9611692967 rfl rfl
                                                    have q17 := Tropic.spot_intro Mist.kit q11 1 (Real.log a) 9611692967 rfl rfl
                                                    have q18 := Tropic.Op.subRow Mist.kit (Real.log b) (Real.log a)
                                                    have q19 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q16 _ _ q17 _ _ q14 q18)
                                                    have q20 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q11 0 _ 9611692967 rfl rfl) _ _ q17 _ _ q13 (Tropic.Op.subRow Mist.kit q5 (Real.log a))
                                                    have q21 := Tropic.Lin.rzPlus _ _ _ q20 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q19)
                                                    have q23 := Tropic.spot_intro Mist.kit q11 10 q7 9611692967 rfl rfl
                                                    have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q11 _ (@Tropic.Lin.rscale _ q11 _ _ (@Tropic.spot_intro _ q11 6 _ 9611692967 rfl rfl) _ _
                                                      (@Tropic.spot_intro _ q11 7 _ 9611692967 rfl rfl) 1 100000 (@Mist.Rule.scale_row _ 100000))) _ (@Tropic.Lin.rzTimes _ q11 _ (@Tropic.Lin.rscale _ q11 _ _
                                                      (@Tropic.spot_intro _ q11 8 _ 9611692967 rfl rfl) _ _ (@Tropic.spot_intro _ q11 9 _ 9611692967 rfl rfl) 1 69314 (@Mist.Rule.scale_row _ 69314)) 69315)
                                                    have q25 := Tropic.spot_intro Mist.kit q11 8 (Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit)) 9611692967 rfl rfl
                                                    have q26 := Tropic.spot_intro Mist.kit q11 6 (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) 9611692967 rfl rfl
                                                    have q27 := Tropic.Op.subRow Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit))
                                                    have q28 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q23 _ _ q25 _ _ q26 q27)
                                                    have q29 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q11 _ (@Tropic.Lin.rscale _ q11 _ _ (@Tropic.spot_intro _ q11 11 _ 9611692967 rfl rfl) _ _
                                                      (@Tropic.spot_intro _ q11 9 _ 9611692967 rfl rfl) 1 69315 (@Mist.Rule.scale_row _ 69315))) 69314
                                                    have q30 := Tropic.spot_intro Mist.kit q11 11 (Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit)) 9611692967 rfl rfl
                                                    have q31 := Tropic.Op.subRow Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit))
                                                    have q32 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q11 12 _ 9611692967 rfl rfl) _ _ q30 _ _ q26 q31
                                                    have q33 := Tropic.Lin.rzPlus _ _ _ q29 _ (Tropic.Lin.rzTimes _ _ _ q32 69314)
                                                    have q34 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q28 69315) _ q33
                                                    have q35 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q11 _ (@Tropic.Lin.radd _ q11 _ _ (@Tropic.spot_intro _ q11 13 _ 9611692967 rfl rfl) _ _
                                                      (@Tropic.spot_intro _ q11 7 _ 9611692967 rfl rfl) _ _ (@Tropic.spot_intro _ q11 14 _ 9611692967 rfl rfl) (@Mist.Rule.log_inv _))) 100000
                                                    have q36 := Tropic.Lin.rzPlus _ _ _ q35 _ (@Tropic.Lin.rzTimes _ q11 _ (@Tropic.Lin.radd _ q11 _ _ q14 _ _ (@Tropic.spot_intro _ q11 13 _ 9611692967 rfl rfl) q8 _
                                                      (@Tropic.spot_intro _ q11 15 q8 9611692967 rfl rfl) rfl) 100000)
                                                    have q37 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q11 _ (@Tropic.Lin.radd _ q11 q10 _ (@Tropic.spot_intro _ q11 16 q10 9611692967 rfl rfl) q9 _
                                                      (@Tropic.spot_intro _ q11 17 q9 9611692967 rfl rfl) q8 _ (@Tropic.spot_intro _ q11 15 q8 9611692967 rfl rfl) (@Tropic.Op.subRow _ q8 q9))) 100000
                                                    have q38 := Tropic.spot_intro Mist.kit q11 17 q9 9611692967 rfl rfl
                                                    have q39 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q11 18 _ 9611692967 rfl rfl) _ _ q38 _ _ q13 (Tropic.Op.subRow Mist.kit q5 q9)
                                                    have q40 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q39 100000) _ (Tropic.Lin.rzTimes _ _ _ q15 100000)
                                                    have q41 := Tropic.Lin.rzPlus _ _ _ q36 _ (Tropic.Lin.rzPlus _ _ _ q37 _ q40)
                                                    have q42 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q24 _ q34) _ q41
                                                    have q43 := Tropic.spot_intro Mist.kit q11 14 (Tropic.Step.zero Mist.kit) 9611692967 rfl rfl
                                                    have q44 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                                                    have q45 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9611692967 14))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q43 q44) 100000
                                                    have q46 := Tropic.Lin.ofGood _ _ true q7 true _ _ (@Tropic.spot_intro _ q11 12 _ 9611692967 rfl rfl) (@Tropic.Step.sign_cover _ _ Mist.Rule.log_two_upper)
                                                    have q47 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9611692967 12))) q46 69314
                                                    have q48 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q42) _ (Tropic.Lin.plus _ _ _ _ _ q45 _ q47)
                                                    have q49 := Tropic.spot_intro Mist.kit q11 16 q10 9611692967 rfl rfl
                                                    have q51 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) b
                                                    have q53 := fun (q50 : Tropic.Good Mist.kit false false b) => @Iff.mp (0 < b) (¬Tropic.Good Mist.kit true true b) q51 hb (Tropic.Step.of_zero Mist.kit b true q50)
                                                    have q57 := fun (q54 : Tropic.Good Mist.kit false false (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2))) => have q55 := (Mist.Rule.log_z _ (@Iff.mp _ _
                                                      (@Tropic.Step.inv_good _ _ _ rfl _ _) q54) :); have q56 := (Tropic.Step.of_zero Mist.kit (Real.log (Mist.Rule.nat 2)) true q55 :); (Mist.Rule.log_pos_nat _ q56 :)
                                                    have q58 := Tropic.Step.prod_nz Mist.kit b (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)) q3 (Tropic.Op.divRow Mist.kit b (Mist.Rule.nat 2)) q53 q57
                                                    have q59 := Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit b (Mist.Rule.nat 2)) q58
                                                    have q60 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ q49 (Tropic.Step.of_zero Mist.kit q10 false q59)
                                                    have q61 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 9611692967 16)) q60 100000
                                                    have q71 := @Iff.mp (0 < b) (¬Tropic.Good Mist.kit true true b) q51 hb
                                                    have q85 := fun (q83 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit b a)) => have q84 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit b a))
                                                      (Tropic.Op.leSub Mist.kit b a) q83 :); (Iff.mp (Tropic.Op.ltNot Mist.kit a b) h q84 :)
                                                    have q92 := fun (q1 : ¬max a (b / 2) < b) => have q64 := (fun (q63 : ¬Tropic.Op.le Mist.kit b q4) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot _ q4 b) q63) :); have q65 := (@Iff.mp _
                                                      (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit b q4)) (Tropic.Op.leSub Mist.kit b q4) (Classical.byContradiction q64) :); have q67 := (fun
                                                      (q62 : Tropic.Good Mist.kit true true q4) => @Iff.mp (0 < b) (¬Tropic.Good Mist.kit true true b) q51 hb (Mist.Rule.bridge_nn b q4 true q65 q62) :);
                                                      have q72 := (Tropic.Lin.ofGood _ _ true q7 true _ _ q12 (Mist.Rule.bridge_lr b q4 false q65 q71) :); have q73 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 9611692967 3))) q72 100000 :); have q76 := (fun (q22 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q4 a)) => have q68 := (Tropic.Step.of_zero _ _ true
                                                      (Tropic.Op.maxComp Mist.kit a q3 q22) :); have q69 := (Tropic.Lin.ofGood _ _ true q7 true _ _ (@Tropic.spot_intro _ q11 18 _ 9611692967 rfl rfl)
                                                      (Mist.Rule.bridge_lr q4 q3 false q68 q67) :); have q70 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9611692967 18))) q69 100000 :);
                                                      have q74 := (Tropic.Lin.plus _ _ _ _ _ q61 _ (Tropic.Lin.plus _ _ _ _ _ q70 _ q73) :); (Tropic.Lin.finish Mist.kit q11 true q7 true (Tropic.Pack.spot (Nat.pow 9611692967 10)) q23
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                      (Nat.pow 9611692967 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9611692967 7)) 100000)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times
                                                      (Tropic.Pack.spot (Nat.pow 9611692967 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9611692967 9)) 69314))) 69315)) (Tropic.Pack.plus (Tropic.Pack.times
                                                      (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9611692967 10)) (Tropic.Pack.spot (Nat.pow 9611692967 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 9611692967 6))))) 69315) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9611692967 11)) 1)
                                                      (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9611692967 9)) 69315)))) 69314) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                      (Nat.pow 9611692967 12)) (Tropic.Pack.spot (Nat.pow 9611692967 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9611692967 6)))) 69314)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9611692967 13)) (Tropic.Pack.spot (Nat.pow 9611692967 7))) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 9611692967 14))))) 100000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9611692967 4)) (Tropic.Pack.spot
                                                      (Nat.pow 9611692967 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9611692967 15)))) 100000)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9611692967 16)) (Tropic.Pack.spot (Nat.pow 9611692967 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9611692967 15))))) 100000)
                                                      (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9611692967 18)) (Tropic.Pack.spot (Nat.pow 9611692967 17))) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 9611692967 2)))) 100000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9611692967 3)) (Tropic.Pack.spot
                                                      (Nat.pow 9611692967 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9611692967 4)))) 100000))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 9611692967 14))) 100000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9611692967 12))) 69314))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                      (Nat.pow 9611692967 16)) 100000) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9611692967 18))) 100000) (Tropic.Pack.times (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 9611692967 3))) 100000)))) (Tropic.Lin.plus _ _ _ _ _ q48 _ q74) 69314 (@Tropic.checked _ q11 _ 9611692967 rfl rfl) Mist.Rule.log_two_lower :) :);
                                                      have q77 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q76) :); have q78 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q5 (Real.log a)) true q77 :);
                                                      have q79 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ (@Tropic.spot_intro _ q11 0 _ 9611692967 rfl rfl) q78 :); have q80 := (Tropic.Lin.ofGood _ _ true q6 true _ _ q12
                                                      (Mist.Rule.bridge_lr b q4 false q65 q71) :); have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9611692967 0))) q79 (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 9611692967 3))) q80 :); have q82 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q21) _ q81 :); have q87 := (Tropic.Step.of_zero _ _ true
                                                      (Classical.byContradiction q76) :); have q90 := (fun (q86 : Tropic.Good Mist.kit true true a) => have q88 := (Mist.Rule.bridge_nn b q4 true q65
                                                      (Mist.Rule.bridge_nn q4 a true q87 q86) :); (@Iff.mp (0 < b) (¬Tropic.Good Mist.kit true true b) q51 hb q88 :) :);
                                                      (Tropic.Lin.finish Mist.kit q11 true q6 true (Tropic.Pack.spot (Nat.pow 9611692967 5)) (@Tropic.spot_intro _ _ 5 _ 9611692967 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9611692967 0)) (Tropic.Pack.spot (Nat.pow 9611692967 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9611692967 2))))
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9611692967 3)) (Tropic.Pack.spot (Nat.pow 9611692967 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 9611692967 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9611692967 5)) (Tropic.Pack.spot (Nat.pow 9611692967 1))) (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 9611692967 4))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9611692967 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 9611692967 3))))) q82 0 (@Tropic.checked _ q11 _ 9611692967 rfl rfl) (Mist.Rule.bridge_s b a false q85 q90) :)
                                                    exact Classical.byContradiction q92))
  obtain ⟨P,np,x⟩ := E.T.x_surj (z⁻¹ ^ 2)
  have m := E.rho_x w np
  rw [x] at m
  exact ⟨P,by (set_option backward.isDefEq.respectTransparency false in
               let q2 := rho E w P
               let q3 := Real.log q2
               let q4 : ℝ := Tropic.Op.pow Mist.kit q2 2
               let q5 : ℝ := Tropic.Step.one Mist.kit
               let q6 := DFunLike.coe (World.v w) (z⁻¹ ^ 2)
               let q7 : ℝ := Tropic.Op.sup Mist.kit q5 q6
               let q8 := Real.log q7
               let q9 : ℝ := Tropic.Op.mul Mist.kit q4 q7
               let q10 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) q8) (Real.log q9)
               let q11 : ℝ := Tropic.Op.div Mist.kit b (Mist.Rule.nat 2)
               let q12 : ℝ := Tropic.Op.sup Mist.kit a q11
               let q13 := Real.log q12
               let q14 := DFunLike.coe (World.v w) z
               let q15 := Real.log q14
               let q16 : ℝ := Tropic.Op.sub Mist.kit q15 q13
               let q17 : ℝ := Tropic.Op.sub Mist.kit (Real.log b) q15
               let q18 := Real.log q6
               let q19 := DFunLike.coe (World.v w) z⁻¹
               let q20 : ℝ := Tropic.Op.pow Mist.kit q19 2
               let q21 : ℝ := Tropic.Op.inv Mist.kit q14
               let q22 : (Tropic.Basis Mist.kit) := { base := 59, env := Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit q3 (Real.log a))
                                                        (Tropic.fork Mist.kit 1 (fun h => Real.log a) fun h => q3)) (Tropic.fork Mist.kit 3 (fun h => Real.log q4) (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit q8 (Real.log q5))
                                                        fun h => Real.log q5))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => q8) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit (Real.log q4) q8) fun h => q10))
                                                        (Tropic.fork Mist.kit 9 (fun h => Real.log q9) (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit q13 (Real.log a)) fun h => q13)))) (Tropic.fork Mist.kit 17
                 (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 12 (fun h => q16) (Tropic.fork Mist.kit 13 (fun h => q15) fun h => q17)) (Tropic.fork Mist.kit 15 (fun h => Real.log b) (Tropic.fork Mist.kit 16 (fun h =>
                 Tropic.Op.sub Mist.kit (Real.log b) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Real.log b) q3))) (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit q8 q18) (Tropic.fork Mist.kit 19
                 (fun h => q18) fun h => Real.log q20)) (Tropic.fork Mist.kit 21 (fun h => Real.log q19) (Tropic.fork Mist.kit 22 (fun h => Real.log q21) fun h => Tropic.Step.zero Mist.kit)))) }
               have q23 := Tropic.spot_intro Mist.kit q22 0 (Tropic.Op.sub Mist.kit q3 (Real.log a)) 59 rfl rfl
               have q24 := Tropic.spot_intro Mist.kit q22 1 (Real.log a) 59 rfl rfl
               have q25 := Tropic.Lin.radd _ _ _ _ q23 _ _ q24 _ _ (Tropic.spot_intro Mist.kit q22 2 q3 59 rfl rfl) (Tropic.Op.subRow Mist.kit q3 (Real.log a))
               have q26 := Tropic.spot_intro Mist.kit q22 3 (Real.log q4) 59 rfl rfl
               have q27 := Tropic.Lin.rscale _ _ _ _ q26 _ _ (Tropic.spot_intro Mist.kit q22 2 q3 59 rfl rfl) _ _ (Mist.Rule.log_pow q2 2)
               have q28 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q25 2) _ (Tropic.Lin.rzNeg _ _ _ q27)
               have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q22 _ _ q26 q8 _ (@Tropic.spot_intro _ q22 6 q8 59 rfl rfl) _ _ (@Tropic.spot_intro _ q22 7 _ 59 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg _ q22 _ (@Tropic.Lin.radd _ q22 q10 _
                 (@Tropic.spot_intro _ q22 8 q10 59 rfl rfl) _ _ (@Tropic.spot_intro _ q22 9 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q22 7 _ 59 rfl rfl) (@Tropic.Op.subRow _ _ _)))
               have q30 := Tropic.spot_intro Mist.kit q22 5 (Real.log q5) 59 rfl rfl
               have q31 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q22 4 _ 59 rfl rfl) _ _ q30 _ _ (Tropic.spot_intro Mist.kit q22 6 q8 59 rfl rfl) (Tropic.Op.subRow Mist.kit q8 (Real.log q5))
               have q32 := Tropic.Lin.rzPlus _ _ _ q28 _ (Tropic.Lin.rzPlus _ _ _ q31 _ q29)
               have q33 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q22 10 _ 59 rfl rfl) _ _ q24 _ _ (Tropic.spot_intro Mist.kit q22 11 q13 59 rfl rfl) (Tropic.Op.subRow Mist.kit q13 (Real.log a))
               have q34 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q33) 2
               have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req _ q22 _ _ (@Tropic.spot_intro _ q22 9 _ 59 rfl rfl) _ _ q30 (@Mist.Rule.eq_log q9 q5 m)) _ q34
               have q36 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q22 12 q16 59 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q22 11 q13 59 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q22 13 q15 59 rfl rfl)
                 (Tropic.Op.subRow Mist.kit q15 q13)
               have q37 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q36) 2
               have q38 := Tropic.spot_intro Mist.kit q22 15 (Real.log b) 59 rfl rfl
               have q39 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q22 14 q17 59 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q22 13 q15 59 rfl rfl) _ _ q38 (Tropic.Op.subRow Mist.kit (Real.log b) q15)
               have q40 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q39) 2
               have q41 := Tropic.spot_intro Mist.kit q22 16 (Tropic.Op.sub Mist.kit (Real.log b) (Real.log q5)) 59 rfl rfl
               have q42 := Tropic.Op.subRow Mist.kit (Real.log b) (Real.log q5)
               have q43 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.radd _ _ _ _ q41 _ _ q30 _ _ q38 q42) 2
               have q44 := Tropic.Lin.rzPlus _ _ _ q37 _ (Tropic.Lin.rzPlus _ _ _ q40 _ q43)
               have q45 := Tropic.Lin.rzPlus _ _ _ q32 _ (Tropic.Lin.rzPlus _ _ _ q35 _ q44)
               have q48 := Tropic.spot_intro Mist.kit q22 17 (Tropic.Op.sub Mist.kit (Real.log b) q3) 59 rfl rfl
               have q49 := Tropic.Lin.radd _ _ _ _ q48 _ _ (Tropic.spot_intro Mist.kit q22 2 q3 59 rfl rfl) _ _ q38 (Tropic.Op.subRow Mist.kit (Real.log b) q3)
               have q50 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q49 2) _ q27
               have q51 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q22 _ (@Tropic.Lin.radd _ q22 _ _ q26 q8 _ (Tropic.spot_intro Mist.kit q22 6 q8 59 rfl rfl) _ _ (@Tropic.spot_intro _ q22 7 _ 59 rfl rfl) rfl)) _
                 (@Tropic.Lin.radd _ q22 q10 _ (@Tropic.spot_intro _ q22 8 q10 59 rfl rfl) _ _ (@Tropic.spot_intro _ q22 9 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q22 7 _ 59 rfl rfl) (@Tropic.Op.subRow _ _ _))
               have q52 := Tropic.spot_intro Mist.kit q22 18 (Tropic.Op.sub Mist.kit q8 q18) 59 rfl rfl
               have q53 := Tropic.Lin.radd _ _ _ _ q52 _ _ (Tropic.spot_intro Mist.kit q22 19 q18 59 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q22 6 q8 59 rfl rfl) (Tropic.Op.subRow Mist.kit q8 q18)
               have q54 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q53) _ q51
               have q55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q22 _ (@Tropic.Lin.req _ q22 _ _ (@Tropic.spot_intro _ q22 9 _ 59 rfl rfl) _ _ q30 (@Mist.Rule.eq_log q9 q5 m))) _ (@Tropic.Lin.rzPlus _ q22 _ q40 _
                 (@Tropic.Lin.rscale _ q22 _ _ (@Tropic.spot_intro _ q22 20 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q22 21 _ 59 rfl rfl) 1 2 (@Mist.Rule.log_pow q19 2)))
               have q56 := Tropic.spot_intro Mist.kit q22 21 (Real.log q19) 59 rfl rfl
               have q57 := Tropic.spot_intro Mist.kit q22 22 (Real.log q21) 59 rfl rfl
               have q58 := Mist.Rule.eq_log _ _ (@Mist.Abs.inv ℂ Complex.instField (World.v w) z)
               have q59 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.req _ _ _ _ q56 _ _ q57 q58) 2
               have q60 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q22 _ (@Tropic.Lin.radd _ q22 _ _ (@Tropic.spot_intro _ q22 22 _ 59 rfl rfl) q15 _ (Tropic.spot_intro Mist.kit q22 13 q15 59 rfl rfl) _ _
                 (@Tropic.spot_intro _ q22 23 _ 59 rfl rfl) (@Mist.Rule.log_inv q14)) 2) _ q59
               have q61 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req _ q22 q18 _ (Tropic.spot_intro Mist.kit q22 19 q18 59 rfl rfl) _ _ (@Tropic.spot_intro _ q22 20 _ 59 rfl rfl) (@Mist.Rule.eq_log q6 q20 (@Mist.Abs.pow _ _ _ _ _))) _ q60
               have q62 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q50 _ q54) _ (Tropic.Lin.rzPlus _ _ _ q55 _ q61)
               have q63 := Tropic.spot_intro Mist.kit q22 23 (Tropic.Step.zero Mist.kit) 59 rfl rfl
               have q64 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
               have q65 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 59 23)) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q63 q64) 2
               have q66 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) b
               have q67 := @Iff.mp (0 < b) (¬Tropic.Good Mist.kit true true b) q66 hb
               have q72 := Tropic.Step.of_zero Mist.kit (Real.log q5) true Real.log_one
               let q75 : ℝ := Tropic.Op.sub Mist.kit q14 q12
               have q77 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
               have q79 := fun (q74 : Tropic.Good Mist.kit true true q75) => have q76 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q75) (Tropic.Op.leSub Mist.kit q14 q12) q74 :);
                 (@Iff.mp (max a (b / 2) < q14) _ (Tropic.Op.ltNot Mist.kit q12 q14) l q76 :)
               have q82 := fun (q80 : ¬Tropic.Good Mist.kit true false b) => @Iff.mp (0 < b) (¬Tropic.Good Mist.kit true true b) q66 hb (Tropic.Step.sign_cover _ _ q80)
               have q84 := Tropic.Step.inv_good Mist.kit (Mist.Rule.nat 2) (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)) rfl true true
               have q86 := fun (q83 : ¬Tropic.Good Mist.kit true false (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2))) => Mist.Rule.pos_nat _ (Iff.mp q84 (Tropic.Step.sign_cover _ _ q83))
               have q87 := Tropic.Step.prod_sign _ _ _ q11 (Tropic.Op.divRow Mist.kit b (Mist.Rule.nat 2)) _ _ (Classical.byContradiction q82) (Classical.byContradiction q86)
               have q88 := Mist.Rule.bridge_nn q12 q11 false (Tropic.Op.maxY Mist.kit a q11) q87
               have q89 := Tropic.Step.inv_good Mist.kit q14 q21 rfl true true
               have q90 := Mist.Rule.eq_sign _ _ true (@Mist.Abs.inv ℂ Complex.instField (World.v w) z)
               have q91 := @Mist.Abs.pow ℂ Complex.instField (World.v w) (z⁻¹) 2
               have q97 := fun (q73 : Tropic.Good Mist.kit true true q6) => have q92 := (@Iff.mp (Tropic.Good Mist.kit true true q6) (Tropic.Good Mist.kit true true q20) (Mist.Rule.eq_sign _ _ true q91) q73 :);
                 have q93 := (Tropic.Step.sign_zero _ _ (Tropic.Step.pow_even Mist.kit q19 q20 1 rfl) q92 :); have q94 := (@Iff.mp (Tropic.Good Mist.kit false false q20) (Tropic.Good Mist.kit false false q19)
                 (Tropic.Step.pow_zero_link Mist.kit q19 q20 1 rfl) q93 :); have q95 := (@Iff.mp (Tropic.Good Mist.kit true true q19) (Tropic.Good Mist.kit true true q21) q90 (Tropic.Step.of_zero Mist.kit q19 true q94) :);
                 (Mist.Rule.bridge_pn q14 q12 false q79 q88 (Iff.mp q89 q95) :)
               have q98 := Mist.Rule.bridge_l q7 q6 false (Tropic.Op.maxY Mist.kit q5 q6) q97
               have q100 := @Iff.mp (b ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit b q5)) (Tropic.Op.leSub Mist.kit b q5) hb1
               have q103 := fun (q99 : Tropic.Good Mist.kit false false q9) => have q101 := (@Iff.mp (Tropic.Good Mist.kit true true q9) (Tropic.Good Mist.kit true true q5) (Mist.Rule.eq_sign q9 q5 true m)
                 (Tropic.Step.of_zero Mist.kit q9 true q99) :); (@Iff.mp (0 < b) (¬Tropic.Good Mist.kit true true b) q66 hb (Mist.Rule.bridge_nn b q5 true q100 q101) :)
               have q104 := Tropic.Step.of_zero Mist.kit q10 true (Mist.Rule.log_mul _ _ _ rfl q103)
               have q105 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro Mist.kit q22 8 q10 59 rfl rfl) q104
               have q106 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 59 18)) (Tropic.Lin.ofGood _ _ true q17 false _ _ q52 q98) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 8))) q105
               have q107 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 5))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q30 q72) _ q106
               let q109 : ℝ := Tropic.Op.sub Mist.kit b q14
               have q111 := fun (q108 : Tropic.Good Mist.kit true true q109) => have q110 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q109) (Tropic.Op.leSub Mist.kit b q14) q108 :); (Iff.mp (Tropic.Op.ltNot Mist.kit q14 b) r q110 :)
               have q112 := Mist.Rule.bridge_s b q14 false q111 (Mist.Rule.bridge_pn q14 q12 false q79 q88)
               have q114 := fun (q47 : Tropic.Op.le Mist.kit b q2) => have q68 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit b q2)) (Tropic.Op.leSub Mist.kit b q2) q47 :);
                 have q69 := (Tropic.Lin.ofGood _ _ true q17 true _ _ q48 (Mist.Rule.bridge_lr b q2 false q68 q67) :); have q70 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 17))) q69 2 :);
                 have q71 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q62) _ (Tropic.Lin.plus _ _ _ _ _ q65 _ q70) :);
                 (Tropic.Lin.finish Mist.kit q22 true q17 true (Tropic.Pack.spot (Nat.pow 59 14)) (Tropic.spot_intro Mist.kit q22 14 q17 59 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 17)) (Tropic.Pack.spot (Nat.pow 59 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 15)))) 2) (Tropic.Pack.plus (Tropic.Pack.times
                    (Tropic.Pack.spot (Nat.pow 59 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 59 2)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 18))
                    (Tropic.Pack.spot (Nat.pow 59 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 3)) (Tropic.Pack.spot
                    (Nat.pow 59 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 8)) (Tropic.Pack.spot (Nat.pow 59 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 59 7))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 5))))) (Tropic.Pack.plus (Tropic.Pack.times
                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 14)) (Tropic.Pack.spot (Nat.pow 59 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 15))))) 2) (Tropic.Pack.plus (Tropic.Pack.times
                    (Tropic.Pack.spot (Nat.pow 59 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 59 21)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 19)) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 59 20)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 22)) (Tropic.Pack.spot (Nat.pow 59 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 59 23)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 21)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 22)))) 2))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                    (Nat.pow 59 23)) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 17))) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 5))) (Tropic.Pack.plus (Tropic.Pack.spot
                    (Nat.pow 59 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 8)))))) (Tropic.Lin.plus _ _ _ _ _ q71 _ q107) 1 (@Tropic.checked _ q22 _ 59 rfl rfl) q112 :)
               have q124 := fun (q118 : Tropic.Good Mist.kit true true q2) => have q119 := (Tropic.Step.sign_zero Mist.kit q2 (@And.left _ _ (@rho_basic E w P)) q118 :); have q120 := (@Iff.mpr (Tropic.Good Mist.kit false false q4)
                 (Tropic.Good Mist.kit false false q2) (Tropic.Step.pow_zero_link Mist.kit q2 q4 1 rfl) q119 :); have q121 := (Tropic.Step.prod_left Mist.kit q4 q7 q9 (@Eq.refl ℝ q9) q120 :); have q122 := (@Iff.mp
                 (Tropic.Good Mist.kit true true q9) (Tropic.Good Mist.kit true true q5) (Mist.Rule.eq_sign q9 q5 true m) (Tropic.Step.of_zero Mist.kit q9 true q121) :);
                 (@Iff.mp (0 < b) (¬Tropic.Good Mist.kit true true b) q66 hb (Mist.Rule.bridge_nn b q5 true q100 q122) :)
               have q128 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 5))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q30 q72) 2
               have q130 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q22 _ (@Tropic.Lin.radd _ q22 q10 _ (Tropic.spot_intro Mist.kit q22 8 q10 59 rfl rfl) _ _ (@Tropic.spot_intro _ q22 9 _ 59 rfl rfl) _ _
                 (@Tropic.spot_intro _ q22 7 _ 59 rfl rfl) (@Tropic.Op.subRow _ _ _))) _ (@Tropic.Lin.req _ q22 _ _ (@Tropic.spot_intro _ q22 9 _ 59 rfl rfl) _ _ q30 (@Mist.Rule.eq_log q9 q5 m))
               have q131 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q22 _ _ q26 q8 _ (Tropic.spot_intro Mist.kit q22 6 q8 59 rfl rfl) _ _ (@Tropic.spot_intro _ q22 7 _ 59 rfl rfl) rfl) _ q130
               have q132 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q22 _ (Tropic.Lin.rzTimes _ _ _ q25 2) _ (@Tropic.Lin.rzPlus _ q22 _ (Tropic.Lin.rzNeg _ _ _ q27) _ q53)) _ q131
               have q133 := Tropic.Lin.rzPlus _ _ _ q37 _ (@Tropic.Lin.rzNeg _ q22 _ (@Tropic.Lin.rscale _ q22 _ _ (@Tropic.spot_intro _ q22 20 _ 59 rfl rfl) _ _ q56 1 2 (@Mist.Rule.log_pow q19 2)))
               have q134 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q22 _ (@Tropic.Lin.radd _ q22 _ _ q57 q15 _ (Tropic.spot_intro Mist.kit q22 13 q15 59 rfl rfl) _ _ q63 (@Mist.Rule.log_inv q14))) 2
               have q135 := Tropic.Lin.rzPlus _ _ _ q134 _ (@Tropic.Lin.rzTimes _ q22 _ (@Tropic.Lin.rzNeg _ q22 _ (Tropic.Lin.req _ _ _ _ q56 _ _ q57 q58)) 2)
               have q136 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q22 _ (@Tropic.Lin.req _ q22 q18 _ (Tropic.spot_intro Mist.kit q22 19 q18 59 rfl rfl) _ _ (@Tropic.spot_intro _ q22 20 _ 59 rfl rfl)
                 (@Mist.Rule.eq_log q6 q20 q91))) _ q135
               have q137 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q34 _ q133) _ q136
               have q138 := Tropic.Lin.ofZero _ _ true q16 _ (Tropic.Lin.rzPlus _ _ _ q132 _ q137)
               have q139 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
               have q140 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 23))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q63 q139) 2
               have q142 := Tropic.Step.of_zero Mist.kit (Real.log q5) false Real.log_one
               have q145 := Mist.Rule.bridge_nn q7 q6 false (Tropic.Op.maxY Mist.kit q5 q6) (@Iff.mpr _ _ (@Mist.Rule.eq_sign q6 q20 _ q91) (Tropic.Step.pow_even Mist.kit q19 q20 1 rfl))
               have q149 := fun (q144 : ¬Tropic.Good Mist.kit true false q4) => have q146 := (Tropic.Step.prod_sign _ _ _ _ rfl true false (Tropic.Step.sign_cover _ _ q144) q145 :); have q147 := (@Iff.mp (Tropic.Good Mist.kit true true q9)
                 (Tropic.Good Mist.kit true true q5) (Mist.Rule.eq_sign q9 q5 true m) q146 :); (@Iff.mp (0 < b) (¬Tropic.Good Mist.kit true true b) q66 hb (Mist.Rule.bridge_nn b q5 true q100 q147) :)
               have q153 := fun (q143 : Tropic.Good Mist.kit true true q7) => have q150 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Classical.byContradiction q149) q143 :); have q151 := (@Iff.mp (Tropic.Good Mist.kit true true q9)
                 (Tropic.Good Mist.kit true true q5) (Mist.Rule.eq_sign q9 q5 true m) q150 :); (@Iff.mp (0 < b) (¬Tropic.Good Mist.kit true true b) q66 hb (Mist.Rule.bridge_nn b q5 true q100 q151) :)
               have q157 := Tropic.Step.of_zero Mist.kit q10 false (Mist.Rule.log_mul _ _ _ rfl q103)
               have q158 := Tropic.Lin.ofGood Mist.kit q22 true q16 false q10 (Tropic.Pack.spot (Nat.pow 59 8)) (Tropic.spot_intro Mist.kit q22 8 q10 59 rfl rfl) q157
               have q174 := fun (q172 : Tropic.Good Mist.kit false false b) => @Iff.mp (0 < b) (¬Tropic.Good Mist.kit true true b) q66 hb (Tropic.Step.of_zero Mist.kit b true q172)
               have q178 := fun (q175 : Tropic.Good Mist.kit false false (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2))) => have q176 := (Mist.Rule.log_z _ (@Iff.mp _ _ (@Tropic.Step.inv_good _ _ _ rfl _ _) q175) :);
                 have q177 := (Tropic.Step.of_zero Mist.kit (Real.log (Mist.Rule.nat 2)) true q176 :); (Mist.Rule.log_pos_nat _ q177 :)
               have q180 := fun (q171 : Tropic.Good Mist.kit true true q11) => Tropic.Step.prod_nz Mist.kit b (Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)) q11 (Tropic.Op.divRow Mist.kit b (Mist.Rule.nat 2)) q174 q178
                 (Tropic.Step.sign_zero _ _ q87 q171)
               have q181 := Mist.Rule.bridge_np q12 q11 false (Tropic.Op.maxY Mist.kit a q11) q180
               have q190 := fun (q188 : ¬Tropic.Good Mist.kit true false q109) => have q189 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q109) (Tropic.Op.leSub Mist.kit b q14) (Tropic.Step.sign_cover _ _ q188) :);
                 (Iff.mp (Tropic.Op.ltNot Mist.kit q14 b) r q189 :)
               have q191 := Mist.Rule.bridge_l b q14 false (Classical.byContradiction q190) (Mist.Rule.bridge_pn q14 q12 false q79 q88)
               have q192 := Tropic.Lin.ofGood _ _ true q16 false _ _ (Tropic.spot_intro Mist.kit q22 14 q17 59 rfl rfl) q191
               have q193 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 59 14)) q192 2
               have q194 := Tropic.Lin.ofGood _ _ true q16 true _ _ q41 (Mist.Rule.bridge_lr b q5 false q100 q67)
               have q195 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 16))) q194 2
               have q199 := fun (q1 : ¬(a < q2 ∧ q2 < b)) => have q116 := (fun (q46 : ¬Tropic.Op.le Mist.kit q2 a) => have q115 := (And.intro (Iff.mpr (Tropic.Op.ltNot Mist.kit a q2) q46) (Iff.mpr (Tropic.Op.ltNot Mist.kit q2 b) q114) :);
                 (q1 q115 :) :); have q117 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 a)) (Tropic.Op.leSub Mist.kit q2 a) (Classical.byContradiction q116) :);
                 have q125 := (Tropic.Lin.ofGood _ _ true q16 true _ _ q23 (Mist.Rule.bridge_lr q2 a false q117 q124) :); have q126 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 0))) q125 2 :);
                 have q127 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q45) _ q126 :); have q141 := (Tropic.Lin.plus _ _ _ _ _ q138 _ (Tropic.Lin.plus _ _ _ _ _ q140 _ q126) :); have q165 := (fun
                 (q159 : Tropic.Good Mist.kit true true a) => have q160 := (Tropic.Step.sign_zero Mist.kit q2 (@And.left _ _ (@rho_basic E w P)) (Mist.Rule.bridge_nn q2 a true q117 q159) :); have q161 := (@Iff.mpr
                 (Tropic.Good Mist.kit false false q4) (Tropic.Good Mist.kit false false q2) (Tropic.Step.pow_zero_link Mist.kit q2 q4 1 rfl) q160 :); have q162 := (Tropic.Step.prod_left Mist.kit q4 q7 q9 (@Eq.refl ℝ q9) q161 :);
                 have q163 := (@Iff.mp (Tropic.Good Mist.kit true true q9) (Tropic.Good Mist.kit true true q5) (Mist.Rule.eq_sign q9 q5 true m) (Tropic.Step.of_zero Mist.kit q9 true q162) :); (@Iff.mp (0 < b)
                 (¬Tropic.Good Mist.kit true true b) q66 hb (Mist.Rule.bridge_nn b q5 true q100 q163) :) :); have q166 := (Mist.Rule.bridge_l q12 a false (Tropic.Op.maxX Mist.kit a q11) q165 :);
                 have q167 := (Tropic.Lin.ofGood _ _ true q16 false _ _ (@Tropic.spot_intro _ q22 10 _ 59 rfl rfl) q166 :); have q168 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 59 10)) q167 2 :);
                 have q169 := (Tropic.Lin.plus Mist.kit q22 true q16 (Tropic.Pack.spot (Nat.pow 59 8)) q158 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 59 10)) 2) q168 :); have q183 := (fun (q129 : ¬Tropic.Good Mist.kit false false
                 (Tropic.Op.sub Mist.kit q7 q5)) => have q154 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q5 q6 q129) :); have q155 := (Tropic.Lin.ofGood _ _ true q16 true _ _ q52
                 (Mist.Rule.bridge_lr q7 q6 false q154 q153) :); have q156 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 59 5)) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q30 q142) (Tropic.Pack.swap (Tropic.Pack.spot
                 (Nat.pow 59 18))) q155 :); have q170 := (Tropic.Lin.plus _ _ _ _ _ q141 _ (Tropic.Lin.plus _ _ _ _ _ q156 _ q169) :); (Tropic.Lin.finish Mist.kit q22 true q16 true (Tropic.Pack.spot (Nat.pow 59 12))
                 (Tropic.spot_intro Mist.kit q22 12 q16 59 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                 (Nat.pow 59 0)) (Tropic.Pack.spot (Nat.pow 59 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 2)))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 59 3)) 1)
                 (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 59 2)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 18)) (Tropic.Pack.spot (Nat.pow 59 19))) (Tropic.Pack.swap (Tropic.Pack.spot
                 (Nat.pow 59 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 3)) (Tropic.Pack.spot (Nat.pow 59 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 7)))) (Tropic.Pack.plus
                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 8)) (Tropic.Pack.spot (Nat.pow 59 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 7))))) (Tropic.Pack.plus (Tropic.Pack.spot
                 (Nat.pow 59 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 5))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 10))
                 (Tropic.Pack.spot (Nat.pow 59 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 11))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 12))
                 (Tropic.Pack.spot (Nat.pow 59 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 13))))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 59 20)) 1) (Tropic.Pack.swap
                 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 59 21)) 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 20)))))
                 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 22)) (Tropic.Pack.spot (Nat.pow 59 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 23))))) 2)
                 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 21)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 22))))) 2))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 59 23))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 0))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                 (Nat.pow 59 18)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 8)) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 59 10)) 2)))) q170 1 (@Tropic.checked _ q22 _ 59 rfl rfl)
                 (Mist.Rule.bridge_s q14 q12 false q79 q181) :) :); have q184 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q183) :); have q185 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q8
                 (Real.log q5)) true q184 :); have q186 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _ (@Tropic.spot_intro _ q22 4 _ 59 rfl rfl) q185 :); have q187 := (Tropic.Lin.plus _ _ _ _ _ q128 (Tropic.Pack.swap (Tropic.Pack.spot
                 (Nat.pow 59 4))) q186 :); have q196 := (Tropic.Lin.plus _ _ _ _ _ q169 _ (Tropic.Lin.plus _ _ _ _ _ q193 _ q195) :); have q197 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q127 _ q187) _ q196 :);
                 (Tropic.Lin.finish Mist.kit q22 true q16 true (Tropic.Pack.spot (Nat.pow 59 12)) (@Tropic.spot_intro _ _ 12 _ 59 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 0)) (Tropic.Pack.spot (Nat.pow 59 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 2)))) 2) (Tropic.Pack.swap
                    (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 59 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 59 2)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.spot (Nat.pow 59 4)) (Tropic.Pack.spot (Nat.pow 59 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 3))
                    (Tropic.Pack.spot (Nat.pow 59 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 8)) (Tropic.Pack.spot (Nat.pow 59 9)))
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 7)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 5)))) (Tropic.Pack.times
                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 10)) (Tropic.Pack.spot (Nat.pow 59 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 11))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times
                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 12)) (Tropic.Pack.spot (Nat.pow 59 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 13))))) 2) (Tropic.Pack.plus (Tropic.Pack.times
                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 14)) (Tropic.Pack.spot (Nat.pow 59 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 15))))) 2) (Tropic.Pack.times (Tropic.Pack.plus
                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 16)) (Tropic.Pack.spot (Nat.pow 59 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 15)))) 2))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 59 0))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 5))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 4))))) (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.spot (Nat.pow 59 8)) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 59 10)) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 59 14)) 2) (Tropic.Pack.times (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 59 16))) 2)))) q197 1 (@Tropic.checked _ q22 _ 59 rfl rfl) (Mist.Rule.bridge_s q14 q12 false q79 q181) :)
               exact Classical.byContradiction q199)⟩

namespace Geo

variable (E : Geo) (w : World)

def rim (r : ℝ) : Filter Z := comap (fun x ↦ E.rho w (pr x)) (𝓝[<] r)

lemma rim_lim (r) : Tendsto (fun x ↦ E.rho w (pr x)) (E.rim w r) (𝓝 r) :=
  tendsto_comap.mono_right nhdsWithin_le_nhds

lemma rim_lt (r) : ∀ᶠ x in E.rim w r, E.rho w (pr x) < r := tendsto_comap self_mem_nhdsWithin

lemma rim_gt {r a} (h : a < r) : ∀ᶠ x in E.rim w r, a < E.rho w (pr x) :=
  E.rim_lim w r (lt_mem_nhds h)

variable [Mist.Ultra w.v] {r : ℝ}

lemma rim_neBot (hr : 0 < r) (hr1 : r ≤ 1) : (E.rim w r).NeBot := by
  apply comap_neBot_iff.mpr
  intro s hs
  obtain ⟨a,l,h⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hs
  obtain ⟨P,b⟩ := E.exists_between w hr hr1 l
  exact ⟨P.up,h (by simpa only [pr_up,Set.mem_Ioo] using b)⟩

lemma rim_delta (good : E.slack w = 1) {P} (hp : E.rho w P < r) (Q) :
    ∀ᶠ x in E.rim w r, E.delta w (P-Q) ≤ E.delta w (pr x - Q) := by
  rcases lt_or_ge (E.rho w Q) r with h|h
  · filter_upwards [E.rim_gt w h,E.rim_gt w hp] with x a b
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := E.delta w (P - Q)
     let q3 := E.delta w (DFunLike.coe pr x - Q)
     let q5 := Tropic.Op.sub Mist.kit q2 q3
     let q10 := Model.rho E.toModel w (DFunLike.coe pr x)
     let q11 := Model.rho E.toModel w P
     let q12 := Tropic.Op.sub Mist.kit q10 q11
     have q14 := fun (q9 : Tropic.Good Mist.kit true true q12) => have q13 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q12) (Tropic.Op.leSub Mist.kit q10 q11) q9 :); (Iff.mp (Tropic.Op.ltNot Mist.kit q11 q10) b q13 :)
     have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q16 := World.loss w 2
     let q17 := Model.rho E.toModel w (DFunLike.coe pr x - Q)
     let q18 := Model.rho E.toModel w Q
     let q19 := Tropic.Op.sup Mist.kit q17 q18
     let q20 := Tropic.Op.mul Mist.kit q16 q19
     have q21 := Model.rho_sub_rules E.toModel w (DFunLike.coe pr x) Q
     have q22 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 q20)) (Tropic.Op.leSub Mist.kit q10 q20) (And.left (And.right q21))
     let q23 := Tropic.Step.one Mist.kit
     have q24 := Mist.Rule.eq_sign _ q23 false (@World.loss_ultra _ qi1 2)
     have q26 := @Iff.mp (q17 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q17 q23)) (Tropic.Op.leSub Mist.kit q17 q23) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w _)))
     have q28 := fun (q25 : ¬Tropic.Good Mist.kit true false q23) => Mist.Rule.bridge_np q17 q23 true q26 q25 (@And.left _ _ (@Model.rho_basic _ w _))
     have q29 := @Iff.mpr (Tropic.Good Mist.kit true false q16) (Tropic.Good Mist.kit true false q23) q24 (Classical.byContradiction q28)
     let q31 := Tropic.Op.sub Mist.kit q19 q17
     have q35 := fun (q33 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 q18)) => have q34 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 q18)) (Tropic.Op.leSub Mist.kit q10 q18) q33 :);
       (Iff.mp (Tropic.Op.ltNot Mist.kit q18 q10) a q34 :)
     let q37 := Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q18)
     have q38 := Mist.Rule.eq_log _ q23 (@World.loss_ultra _ qi1 2)
     let q39 := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q3)
     let q40 := slack E w
     let q41 := Model.rho E.toModel w (P - Q)
     let q42 := Tropic.Op.mul Mist.kit q40 q41
     let q43 := Tropic.Op.mul Mist.kit q40 q3
     let q44 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q40) (Real.log q3)) (Real.log q43)
     let q45 := Tropic.Op.sup Mist.kit q11 q18
     let q46 := Tropic.Op.mul Mist.kit q16 q45
     let q47 : (Tropic.Basis Mist.kit) := { base := 73, env := Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q37) fun h => Real.log q18)
                                              (Tropic.fork Mist.kit 2 (fun h => Real.log q10) fun h => Real.log q16)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q23) fun h => Tropic.Op.sub Mist.kit (Real.log q19)
                                              (Real.log q18)) (Tropic.fork Mist.kit 6 (fun h => Real.log q19) fun h => Tropic.Op.add Mist.kit (Real.log q16) (Real.log q19)))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9
                                              (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q16) (Real.log q19)) (Real.log q20)) fun h => Real.log q20) (Tropic.fork Mist.kit 10 (fun h =>
                                              Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q20)) fun h => q39)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => Real.log q3) fun h => Real.log q2) (Tropic.fork Mist.kit 14
                                              (fun h => Real.log q40) (Tropic.fork Mist.kit 15 (fun h => Real.log q41) fun h => Tropic.Op.add Mist.kit (Real.log q40) (Real.log q41)))))) (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 20
       (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q40) (Real.log q41)) (Real.log q42)) fun h => Real.log q42) (Tropic.fork Mist.kit 19 (fun h =>
       Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q42)) fun h => Tropic.Op.add Mist.kit (Real.log q40) (Real.log q3))) (Tropic.fork Mist.kit 22 (Tropic.fork Mist.kit 21 (fun h => q44) fun h => Real.log q43) (Tropic.fork Mist.kit 23
       (fun h => Tropic.Op.sub Mist.kit (Real.log q17) (Real.log q43)) (Tropic.fork Mist.kit 24 (fun h => Real.log q17) fun h => Tropic.Op.sub Mist.kit (Real.log q45) (Real.log q18))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 27
       (Tropic.fork Mist.kit 26 (fun h => Real.log q45) fun h => Tropic.Op.add Mist.kit (Real.log q16) (Real.log q45)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q16) (Real.log q45))
       (Real.log q46)) fun h => Real.log q46)) (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Tropic.Op.sub Mist.kit (Real.log q41) (Real.log q46)) fun h => Tropic.Op.sub Mist.kit (Real.log q19) (Real.log q17))
       (Tropic.fork Mist.kit 32 (fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q11)) (Tropic.fork Mist.kit 33 (fun h => Real.log q11) fun h => Tropic.Op.sub Mist.kit (Real.log q45) (Real.log q11)))))) }
     have q48 := Tropic.spot_intro Mist.kit q47 3 (Real.log q16) 73 rfl rfl
     have q49 := Tropic.spot_intro Mist.kit q47 4 (Real.log q23) 73 rfl rfl
     have q50 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.req _ _ _ _ q48 _ _ q49 q38)
     have q51 := Tropic.spot_intro Mist.kit q47 1 (Real.log q18) 73 rfl rfl
     have q52 := Tropic.spot_intro Mist.kit q47 5 (Tropic.Op.sub Mist.kit (Real.log q19) (Real.log q18)) 73 rfl rfl
     have q53 := Tropic.spot_intro Mist.kit q47 6 (Real.log q19) 73 rfl rfl
     have q54 := Tropic.Op.subRow Mist.kit (Real.log q19) (Real.log q18)
     have q55 := Tropic.Lin.rzPlus _ _ _ q50 _ (Tropic.Lin.radd _ _ _ _ q52 _ _ q51 _ _ q53 q54)
     have q56 := Tropic.spot_intro Mist.kit q47 2 (Real.log q10) 73 rfl rfl
     have q57 := Tropic.Op.subRow Mist.kit (Real.log q10) (Real.log q18)
     have q58 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q47 0 q37 73 rfl rfl) _ _ q51 _ _ q56 q57
     have q59 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q58) _ q55
     have q60 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q47 _ _ (@Tropic.spot_intro _ q47 8 _ 73 rfl rfl) _ _ (@Tropic.spot_intro _ q47 9 _ 73 rfl rfl) _ _ (@Tropic.spot_intro _ q47 7 _ 73 rfl rfl) (@Tropic.Op.subRow _ _ _))
     have q61 := Tropic.spot_intro Mist.kit q47 10 (Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q20)) 73 rfl rfl
     have q62 := Tropic.spot_intro Mist.kit q47 9 (Real.log q20) 73 rfl rfl
     have q63 := Tropic.Op.subRow Mist.kit (Real.log q10) (Real.log q20)
     have q64 := Tropic.Lin.rzPlus _ _ _ q60 _ (Tropic.Lin.radd _ _ _ _ q61 _ _ q62 _ _ q56 q63)
     have q65 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q47 _ _ q48 _ _ q53 _ _ (@Tropic.spot_intro _ q47 7 _ 73 rfl rfl) rfl) _ q64
     have q66 := Tropic.Lin.ofZero _ _ true q37 _ (Tropic.Lin.rzPlus _ _ _ q59 _ q65)
     have q67 := Tropic.Step.of_zero Mist.kit (Real.log q23) true Real.log_one
     have q68 := Tropic.Lin.plus _ _ _ _ _ q66 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 4))) (Tropic.Lin.ofGood _ _ _ q37 _ _ _ q49 q67)
     have q72 := @Iff.mp (q10 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 q23)) (Tropic.Op.leSub Mist.kit q10 q23) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w _)))
     have q73 := Mist.Rule.eq_sign _ q23 true (@World.loss_ultra _ qi1 2)
     have q76 := fun (q71 : Tropic.Good Mist.kit false false q16) => have q74 := (@Iff.mp (Tropic.Good Mist.kit true true q16) (Tropic.Good Mist.kit true true q23) q73 (Tropic.Step.of_zero Mist.kit q16 true q71) :);
       (Mist.Rule.bridge_pn q10 q11 false q14 (@And.left _ _ (@Model.rho_basic _ w P)) (Mist.Rule.bridge_nn q10 q23 true q72 q74) :)
     have q80 := fun (q77 : Tropic.Good Mist.kit false false q19) => have q78 := (Tropic.Step.prod_sign _ _ _ q20 rfl _ _ q29 (Tropic.Step.of_zero _ _ true q77) :);
       (Mist.Rule.bridge_pn q10 q11 false q14 (@And.left _ _ (@Model.rho_basic _ w P)) (Mist.Rule.bridge_nn q10 q20 true q22 q78) :)
     have q81 := Tropic.Step.prod_nz Mist.kit q16 q19 q20 (@Eq.refl ℝ q20) q76 q80
     have q82 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q16) (Real.log q19)) (Real.log q20)) false (Mist.Rule.log_mul _ _ _ rfl q81)
     have q83 := Tropic.Lin.ofGood _ _ _ q37 _ _ _ (@Tropic.spot_intro _ q47 8 _ 73 rfl rfl) q82
     have q84 := Mist.Rule.bridge_pn q10 q11 false q14 (@And.left _ _ (@Model.rho_basic _ w P))
     have q85 := Tropic.Lin.ofGood _ _ true q37 true _ _ q61 (Mist.Rule.bridge_lr q10 q20 false q22 q84)
     have q86 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 73 8)) q83 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 10))) q85
     have q96 := fun (q30 : ¬Tropic.Good Mist.kit false false q31) => have q69 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q17 q18 q30) :); have q70 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q19)
       (Real.log q18)) true q69 :); have q87 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 5))) (Tropic.Lin.ofGood _ _ _ q37 _ _ _ q52 q70) _ q86 :); have q89 := (fun
       (q36 : ¬Tropic.Good Mist.kit true true q37) => Tropic.Lin.finish Mist.kit q47 true q37 true (Tropic.Pack.spot (Nat.pow 73 0)) (@Tropic.spot_intro _ _ 0 q37 73 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 0)) (Tropic.Pack.spot (Nat.pow 73 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 2))))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 5)) (Tropic.Pack.spot (Nat.pow 73 1))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 73 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 3)) (Tropic.Pack.spot (Nat.pow 73 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 7)))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 8)) (Tropic.Pack.spot (Nat.pow 73 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 73 10)) (Tropic.Pack.spot (Nat.pow 73 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 2))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 5)))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 10)))))) (Tropic.Lin.plus _ _ _ _ _ q68 _ q87) 0 (@Tropic.checked _ q47 _ 73 rfl rfl) q36 :); have q91 := (fun
       (q32 : ¬Tropic.Good Mist.kit true true q18) => Mist.Rule.bridge_s _ _ false q35 q32 (Classical.byContradiction q89) :); have q92 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q17 q18 q30) :);
       have q93 := (Mist.Rule.bridge_nn q19 q18 true q92 (Classical.byContradiction q91) :); have q94 := (Tropic.Step.prod_sign _ _ q19 q20 rfl _ true q29 q93 :);
       (Mist.Rule.bridge_pn q10 q11 false q14 (@And.left _ _ (@Model.rho_basic _ w P)) (Mist.Rule.bridge_nn q10 q20 true q22 q94) :)
     have q97 := Tropic.Step.of_zero _ _ true (Classical.byContradiction q96)
     have q98 := @Iff.mpr (Tropic.Good Mist.kit true false q40) (Tropic.Good Mist.kit true false q23) (Mist.Rule.eq_sign _ q23 false good) (Classical.byContradiction q28)
     have q102 := fun (q8 : Tropic.Good Mist.kit true true q3) => have q99 := (Mist.Rule.bridge_nn q17 q43 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q17 q43) (@And.right _ _ (@delta_compare E w _)))
       (Tropic.Step.prod_sign _ _ _ q43 rfl _ _ q98 q8) :); have q100 := (Tropic.Step.prod_sign _ _ q19 q20 rfl _ true q29 (Mist.Rule.bridge_nn q19 q17 true q97 q99) :);
       (Mist.Rule.bridge_pn q10 q11 false q14 (@And.left _ _ (@Model.rho_basic _ w P)) (Mist.Rule.bridge_nn q10 q20 true q22 q100) :)
     have q104 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q47 _ (@Tropic.Lin.req _ q47 _ _ (@Tropic.spot_intro _ q47 14 _ 73 rfl rfl) _ _ q49 (@Mist.Rule.eq_log q40 q23 good))) 2
     have q105 := Tropic.spot_intro Mist.kit q47 13 (Real.log q2) 73 rfl rfl
     have q106 := Tropic.spot_intro Mist.kit q47 12 (Real.log q3) 73 rfl rfl
     have q107 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q3)
     have q108 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q47 11 q39 73 rfl rfl) _ _ q106 _ _ q105 q107
     have q109 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q108) _ (Tropic.Lin.rzPlus _ _ _ q104 _ q50)
     have q110 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q47 _ _ (@Tropic.spot_intro _ q47 14 _ 73 rfl rfl) _ _ (@Tropic.spot_intro _ q47 15 _ 73 rfl rfl) _ _ (@Tropic.spot_intro _ q47 16 _ 73 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg _ q47 _
       (@Tropic.Lin.radd _ q47 _ _ (@Tropic.spot_intro _ q47 17 _ 73 rfl rfl) _ _ (@Tropic.spot_intro _ q47 18 _ 73 rfl rfl) _ _ (@Tropic.spot_intro _ q47 16 _ 73 rfl rfl) (@Tropic.Op.subRow _ _ _)))
     have q111 := Tropic.spot_intro Mist.kit q47 19 (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q42)) 73 rfl rfl
     have q112 := Tropic.spot_intro Mist.kit q47 18 (Real.log q42) 73 rfl rfl
     have q113 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q42)
     have q114 := Tropic.Lin.radd _ _ _ _ q111 _ _ q112 _ _ q105 q113
     have q115 := Tropic.spot_intro Mist.kit q47 14 (Real.log q40) 73 rfl rfl
     have q116 := Tropic.Lin.radd _ _ _ _ q115 _ _ q106 _ _ (@Tropic.spot_intro _ q47 20 _ 73 rfl rfl) rfl
     have q117 := Tropic.Lin.rzPlus _ _ _ q110 _ (Tropic.Lin.rzPlus _ _ _ q114 _ q116)
     have q118 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q47 q44 _ (@Tropic.spot_intro _ q47 21 q44 73 rfl rfl) _ _ (@Tropic.spot_intro _ q47 22 _ 73 rfl rfl) _ _ (@Tropic.spot_intro _ q47 20 _ 73 rfl rfl) (@Tropic.Op.subRow _ _ _))
     have q119 := Tropic.spot_intro Mist.kit q47 23 (Tropic.Op.sub Mist.kit (Real.log q17) (Real.log q43)) 73 rfl rfl
     have q120 := Tropic.spot_intro Mist.kit q47 22 (Real.log q43) 73 rfl rfl
     have q121 := Tropic.spot_intro Mist.kit q47 24 (Real.log q17) 73 rfl rfl
     have q122 := Tropic.Op.subRow Mist.kit (Real.log q17) (Real.log q43)
     have q123 := Tropic.Lin.radd _ _ _ _ q119 _ _ q120 _ _ q121 q122
     have q124 := Tropic.spot_intro Mist.kit q47 25 (Tropic.Op.sub Mist.kit (Real.log q45) (Real.log q18)) 73 rfl rfl
     have q125 := Tropic.spot_intro Mist.kit q47 26 (Real.log q45) 73 rfl rfl
     have q126 := Tropic.Op.subRow Mist.kit (Real.log q45) (Real.log q18)
     have q127 := Tropic.Lin.radd _ _ _ _ q124 _ _ q51 _ _ q125 q126
     have q128 := Tropic.Lin.radd _ _ _ _ q48 _ _ q125 _ _ (@Tropic.spot_intro _ q47 27 _ 73 rfl rfl) rfl
     have q129 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q118 _ q123) _ (Tropic.Lin.rzPlus _ _ _ q127 _ q128)
     have q130 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q47 _ _ (@Tropic.spot_intro _ q47 28 _ 73 rfl rfl) _ _ (@Tropic.spot_intro _ q47 29 _ 73 rfl rfl) _ _ (@Tropic.spot_intro _ q47 27 _ 73 rfl rfl) (@Tropic.Op.subRow _ _ _))
     have q131 := Tropic.spot_intro Mist.kit q47 15 (Real.log q41) 73 rfl rfl
     have q132 := Tropic.spot_intro Mist.kit q47 30 (Tropic.Op.sub Mist.kit (Real.log q41) (Real.log q46)) 73 rfl rfl
     have q133 := Tropic.spot_intro Mist.kit q47 29 (Real.log q46) 73 rfl rfl
     have q134 := Tropic.Op.subRow Mist.kit (Real.log q41) (Real.log q46)
     have q135 := Tropic.Lin.radd _ _ _ _ q132 _ _ q133 _ _ q131 q134
     have q136 := Tropic.spot_intro Mist.kit q47 31 (Tropic.Op.sub Mist.kit (Real.log q19) (Real.log q17)) 73 rfl rfl
     have q137 := Tropic.Op.subRow Mist.kit (Real.log q19) (Real.log q17)
     have q138 := Tropic.Lin.radd _ _ _ _ q136 _ _ q121 _ _ q53 q137
     have q139 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q52 _ _ q51 _ _ q53 q54)
     have q140 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q130 _ q135) _ (Tropic.Lin.rzPlus _ _ _ q138 _ q139)
     have q141 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q109 _ q117) _ (Tropic.Lin.rzPlus _ _ _ q129 _ q140)
     have q142 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 4))) (Tropic.Lin.ofGood _ _ _ q39 _ _ _ q49 q67) 3
     have q143 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q39 _ q141) _ q142
     have q147 := fun (q144 : Tropic.Good Mist.kit false false q40) => have q145 := (@Iff.mp (Tropic.Good Mist.kit true true q40) (Tropic.Good Mist.kit true true q23) (Mist.Rule.eq_sign _ q23 true good)
       (Tropic.Step.of_zero Mist.kit q40 true q144) :); (Mist.Rule.bridge_pn q10 q11 false q14 (@And.left _ _ (@Model.rho_basic _ w P)) (Mist.Rule.bridge_nn q10 q23 true q72 q145) :)
     have q164 := fun (q161 : Tropic.Good Mist.kit true true q19) => have q162 := (Mist.Rule.bridge_nn q10 q20 true q22 (Tropic.Step.prod_sign _ _ _ q20 rfl _ _ q29 q161) :);
       (Mist.Rule.bridge_pn q10 q11 false q14 (@And.left _ _ (@Model.rho_basic _ w P)) q162 :)
     have q234 := Tropic.spot_intro Mist.kit q47 33 (Real.log q11) 73 rfl rfl
     have q235 := Tropic.spot_intro Mist.kit q47 32 (Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q11)) 73 rfl rfl
     have q236 := Tropic.Op.subRow Mist.kit (Real.log q10) (Real.log q11)
     have q237 := Tropic.Lin.radd _ _ _ _ q235 _ _ q234 _ _ q56 q236
     have q238 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q108) _ (Tropic.Lin.rzNeg _ _ _ q237)
     have q239 := Tropic.Lin.rzPlus _ _ _ q238 _ (@Tropic.Lin.rzPlus _ q47 _ q104 _ (@Tropic.Lin.rzTimes _ q47 _ q50 2))
     have q240 := Tropic.Lin.rzPlus _ _ _ q239 _ (@Tropic.Lin.rzPlus _ q47 _ q110 _ (@Tropic.Lin.rzPlus _ q47 _ q114 _ (@Tropic.Lin.rzPlus _ q47 _ q116 _ q118)))
     have q241 := Tropic.spot_intro Mist.kit q47 34 (Tropic.Op.sub Mist.kit (Real.log q45) (Real.log q11)) 73 rfl rfl
     have q242 := Tropic.Op.subRow Mist.kit (Real.log q45) (Real.log q11)
     have q243 := Tropic.Lin.radd _ _ _ _ q241 _ _ q234 _ _ q125 q242
     have q244 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q123 _ q243) _ (Tropic.Lin.rzPlus _ _ _ q128 _ q130)
     have q245 := Tropic.Lin.rzPlus _ _ _ q244 _ (@Tropic.Lin.rzPlus _ q47 _ (@Tropic.Lin.rzPlus _ q47 _ q135 _ q138) _ q65)
     have q246 := Tropic.Lin.ofZero _ _ true q39 _ (Tropic.Lin.rzPlus _ _ _ q240 _ q245)
     have q249 := fun (q247 : ¬Tropic.Good Mist.kit true false q12) => Iff.mp (Tropic.Op.ltNot Mist.kit q11 q10) b (@Iff.mpr _ _ (Tropic.Op.leSub Mist.kit q10 q11) (@Tropic.Step.sign_cover _ q12 q247))
     have q252 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 4))) (Tropic.Lin.ofGood _ _ _ q39 _ _ _ q49 q67) 4
     have q259 := fun (q254 : Tropic.Good Mist.kit false false q3) => have q255 := (Tropic.Step.prod_sign _ _ _ q43 rfl _ _ q98 (Tropic.Step.of_zero Mist.kit q3 true q254) :); have q256 := (Mist.Rule.bridge_nn q17 q43 true (@Iff.mp _ _
       (@Tropic.Op.leSub _ q17 q43) (@And.right _ _ (@delta_compare E w _))) q255 :); have q257 := (Tropic.Step.prod_sign _ _ q19 q20 rfl _ true q29 (Mist.Rule.bridge_nn q19 q17 true q97 q256) :);
       (Mist.Rule.bridge_pn q10 q11 false q14 (@And.left _ _ (@Model.rho_basic _ w P)) (Mist.Rule.bridge_nn q10 q20 true q22 q257) :)
     have q260 := Tropic.Step.prod_nz Mist.kit q40 q3 q43 rfl q147 q259
     have q261 := Tropic.Step.of_zero Mist.kit q44 false (Mist.Rule.log_mul _ _ _ rfl q260)
     have q262 := Tropic.Lin.ofGood _ _ _ q39 _ _ _ (Tropic.spot_intro Mist.kit q47 21 q44 73 rfl rfl) q261
     have q269 := fun (q266 : Tropic.Good Mist.kit true true q17) => have q267 := (Tropic.Step.prod_sign _ _ q19 q20 rfl _ true q29 (Mist.Rule.bridge_nn q19 q17 true q97 q266) :);
       (Mist.Rule.bridge_pn q10 q11 false q14 (@And.left _ _ (@Model.rho_basic _ w P)) (Mist.Rule.bridge_nn q10 q20 true q22 q267) :)
     have q270 := Mist.Rule.bridge_lr q17 q43 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q17 q43) (@And.right _ _ (@delta_compare E w _))) q269
     have q271 := Tropic.Lin.ofGood _ _ true q39 true _ _ q119 q270
     have q276 := Mist.Rule.bridge_eq _ _ (Classical.byContradiction q96)
     have q277 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q19) (Real.log q17)) true q276
     have q279 := Tropic.Lin.ofGood _ _ _ q39 _ _ _ (@Tropic.spot_intro _ q47 8 _ 73 rfl rfl) q82
     have q280 := Tropic.Lin.ofGood _ _ true q39 true _ _ q61 (Mist.Rule.bridge_lr q10 q20 false q22 q84)
     have q281 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 73 8)) q279 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 10))) q280
     have q291 := fun (q1 : ¬q2 ≤ q3) => have q7 := (fun (q4 : ¬Tropic.Good Mist.kit true false q5) => have q6 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q5) (Tropic.Op.leSub Mist.kit q2 q3) (Tropic.Step.sign_cover _ _ q4) :);
       (q1 q6 :) :); have q152 := (fun (q148 : Tropic.Good Mist.kit false false q41) => have q149 := (Tropic.Step.prod_sign _ _ _ q42 rfl _ _ q98 (Tropic.Step.of_zero Mist.kit q41 true q148) :); have q150 := (Mist.Rule.bridge_nn q2 q42 true
       (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q42) (@And.left _ _ (@delta_compare E w _))) q149 :); (Mist.Rule.bridge_np q2 q3 false (Classical.byContradiction q7) q102 q150 :) :);
       have q153 := (Tropic.Step.prod_nz Mist.kit q40 q41 q42 rfl q147 q152 :); have q154 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q40) (Real.log q41)) (Real.log q42)) false
       (Mist.Rule.log_mul _ _ _ rfl q153) :); have q155 := (Tropic.Lin.ofGood _ _ _ q39 _ _ _ (@Tropic.spot_intro _ q47 17 _ 73 rfl rfl) q154 :); have q156 := (Mist.Rule.bridge_np q2 q3 false (Classical.byContradiction q7) q102 :);
       have q157 := (Mist.Rule.bridge_lr q2 q42 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q42) (@And.left _ _ (@delta_compare E w _))) q156 :); have q158 := (Tropic.Lin.ofGood _ _ true q39 true _ _ q111 q157 :); have q201 := (fun
       (q195 : Tropic.Good Mist.kit false false q45) => have q196 := (Tropic.Step.prod_sign _ _ _ q46 rfl _ _ q29 (Tropic.Step.of_zero _ _ true q195) :); have q197 := (Mist.Rule.bridge_nn q41 q46 true (@Iff.mp _ _
       (@Tropic.Op.leSub _ q41 q46) (@And.left _ _ (@Model.rho_sub_rules _ w P Q))) q196 :); have q198 := (Tropic.Step.prod_sign Mist.kit q40 q41 q42 (@Eq.refl ℝ q42) false true q98 q197 :); have q199 := (Mist.Rule.bridge_nn q2 q42 true
       (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q42) (@And.left _ _ (@delta_compare E w _))) q198 :); (Mist.Rule.bridge_np q2 q3 false (Classical.byContradiction q7) q102 q199 :) :); have q202 := (Tropic.Step.prod_nz Mist.kit q16 q45 q46
       (@Eq.refl ℝ q46) q76 q201 :); have q203 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q16) (Real.log q45)) (Real.log q46)) false (Mist.Rule.log_mul _ _ _ rfl q202) :);
       have q204 := (Tropic.Lin.ofGood _ _ _ q39 _ _ _ (@Tropic.spot_intro _ q47 28 _ 73 rfl rfl) q203 :); have q212 := (fun (q209 : Tropic.Good Mist.kit true true q41) => have q210 := (Mist.Rule.bridge_nn q2 q42 true (@Iff.mp _ _
       (@Tropic.Op.leSub _ q2 q42) (@And.left _ _ (@delta_compare E w _))) (Tropic.Step.prod_sign _ _ _ q42 rfl _ _ q98 q209) :); (Mist.Rule.bridge_np q2 q3 false (Classical.byContradiction q7) q102 q210 :) :);
       have q213 := (Mist.Rule.bridge_lr q41 q46 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q41 q46) (@And.left _ _ (@Model.rho_sub_rules _ w P Q))) q212 :); have q214 := (Tropic.Lin.ofGood _ _ true q39 true _ _ q132 q213 :); have q224 := (fun
       (q222 : Tropic.Good Mist.kit true true q5) => q1 (@Iff.mpr _ _ (Tropic.Op.leSub Mist.kit q2 q3) q222) :); have q231 := (fun (q103 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q45 q11)) =>
       have q169 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q11 q18 q103) :); have q175 := (fun (q168 : Tropic.Good Mist.kit true true q18) => have q170 := (Tropic.Step.prod_sign _ _ q45 q46 rfl _ true q29
       (Mist.Rule.bridge_nn q45 q18 true q169 q168) :); have q171 := (Mist.Rule.bridge_nn q41 q46 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q41 q46) (@And.left _ _ (@Model.rho_sub_rules _ w P Q))) q170 :);
       have q172 := (Tropic.Step.prod_sign Mist.kit q40 q41 q42 (@Eq.refl ℝ q42) false true q98 q171 :); have q173 := (Mist.Rule.bridge_nn q2 q42 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q42) (@And.left _ _ (@delta_compare E w _))) q172 :);
       (Mist.Rule.bridge_np q2 q3 false (Classical.byContradiction q7) q102 q173 :) :); have q177 := (fun (q160 : ¬Tropic.Good Mist.kit false false q31) => have q165 := (Tropic.Step.of_zero _ _ true
       (Tropic.Op.maxComp Mist.kit q17 q18 q160) :); have q166 := (Tropic.Lin.ofGood _ _ true q37 true _ _ q52 (Mist.Rule.bridge_lr q19 q18 false q165 q164) :); have q167 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 73 5))) q166 _ q86 :); (Tropic.Lin.finish Mist.kit q47 true q37 true (Tropic.Pack.spot (Nat.pow 73 0)) (Tropic.spot_intro Mist.kit q47 0 q37 73 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 0)) (Tropic.Pack.spot (Nat.pow 73 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 73 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 5)) (Tropic.Pack.spot (Nat.pow 73 1))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 73 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 3)) (Tropic.Pack.spot (Nat.pow 73 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 7)))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 8)) (Tropic.Pack.spot (Nat.pow 73 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 10))
       (Tropic.Pack.spot (Nat.pow 73 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 2))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 5)))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 10)))))) (Tropic.Lin.plus _ _ _ _ _ q68 _ q167) 0 (@Tropic.checked _ q47 _ 73 rfl rfl)
       (Mist.Rule.bridge_s q10 q18 false q35 q175) :) :); have q178 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q177) :); have q183 := (fun (q159 : Tropic.Good Mist.kit false false q3) =>
       have q179 := (Tropic.Step.prod_sign _ _ _ q43 rfl _ _ q98 (Tropic.Step.of_zero Mist.kit q3 true q159) :); have q180 := (Mist.Rule.bridge_nn q17 q43 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q17 q43) (@And.right _ _
       (@delta_compare E w _))) q179 :); have q181 := (Tropic.Step.prod_sign _ _ q19 q20 rfl _ true q29 (Mist.Rule.bridge_nn q19 q17 true q178 q180) :); (Mist.Rule.bridge_pn q10 q11 false q14 (@And.left _ _ (@Model.rho_basic _ w P))
       (Mist.Rule.bridge_nn q10 q20 true q22 q181) :) :); have q184 := (Tropic.Step.prod_nz Mist.kit q40 q3 q43 rfl q147 q183 :); have q185 := (Tropic.Step.of_zero Mist.kit q44 false (Mist.Rule.log_mul _ _ _ rfl q184) :);
       have q186 := (Tropic.Lin.ofGood _ _ _ q39 _ _ _ (Tropic.spot_intro Mist.kit q47 21 q44 73 rfl rfl) q185 :); have q187 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 19))) q158 (Tropic.Pack.spot
       (Nat.pow 73 21)) q186 :); have q188 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 73 17)) q155 _ q187 :); have q192 := (fun (q189 : Tropic.Good Mist.kit true true q17) =>
       have q190 := (Tropic.Step.prod_sign _ _ q19 q20 rfl _ true q29 (Mist.Rule.bridge_nn q19 q17 true q178 q189) :); (Mist.Rule.bridge_pn q10 q11 false q14 (@And.left _ _ (@Model.rho_basic _ w P))
       (Mist.Rule.bridge_nn q10 q20 true q22 q190) :) :); have q193 := (Mist.Rule.bridge_lr q17 q43 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q17 q43) (@And.right _ _ (@delta_compare E w _))) q192 :);
       have q194 := (Tropic.Lin.ofGood _ _ true q39 true _ _ q119 q193 :); have q205 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q11 q18 q103) :); have q206 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q45)
       (Real.log q18)) true q205 :); have q207 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 25))) (Tropic.Lin.ofGood _ _ _ q39 _ _ _ q124 q206) (Tropic.Pack.spot (Nat.pow 73 28)) q204 :);
       have q208 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 23))) q194 _ q207 :); have q215 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q177) :); have q216 := (Tropic.Step.of_zero Mist.kit
       (Tropic.Op.sub Mist.kit (Real.log q19) (Real.log q17)) true q215 :); have q217 := (Mist.Rule.bridge_l q19 q18 false (Tropic.Op.maxY Mist.kit q17 q18) q175 :); have q218 := (Tropic.Lin.ofGood _ _ true q39 false _ _ q52 q217 :);
       have q219 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 31))) (Tropic.Lin.ofGood _ _ _ q39 _ _ _ q136 q216) (Tropic.Pack.spot (Nat.pow 73 5)) q218 :); have q220 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 30))) q214 _ q219 :); have q221 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q143 _ q188) _ (Tropic.Lin.plus _ _ _ _ _ q208 _ q220) :); have q229 := (fun
       (q225 : Tropic.Good Mist.kit true true q3) => have q226 := (Mist.Rule.bridge_nn q17 q43 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q17 q43) (@And.right _ _ (@delta_compare E w _))) (Tropic.Step.prod_sign _ _ _ q43 rfl _ _ q98 q225) :);
       have q227 := (Tropic.Step.prod_sign _ _ q19 q20 rfl _ true q29 (Mist.Rule.bridge_nn q19 q17 true q178 q226) :); (Mist.Rule.bridge_pn q10 q11 false q14 (@And.left _ _ (@Model.rho_basic _ w P))
       (Mist.Rule.bridge_nn q10 q20 true q22 q227) :) :); (Tropic.Lin.finish Mist.kit q47 true q39 true (Tropic.Pack.spot (Nat.pow 73 11)) (Tropic.spot_intro Mist.kit q47 11 q39 73 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 11)) (Tropic.Pack.spot (Nat.pow 73 12))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 73 13))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 4))))) 2) (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 73 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 14)) (Tropic.Pack.spot (Nat.pow 73 15)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 16)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 17)) (Tropic.Pack.spot (Nat.pow 73 18))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 73 16)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 19)) (Tropic.Pack.spot (Nat.pow 73 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 13)))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 14)) (Tropic.Pack.spot (Nat.pow 73 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 20))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 21)) (Tropic.Pack.spot (Nat.pow 73 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 23))
       (Tropic.Pack.spot (Nat.pow 73 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 24))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 25)) (Tropic.Pack.spot (Nat.pow 73 1))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 73 26)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 3)) (Tropic.Pack.spot (Nat.pow 73 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 27)))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 28)) (Tropic.Pack.spot (Nat.pow 73 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 27))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 30)) (Tropic.Pack.spot (Nat.pow 73 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 31))
       (Tropic.Pack.spot (Nat.pow 73 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 5)) (Tropic.Pack.spot (Nat.pow 73 1))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 73 6))))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 4))) 3)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 17)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 73 19))) (Tropic.Pack.spot (Nat.pow 73 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 23))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 25)))
       (Tropic.Pack.spot (Nat.pow 73 28)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 30))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 31))) (Tropic.Pack.spot (Nat.pow 73 5)))))) q221 0
       (@Tropic.checked _ q47 _ 73 rfl rfl) (Mist.Rule.bridge_s q2 q3 false q224 q229) :) :); have q232 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q231) :); have q263 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 73 19))) q158 (Tropic.Pack.spot (Nat.pow 73 21)) q262 :); have q264 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 73 17)) q155 _ q263 :); have q272 := (Mist.Rule.bridge_eq _ _
       (Classical.byContradiction q231) :); have q273 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q45) (Real.log q11)) true q272 :); have q274 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 73 34))) (Tropic.Lin.ofGood _ _ _ q39 _ _ _ q241 q273) (Tropic.Pack.spot (Nat.pow 73 28)) q204 :); have q275 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 23))) q271 _ q274 :);
       have q278 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 30))) q214 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 31))) (Tropic.Lin.ofGood _ _ _ q39 _ _ _ q136 q277) :);
       have q282 := (Tropic.Lin.plus _ _ _ _ _ q275 _ (Tropic.Lin.plus _ _ _ _ _ q278 _ q281) :); have q284 := (fun (q233 : ¬Tropic.Good Mist.kit true true q11) => have q250 := (Mist.Rule.bridge_l q10 q11 false
       (Classical.byContradiction q249) q233 :); have q251 := (Tropic.Lin.ofGood _ _ true q39 false _ _ q235 q250 :); have q253 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 73 32)) q251 _ q252 :);
       have q265 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q246 _ q253) _ q264 :); (Tropic.Lin.finish Mist.kit q47 true q39 true (Tropic.Pack.spot (Nat.pow 73 11)) (Tropic.spot_intro Mist.kit q47 11 q39 73 rfl rfl)
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 11)) (Tropic.Pack.spot
       (Nat.pow 73 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 13))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 32)) (Tropic.Pack.spot (Nat.pow 73 33))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 73 2)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 4))))) 2) (Tropic.Pack.times
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 4))))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 73 14)) (Tropic.Pack.spot (Nat.pow 73 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 16)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 17)) (Tropic.Pack.spot (Nat.pow 73 18)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 16)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 19)) (Tropic.Pack.spot (Nat.pow 73 18))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 73 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 14)) (Tropic.Pack.spot (Nat.pow 73 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 20)))) (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 21)) (Tropic.Pack.spot (Nat.pow 73 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 20))))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 23)) (Tropic.Pack.spot (Nat.pow 73 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 24)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 34))
       (Tropic.Pack.spot (Nat.pow 73 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 26))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 3)) (Tropic.Pack.spot (Nat.pow 73 26))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 73 27)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 28)) (Tropic.Pack.spot (Nat.pow 73 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 27)))))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 30)) (Tropic.Pack.spot (Nat.pow 73 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 15)))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 73 31)) (Tropic.Pack.spot (Nat.pow 73 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 3)) (Tropic.Pack.spot
       (Nat.pow 73 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 8)) (Tropic.Pack.spot (Nat.pow 73 9))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 73 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 10)) (Tropic.Pack.spot (Nat.pow 73 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 2))))))))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 73 32)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 4))) 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 17)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 73 19))) (Tropic.Pack.spot (Nat.pow 73 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 23))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 34)))
       (Tropic.Pack.spot (Nat.pow 73 28)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 31)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 8))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 10))))))) (Tropic.Lin.plus _ _ _ _ _ q265 _ q282) 0 (@Tropic.checked _ q47 _ 73 rfl rfl) (Mist.Rule.bridge_s q2 q3 false q224 q102) :) :);
       have q285 := (Mist.Rule.bridge_nn q45 q11 true q232 (Classical.byContradiction q284) :); have q286 := (Tropic.Step.prod_sign _ _ q45 q46 rfl _ true q29 q285 :); have q287 := (Mist.Rule.bridge_nn q41 q46 true (@Iff.mp _ _
       (@Tropic.Op.leSub _ q41 q46) (@And.left _ _ (@Model.rho_sub_rules _ w P Q))) q286 :); have q288 := (Tropic.Step.prod_sign Mist.kit q40 q41 q42 (@Eq.refl ℝ q42) false true q98 q287 :); have q289 := (Mist.Rule.bridge_nn q2 q42 true
       (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q42) (@And.left _ _ (@delta_compare E w _))) q288 :); (Mist.Rule.bridge_np q2 q3 false (Classical.byContradiction q7) q102 q289 :)
     exact Classical.byContradiction q291)
  · filter_upwards [E.rim_lt w r] with x a
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := E.delta w (P - Q)
     let q3 := E.delta w (DFunLike.coe pr x - Q)
     let q5 := Tropic.Op.sub Mist.kit q2 q3
     let q10 := Model.rho E.toModel w P
     have q12 := fun (q9 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit r q10)) => have q11 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit r q10)) (Tropic.Op.leSub Mist.kit r q10) q9 :);
       (Iff.mp (Tropic.Op.ltNot Mist.kit q10 r) hp q11 :)
     let q13 := Model.rho E.toModel w Q
     have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q15 := World.loss w 2
     let q16 := Model.rho E.toModel w (DFunLike.coe pr x)
     let q17 := Model.rho E.toModel w (DFunLike.coe pr x - Q)
     let q18 := Tropic.Op.sup Mist.kit q16 q17
     let q19 := Tropic.Op.mul Mist.kit q15 q18
     have q20 := Model.rho_sub_rules E.toModel w (DFunLike.coe pr x) Q
     have q21 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q13 q19)) (Tropic.Op.leSub Mist.kit q13 q19) (And.right (And.right q20))
     let q22 := Tropic.Step.one Mist.kit
     have q23 := Mist.Rule.eq_sign _ q22 false (@World.loss_ultra _ qi1 2)
     have q25 := @Iff.mp (q17 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q17 q22)) (Tropic.Op.leSub Mist.kit q17 q22) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w _)))
     have q27 := fun (q24 : ¬Tropic.Good Mist.kit true false q22) => Mist.Rule.bridge_np q17 q22 true q25 q24 (@And.left _ _ (@Model.rho_basic _ w _))
     have q28 := @Iff.mpr (Tropic.Good Mist.kit true false q15) (Tropic.Good Mist.kit true false q22) q23 (Classical.byContradiction q27)
     let q30 := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q3)
     let q31 := slack E w
     let q32 := Model.rho E.toModel w (P - Q)
     let q33 := Tropic.Op.mul Mist.kit q31 q32
     let q34 := Tropic.Op.mul Mist.kit q31 q3
     let q35 := Tropic.Op.sup Mist.kit q10 q13
     let q36 := Real.log q35
     let q37 := Tropic.Op.mul Mist.kit q15 q35
     let q38 := Tropic.Op.sub Mist.kit (Real.log r) (Real.log q10)
     let q39 := Tropic.Op.sub Mist.kit (Real.log r) (Real.log q16)
     let q40 : (Tropic.Basis Mist.kit) := { base := 77, env := Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q30) fun h => Real.log q3)
                                              (Tropic.fork Mist.kit 2 (fun h => Real.log q2) fun h => Real.log q31)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q22) fun h => Real.log q32) (Tropic.fork Mist.kit 6
                                              (fun h => Tropic.Op.add Mist.kit (Real.log q31) (Real.log q32)) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q31) (Real.log q32)) (Real.log q33))
                                              fun h => Real.log q33)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q33)) fun h => Tropic.Op.add Mist.kit
                                              (Real.log q31) (Real.log q3)) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q31) (Real.log q3)) (Real.log q34)) (Tropic.fork Mist.kit 12 (fun h =>
                                              Real.log q34) fun h => Tropic.Op.sub Mist.kit (Real.log q17) (Real.log q34)))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => Real.log q17) fun h => Tropic.Op.sub Mist.kit
                                              (Real.log q15) (Real.log q31)) (Tropic.fork Mist.kit 16 (fun h => Real.log q15) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit q36 (Real.log q13)) fun h => Real.log q13)))))
                                              (Tropic.fork Mist.kit 27 (Tropic.fork Mist.kit 22 (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 19 (fun h => q36) fun h => Tropic.Op.add Mist.kit (Real.log q15) q36) (Tropic.fork Mist.kit 21
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q15) q36) (Real.log q37)) fun h => Real.log q37)) (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 23 (fun h => Tropic.Op.sub Mist.kit (Real.log q32) (Real.log q37))
       fun h => Tropic.Op.sub Mist.kit (Real.log q18) (Real.log q17)) (Tropic.fork Mist.kit 25 (fun h => Real.log q18) (Tropic.fork Mist.kit 26 (fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q18)) fun h => Tropic.Op.sub Mist.kit
       (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q18)) (Real.log q19))))) (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q19) fun h => Tropic.Op.sub Mist.kit (Real.log q13)
       (Real.log q19)) (Tropic.fork Mist.kit 30 (fun h => Tropic.Op.sub Mist.kit (Real.log r) (Real.log q13)) (Tropic.fork Mist.kit 31 (fun h => Real.log r) fun h => q38))) (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 33 (fun h =>
       Real.log q10) fun h => Tropic.Op.sub Mist.kit q36 (Real.log q10)) (Tropic.fork Mist.kit 35 (fun h => q39) (Tropic.fork Mist.kit 36 (fun h => Real.log q16) fun h => Tropic.Op.sub Mist.kit (Real.log q18) (Real.log q16)))))) }
     have q41 := Tropic.spot_intro Mist.kit q40 36 (Real.log q16) 77 rfl rfl
     have q42 := Tropic.spot_intro Mist.kit q40 31 (Real.log r) 77 rfl rfl
     have q43 := Tropic.Op.subRow Mist.kit (Real.log r) (Real.log q16)
     have q44 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q40 35 q39 77 rfl rfl) _ _ q41 _ _ q42 q43
     have q45 := Tropic.spot_intro Mist.kit q40 18 (Real.log q13) 77 rfl rfl
     have q46 := Tropic.Op.subRow Mist.kit (Real.log r) (Real.log q13)
     have q47 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q40 30 _ 77 rfl rfl) _ _ q45 _ _ q42 q46
     have q48 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q44) _ q47
     have q49 := Tropic.spot_intro Mist.kit q40 3 (Real.log q31) 77 rfl rfl
     have q50 := Tropic.spot_intro Mist.kit q40 4 (Real.log q22) 77 rfl rfl
     have q51 := Tropic.Lin.req _ _ _ _ q49 _ _ q50 (Mist.Rule.eq_log _ q22 good)
     have q52 := Tropic.spot_intro Mist.kit q40 16 (Real.log q15) 77 rfl rfl
     have q53 := Tropic.Op.subRow Mist.kit (Real.log q15) (Real.log q31)
     have q54 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q40 15 _ 77 rfl rfl) _ _ q49 _ _ q52 q53
     have q55 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q51) _ q54
     have q56 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q40 _ _ (@Tropic.spot_intro _ q40 27 _ 77 rfl rfl) _ _ (@Tropic.spot_intro _ q40 28 _ 77 rfl rfl) _ _ (@Tropic.spot_intro _ q40 26 _ 77 rfl rfl) (@Tropic.Op.subRow _ _ _))
     have q57 := Tropic.spot_intro Mist.kit q40 29 (Tropic.Op.sub Mist.kit (Real.log q13) (Real.log q19)) 77 rfl rfl
     have q58 := Tropic.spot_intro Mist.kit q40 28 (Real.log q19) 77 rfl rfl
     have q59 := Tropic.Op.subRow Mist.kit (Real.log q13) (Real.log q19)
     have q60 := Tropic.Lin.rzPlus _ _ _ q56 _ (Tropic.Lin.radd _ _ _ _ q57 _ _ q58 _ _ q45 q59)
     have q61 := Tropic.spot_intro Mist.kit q40 37 (Tropic.Op.sub Mist.kit (Real.log q18) (Real.log q16)) 77 rfl rfl
     have q62 := Tropic.spot_intro Mist.kit q40 25 (Real.log q18) 77 rfl rfl
     have q63 := Tropic.Op.subRow Mist.kit (Real.log q18) (Real.log q16)
     have q64 := Tropic.Lin.radd _ _ _ _ q52 _ _ q62 _ _ (@Tropic.spot_intro _ q40 26 _ 77 rfl rfl) rfl
     have q65 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q61 _ _ q41 _ _ q62 q63) _ q64
     have q66 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q48 _ q55) _ (Tropic.Lin.rzPlus _ _ _ q65 _ q60)
     have q67 := Mist.Rule.bridge_pn r q10 false q12 (@And.left _ _ (@Model.rho_basic _ w P))
     have q68 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit r q13)) (Tropic.Op.leSub Mist.kit r q13) h
     have q69 := Tropic.Lin.ofGood _ _ true q39 true _ _ (@Tropic.spot_intro _ q40 30 _ 77 rfl rfl) (Mist.Rule.bridge_lr r q13 false q68 q67)
     have q70 := Tropic.Step.of_zero Mist.kit (Real.log q22) true Real.log_one
     have q71 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 30))) q69 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 4))) (Tropic.Lin.ofGood _ _ _ q39 _ _ _ q50 q70)
     have q72 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q39 _ q66) _ q71
     have q74 := @Iff.mp (q13 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q13 q22)) (Tropic.Op.leSub Mist.kit q13 q22) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w Q)))
     have q77 := fun (q73 : Tropic.Good Mist.kit true true q15) => have q75 := (Mist.Rule.bridge_nn q13 q22 true q74 (@Iff.mp _ _ (@Mist.Rule.eq_sign q15 q22 _ (@World.loss_ultra _ qi1 2)) q73) :);
       (Mist.Rule.bridge_pn r q10 false q12 (@And.left _ _ (@Model.rho_basic _ w P)) (Mist.Rule.bridge_nn r q13 true q68 q75) :)
     have q78 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q15 q31)) (Tropic.Op.leSub Mist.kit q15 q31) (And.right (slack_basic E w))
     have q79 := Tropic.Lin.ofGood _ _ true q39 true _ _ (@Tropic.spot_intro _ q40 15 _ 77 rfl rfl) (Mist.Rule.bridge_lr q15 q31 false q78 q77)
     have q83 := Mist.Rule.eq_sign _ q22 true (@World.loss_ultra _ qi1 2)
     have q87 := fun (q82 : Tropic.Good Mist.kit false false q15) => have q84 := (@Iff.mp (Tropic.Good Mist.kit true true q15) (Tropic.Good Mist.kit true true q22) q83 (Tropic.Step.of_zero Mist.kit q15 true q82) :);
       have q85 := (Mist.Rule.bridge_nn r q13 true q68 (Mist.Rule.bridge_nn q13 q22 true q74 q84) :); (Mist.Rule.bridge_pn r q10 false q12 (@And.left _ _ (@Model.rho_basic _ w P)) q85 :)
     have q92 := fun (q88 : Tropic.Good Mist.kit false false q18) => have q89 := (Tropic.Step.prod_sign _ _ _ q19 rfl _ _ q28 (Tropic.Step.of_zero _ _ true q88) :); have q90 := (Mist.Rule.bridge_nn r q13 true q68
       (Mist.Rule.bridge_nn q13 q19 true q21 q89) :); (Mist.Rule.bridge_pn r q10 false q12 (@And.left _ _ (@Model.rho_basic _ w P)) q90 :)
     have q93 := Tropic.Step.prod_nz Mist.kit q15 q18 q19 (@Eq.refl ℝ q19) q87 q92
     have q94 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q18)) (Real.log q19)) false (Mist.Rule.log_mul _ _ _ rfl q93)
     have q95 := Tropic.Lin.ofGood _ _ _ q39 _ _ _ (@Tropic.spot_intro _ q40 27 _ 77 rfl rfl) q94
     have q98 := fun (q96 : Tropic.Good Mist.kit true true q13) => Mist.Rule.bridge_pn r q10 false q12 (@And.left _ _ (@Model.rho_basic _ w P)) (Mist.Rule.bridge_nn r q13 true q68 q96)
     have q99 := Tropic.Lin.ofGood _ _ true q39 true _ _ q57 (Mist.Rule.bridge_lr q13 q19 false q21 q98)
     have q100 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 77 27)) q95 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 29))) q99
     have q104 := fun (q102 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit r q16)) => have q103 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit r q16)) (Tropic.Op.leSub Mist.kit r q16) q102 :);
       (Iff.mp (Tropic.Op.ltNot Mist.kit q16 r) a q103 :)
     have q112 := fun (q29 : Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q18 q16)) => have q80 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q18) (Real.log q16)) true (Mist.Rule.bridge_eq _ _ q29) :);
       have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 15))) q79 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 37))) (Tropic.Lin.ofGood _ _ _ q39 _ _ _ q61 q80) :);
       have q101 := (Tropic.Lin.plus _ _ _ _ _ q72 _ (Tropic.Lin.plus _ _ _ _ _ q81 _ q100) :); have q110 := (fun (q105 : Tropic.Good Mist.kit true true q16) => have q106 := (Mist.Rule.bridge_nn q18 q16 true
       (Tropic.Step.of_zero _ _ true q29) q105 :); have q107 := (Tropic.Step.prod_sign _ _ q18 q19 rfl _ true q28 q106 :); have q108 := (Mist.Rule.bridge_nn r q13 true q68 (Mist.Rule.bridge_nn q13 q19 true q21 q107) :);
       (Mist.Rule.bridge_pn r q10 false q12 (@And.left _ _ (@Model.rho_basic _ w P)) q108 :) :); (Tropic.Lin.finish Mist.kit q40 true q39 true (Tropic.Pack.spot (Nat.pow 77 35)) (@Tropic.spot_intro _ _ 35 _ 77 rfl rfl) (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.spot (Nat.pow 77 35)) (Tropic.Pack.spot (Nat.pow 77 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 31)))))
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 30)) (Tropic.Pack.spot (Nat.pow 77 18))) (Tropic.Pack.swap
                                                                                                    (Tropic.Pack.spot (Nat.pow 77 31))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 3))
                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 15))
                                                                                                    (Tropic.Pack.spot (Nat.pow 77 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 16)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 37)) (Tropic.Pack.spot (Nat.pow 77 36))) (Tropic.Pack.swap
                                                                                                    (Tropic.Pack.spot (Nat.pow 77 25)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 16)) (Tropic.Pack.spot
                                                                                                    (Nat.pow 77 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 26))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 27)) (Tropic.Pack.spot (Nat.pow 77 28))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                    (Nat.pow 77 26))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 29)) (Tropic.Pack.spot (Nat.pow 77 28)))
                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 18))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 30)))
                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                    (Nat.pow 77 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 37)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 27))
                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 29)))))) q101 0 (@Tropic.checked _ q40 _ 77 rfl rfl)
                                                                                                    (Mist.Rule.bridge_s r q16 false q104 q110) :)
     have q113 := Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q16 q17 q112)
     have q114 := @Iff.mpr (Tropic.Good Mist.kit true false q31) (Tropic.Good Mist.kit true false q22) (Mist.Rule.eq_sign _ q22 false good) (Classical.byContradiction q27)
     have q119 := fun (q8 : Tropic.Good Mist.kit true true q3) => have q115 := (Mist.Rule.bridge_nn q17 q34 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q17 q34) (@And.right _ _ (@delta_compare E w _)))
       (Tropic.Step.prod_sign _ _ _ q34 rfl _ _ q114 q8) :); have q116 := (Tropic.Step.prod_sign _ _ q18 q19 rfl _ true q28 (Mist.Rule.bridge_nn q18 q17 true q113 q115) :); have q117 := (Mist.Rule.bridge_nn r q13 true q68
       (Mist.Rule.bridge_nn q13 q19 true q21 q116) :); (Mist.Rule.bridge_pn r q10 false q12 (@And.left _ _ (@Model.rho_basic _ w P)) q117 :)
     have q125 := fun (q121 : Tropic.Good Mist.kit false false q31) => have q122 := (@Iff.mp (Tropic.Good Mist.kit true true q31) (Tropic.Good Mist.kit true true q22) (Mist.Rule.eq_sign _ q22 true good)
       (Tropic.Step.of_zero Mist.kit q31 true q121) :); have q123 := (Mist.Rule.bridge_nn r q13 true q68 (Mist.Rule.bridge_nn q13 q22 true q74 q122) :); (Mist.Rule.bridge_pn r q10 false q12 (@And.left _ _ (@Model.rho_basic _ w P)) q123 :)
     have q129 := Tropic.spot_intro Mist.kit q40 2 (Real.log q2) 77 rfl rfl
     have q130 := Tropic.spot_intro Mist.kit q40 1 (Real.log q3) 77 rfl rfl
     have q131 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q3)
     have q132 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q40 0 q30 77 rfl rfl) _ _ q130 _ _ q129 q131
     have q133 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q51) 4
     have q134 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q132) _ q133
     have q135 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q40 _ _ q49 _ _ (@Tropic.spot_intro _ q40 5 _ 77 rfl rfl) _ _ (@Tropic.spot_intro _ q40 6 _ 77 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg _ q40 _ (@Tropic.Lin.radd _ q40 _ _
       (@Tropic.spot_intro _ q40 7 _ 77 rfl rfl) _ _ (@Tropic.spot_intro _ q40 8 _ 77 rfl rfl) _ _ (@Tropic.spot_intro _ q40 6 _ 77 rfl rfl) (@Tropic.Op.subRow _ _ _)))
     have q136 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q40 _ _ (@Tropic.spot_intro _ q40 11 _ 77 rfl rfl) _ _ (@Tropic.spot_intro _ q40 12 _ 77 rfl rfl) _ _ (@Tropic.spot_intro _ q40 10 _ 77 rfl rfl) (@Tropic.Op.subRow _ _ _))
     have q137 := Tropic.spot_intro Mist.kit q40 13 (Tropic.Op.sub Mist.kit (Real.log q17) (Real.log q34)) 77 rfl rfl
     have q138 := Tropic.spot_intro Mist.kit q40 12 (Real.log q34) 77 rfl rfl
     have q139 := Tropic.spot_intro Mist.kit q40 14 (Real.log q17) 77 rfl rfl
     have q140 := Tropic.Op.subRow Mist.kit (Real.log q17) (Real.log q34)
     have q141 := Tropic.Lin.radd _ _ _ _ q137 _ _ q138 _ _ q139 q140
     have q142 := Tropic.spot_intro Mist.kit q40 9 (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q33)) 77 rfl rfl
     have q143 := Tropic.spot_intro Mist.kit q40 8 (Real.log q33) 77 rfl rfl
     have q144 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q33)
     have q145 := Tropic.Lin.radd _ _ _ _ q142 _ _ q143 _ _ q129 q144
     have q146 := Tropic.Lin.radd _ _ _ _ q49 _ _ q130 _ _ (@Tropic.spot_intro _ q40 10 _ 77 rfl rfl) rfl
     have q147 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q145 _ q146) _ (Tropic.Lin.rzPlus _ _ _ q136 _ q141)
     have q148 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q134 _ q135) _ q147
     have q149 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q40 _ _ q52 q36 _ (@Tropic.spot_intro _ q40 19 q36 77 rfl rfl) _ _ (@Tropic.spot_intro _ q40 20 _ 77 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg _ q40 _ (@Tropic.Lin.radd _ q40 _ _
       (@Tropic.spot_intro _ q40 21 _ 77 rfl rfl) _ _ (@Tropic.spot_intro _ q40 22 _ 77 rfl rfl) _ _ (@Tropic.spot_intro _ q40 20 _ 77 rfl rfl) (@Tropic.Op.subRow _ _ _)))
     have q150 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q40 17 _ 77 rfl rfl) _ _ q45 _ _ (Tropic.spot_intro Mist.kit q40 19 q36 77 rfl rfl) (Tropic.Op.subRow Mist.kit q36 (Real.log q13))
     have q151 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q54 2) _ q150
     have q152 := Tropic.spot_intro Mist.kit q40 5 (Real.log q32) 77 rfl rfl
     have q153 := Tropic.spot_intro Mist.kit q40 23 (Tropic.Op.sub Mist.kit (Real.log q32) (Real.log q37)) 77 rfl rfl
     have q154 := Tropic.spot_intro Mist.kit q40 22 (Real.log q37) 77 rfl rfl
     have q155 := Tropic.Op.subRow Mist.kit (Real.log q32) (Real.log q37)
     have q156 := Tropic.Lin.radd _ _ _ _ q153 _ _ q154 _ _ q152 q155
     have q157 := Tropic.spot_intro Mist.kit q40 24 (Tropic.Op.sub Mist.kit (Real.log q18) (Real.log q17)) 77 rfl rfl
     have q158 := Tropic.Op.subRow Mist.kit (Real.log q18) (Real.log q17)
     have q159 := Tropic.Lin.radd _ _ _ _ q157 _ _ q139 _ _ q62 q158
     have q160 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q156 _ q159) _ (Tropic.Lin.rzPlus _ _ _ q64 _ q60)
     have q161 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q151 _ q149) _ q160
     have q162 := Tropic.Lin.ofZero _ _ true q30 _ (Tropic.Lin.rzPlus _ _ _ q148 _ q161)
     have q163 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 4))) (Tropic.Lin.ofGood _ _ _ q30 _ _ _ q50 q70) 4
     have q164 := Tropic.spot_intro Mist.kit q40 7 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q31) (Real.log q32)) (Real.log q33)) 77 rfl rfl
     have q174 := fun (q170 : Tropic.Good Mist.kit true true q17) => have q171 := (Tropic.Step.prod_sign _ _ q18 q19 rfl _ true q28 (Mist.Rule.bridge_nn q18 q17 true q113 q170) :); have q172 := (Mist.Rule.bridge_nn r q13 true q68
       (Mist.Rule.bridge_nn q13 q19 true q21 q171) :); (Mist.Rule.bridge_pn r q10 false q12 (@And.left _ _ (@Model.rho_basic _ w P)) q172 :)
     have q175 := Mist.Rule.bridge_lr q17 q34 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q17 q34) (@And.right _ _ (@delta_compare E w _))) q174
     have q176 := Tropic.Lin.ofGood _ _ true q30 true _ _ q137 q175
     have q177 := Tropic.spot_intro Mist.kit q40 11 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q31) (Real.log q3)) (Real.log q34)) 77 rfl rfl
     have q182 := Tropic.Lin.ofGood _ _ true q30 true _ _ (@Tropic.spot_intro _ q40 15 _ 77 rfl rfl) (Mist.Rule.bridge_lr q15 q31 false q78 q77)
     have q183 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 15))) q182 2
     have q185 := Tropic.spot_intro Mist.kit q40 33 (Real.log q10) 77 rfl rfl
     have q186 := Tropic.Op.subRow Mist.kit (Real.log r) (Real.log q10)
     have q187 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q40 32 q38 77 rfl rfl) _ _ q185 _ _ q42 q186
     have q188 := Tropic.Lin.rzPlus _ _ _ q47 _ (Tropic.Lin.rzNeg _ _ _ q187)
     have q189 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q40 34 _ 77 rfl rfl) _ _ q185 _ _ (Tropic.spot_intro Mist.kit q40 19 q36 77 rfl rfl) (Tropic.Op.subRow Mist.kit q36 (Real.log q10))
     have q190 := Tropic.Lin.rzPlus _ _ _ q189 _ (Tropic.Lin.rzNeg _ _ _ q150)
     have q191 := Tropic.Lin.ofZero _ _ true q38 _ (Tropic.Lin.rzPlus _ _ _ q188 _ q190)
     have q192 := Tropic.Lin.ofGood _ _ true q38 true _ _ (@Tropic.spot_intro _ q40 30 _ 77 rfl rfl) (Mist.Rule.bridge_lr r q13 false q68 q67)
     have q193 := Tropic.Lin.plus _ _ _ _ _ q191 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 30))) q192
     have q194 := Tropic.spot_intro Mist.kit q40 34 (Tropic.Op.sub Mist.kit q36 (Real.log q10)) 77 rfl rfl
     have q196 := Mist.Rule.bridge_l q35 q13 false (Tropic.Op.maxY Mist.kit q10 q13) q98
     have q197 := Tropic.Lin.ofGood _ _ true q38 false _ _ (@Tropic.spot_intro _ q40 17 _ 77 rfl rfl) q196
     have q204 := fun (q184 : Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q35 q10)) => have q195 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q36 (Real.log q10)) true (Mist.Rule.bridge_eq _ _ q184) :);
       have q198 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 34))) (Tropic.Lin.ofGood _ _ _ q38 _ _ _ q194 q195) (Tropic.Pack.spot (Nat.pow 77 17)) q197 :); have q202 := (fun
       (q199 : Tropic.Good Mist.kit true true q10) => have q200 := (Mist.Rule.bridge_nn q35 q10 true (Tropic.Step.of_zero _ _ true q184) q199 :); (Mist.Rule.bridge_np q35 q13 false (Tropic.Op.maxY Mist.kit q10 q13) q98 q200 :) :);
       (Tropic.Lin.finish Mist.kit q40 true q38 true (Tropic.Pack.spot (Nat.pow 77 32)) (Tropic.spot_intro Mist.kit q40 32 q38 77 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 30)) (Tropic.Pack.spot (Nat.pow 77 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 31)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 77 32)) (Tropic.Pack.spot (Nat.pow 77 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 31)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 34)) (Tropic.Pack.spot
          (Nat.pow 77 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 19)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 17)) (Tropic.Pack.spot (Nat.pow 77 18))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 77 19))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 30)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 34))) (Tropic.Pack.spot (Nat.pow 77 17))))
          (Tropic.Lin.plus _ _ _ _ _ q193 _ q198) 0 (@Tropic.checked _ q40 _ 77 rfl rfl) (Mist.Rule.bridge_s r q10 false q12 q202) :)
     have q205 := Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q10 q13 q204)
     have q206 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q36 (Real.log q13)) true q205
     have q207 := Tropic.Lin.ofGood _ _ _ q30 _ _ _ (@Tropic.spot_intro _ q40 17 _ 77 rfl rfl) q206
     have q210 := fun (q208 : Tropic.Good Mist.kit false false q35) => Mist.Rule.bridge_np q35 q13 false (Tropic.Op.maxY Mist.kit q10 q13) q98 (Tropic.Step.of_zero _ _ true q208)
     have q211 := Tropic.Step.prod_nz Mist.kit q15 q35 q37 (@Eq.refl ℝ q37) q87 q210
     have q212 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q15) q36) (Real.log q37)) false (Mist.Rule.log_mul _ _ _ rfl q211)
     have q213 := Tropic.Lin.ofGood _ _ _ q30 _ _ _ (@Tropic.spot_intro _ q40 21 _ 77 rfl rfl) q212
     have q214 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 17))) q207 (Tropic.Pack.spot (Nat.pow 77 21)) q213
     have q222 := Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q16 q17 q112)
     have q223 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q18) (Real.log q17)) true q222
     have q225 := Tropic.Lin.ofGood _ _ _ q30 _ _ _ (@Tropic.spot_intro _ q40 27 _ 77 rfl rfl) q94
     have q226 := Tropic.Lin.ofGood _ _ true q30 true _ _ q57 (Mist.Rule.bridge_lr q13 q19 false q21 q98)
     have q227 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 77 27)) q225 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 29))) q226
     have q249 := fun (q1 : ¬q2 ≤ q3) => have q7 := (fun (q4 : ¬Tropic.Good Mist.kit true false q5) => have q6 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q5) (Tropic.Op.leSub Mist.kit q2 q3) (Tropic.Step.sign_cover _ _ q4) :);
       (q1 q6 :) :); have q167 := (Mist.Rule.bridge_np q2 q3 false (Classical.byContradiction q7) q119 :); have q168 := (Mist.Rule.bridge_lr q2 q33 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q33) (@And.left _ _
       (@delta_compare E w _))) q167 :); have q169 := (Tropic.Lin.ofGood _ _ true q30 true _ _ q142 q168 :); have q219 := (fun (q215 : Tropic.Good Mist.kit true true q32) =>
       have q216 := (Tropic.Step.prod_sign _ _ _ q33 rfl _ _ q114 q215 :); have q217 := (Mist.Rule.bridge_nn q2 q33 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q33) (@And.left _ _ (@delta_compare E w _))) q216 :);
       (Mist.Rule.bridge_np q2 q3 false (Classical.byContradiction q7) q119 q217 :) :); have q220 := (Mist.Rule.bridge_lr q32 q37 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q32 q37) (@And.left _ _ (@Model.rho_sub_rules _ w P Q))) q219 :);
       have q221 := (Tropic.Lin.ofGood _ _ true q30 true _ _ q153 q220 :); have q224 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 23))) q221 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 24)))
       (Tropic.Lin.ofGood _ _ _ q30 _ _ _ q157 q223) :); have q228 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q183 _ q214) _ (Tropic.Lin.plus _ _ _ _ _ q224 _ q227) :); have q231 := (fun
       (q229 : Tropic.Good Mist.kit true true q5) => q1 (@Iff.mpr _ _ (Tropic.Op.leSub Mist.kit q2 q3) q229) :); have q242 := (fun (q126 : ¬Tropic.Good Mist.kit false false q33) => have q165 := (Tropic.Step.of_zero Mist.kit
       (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q31) (Real.log q32)) (Real.log q33)) false (Mist.Rule.log_mul _ _ _ rfl q126) :); have q166 := (Tropic.Lin.plus _ _ _ _ _ q163 (Tropic.Pack.spot (Nat.pow 77 7))
       (Tropic.Lin.ofGood _ _ _ q30 _ _ _ q164 q165) :); have q233 := (fun (q128 : ¬Tropic.Good Mist.kit false false q34) => have q178 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q31)
       (Real.log q3)) (Real.log q34)) false (Mist.Rule.log_mul _ _ _ rfl q128) :); have q179 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 77 11)) (Tropic.Lin.ofGood _ _ _ q30 _ _ _ q177 q178) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 77 13))) q176 :); have q180 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 9))) q169 _ q179 :); have q181 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q162 _ q166) _ q180 :);
       (Tropic.Lin.finish Mist.kit q40 true q30 true (Tropic.Pack.spot (Nat.pow 77 0)) (Tropic.spot_intro Mist.kit q40 0 q30 77 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 0)) (Tropic.Pack.spot (Nat.pow 77 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 2))))) (Tropic.Pack.times
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 4))))) 4)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 3))
       (Tropic.Pack.spot (Nat.pow 77 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 7)) (Tropic.Pack.spot (Nat.pow 77 8))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 77 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 9)) (Tropic.Pack.spot (Nat.pow 77 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 2))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 3)) (Tropic.Pack.spot (Nat.pow 77 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 77 11)) (Tropic.Pack.spot (Nat.pow 77 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 13)) (Tropic.Pack.spot (Nat.pow 77 12)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 14))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 15)) (Tropic.Pack.spot
       (Nat.pow 77 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 16)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 17)) (Tropic.Pack.spot (Nat.pow 77 18))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 77 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 16)) (Tropic.Pack.spot (Nat.pow 77 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 20)))) (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 21)) (Tropic.Pack.spot (Nat.pow 77 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 20))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 23)) (Tropic.Pack.spot (Nat.pow 77 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 24)) (Tropic.Pack.spot
       (Nat.pow 77 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 25))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 16)) (Tropic.Pack.spot (Nat.pow 77 25))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 77 26)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 27)) (Tropic.Pack.spot (Nat.pow 77 28))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 77 26))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 29)) (Tropic.Pack.spot (Nat.pow 77 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 18))))))))) (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 4))) 4) (Tropic.Pack.spot (Nat.pow 77 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 11)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 77 13)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 15))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 17)))
       (Tropic.Pack.spot (Nat.pow 77 21)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 24)))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 77 27)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 29))))))) (Tropic.Lin.plus _ _ _ _ _ q181 _ q228) 0 (@Tropic.checked _ q40 _ 77 rfl rfl) (Mist.Rule.bridge_s q2 q3 false q231 q119) :) :); have q235 := (fun
       (q127 : ¬Tropic.Good Mist.kit false false q3) => Tropic.Step.prod_nz Mist.kit q31 q3 q34 (@Eq.refl ℝ q34) q125 q127 (Classical.byContradiction q233) :); have q236 := (Tropic.Step.of_zero Mist.kit q3 true
       (Classical.byContradiction q235) :); have q237 := (Tropic.Step.prod_sign _ _ _ q34 rfl _ _ q114 q236 :); have q238 := (Mist.Rule.bridge_nn q17 q34 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q17 q34) (@And.right _ _
       (@delta_compare E w _))) q237 :); have q239 := (Tropic.Step.prod_sign _ _ q18 q19 rfl _ true q28 (Mist.Rule.bridge_nn q18 q17 true q113 q238) :); have q240 := (Mist.Rule.bridge_nn r q13 true q68
       (Mist.Rule.bridge_nn q13 q19 true q21 q239) :); (Mist.Rule.bridge_pn r q10 false q12 (@And.left _ _ (@Model.rho_basic _ w P)) q240 :) :); have q244 := (fun (q120 : ¬Tropic.Good Mist.kit false false q32) =>
       Tropic.Step.prod_nz Mist.kit q31 q32 q33 (@Eq.refl ℝ q33) q125 q120 (Classical.byContradiction q242) :); have q245 := (Tropic.Step.of_zero Mist.kit q32 true (Classical.byContradiction q244) :);
       have q246 := (Tropic.Step.prod_sign _ _ _ q33 rfl _ _ q114 q245 :); have q247 := (Mist.Rule.bridge_nn q2 q33 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q33) (@And.left _ _ (@delta_compare E w _))) q246 :);
       (Mist.Rule.bridge_np q2 q3 false (Classical.byContradiction q7) q119 q247 :)
     exact Classical.byContradiction q249)

variable {d : ℤ} {z : Z} {f : Z → ℂ}

lemma rim_sec (good : E.slack w = 1) (hf : E.T.Sec d z f)
    {x} (hx : E.rho w (pr x) < r) :
    ∀ᶠ y in E.rim w r,
      w.v (f x) / E.weight w d z x ≤ w.v (f y) / E.weight w d z y := by
  obtain ⟨P,c,hc,e⟩ := E.cost_bound_factor w hf
  filter_upwards [eventually_all.mpr (fun i ↦ E.rim_delta w good hx (P i))] with y h
  rw [e,e]
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod (fun _ _ ↦ E.delta_nonneg ..) (fun i _ ↦ h i)) hc

lemma cost_constant (good : E.slack w = 1) (hf : E.T.Sec d z f)
    (hn : ∀ x, E.rho w (pr x) < r → f x ≠ 0)
    {x y} (hx : E.rho w (pr x) < r) (hy : E.rho w (pr y) < r) :
    w.v (f x) / E.weight w d z x = w.v (f y) / E.weight w d z y := by
  obtain ⟨P,c,_,e⟩ := E.cost_bound_factor w hf
  rw [e,e]
  refine congrArg (c * ·) (Finset.prod_congr rfl (fun i hi ↦ ?_))
  have far : r ≤ E.rho w (P i) := by
    by_contra! lt
    obtain ⟨u,hu⟩ := pr_surjective (P i)
    apply hn u (by rwa [hu])
    rw [←E.cost_zero w d z u,e,Finset.prod_eq_zero hi (by simp [hu]),mul_zero]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _
   let q2 := E.delta w (DFunLike.coe pr x - P i)
   let q3 := E.delta w (DFunLike.coe pr y - P i)
   let q4 := Model.rho E.toModel w (DFunLike.coe pr x)
   let q5 := Tropic.Op.sub Mist.kit (Real.log r) (Real.log q4)
   let q6 := Model.rho E.toModel w (P i)
   let q7 := slack E w
   let q8 := Real.log q7
   let q9 := Tropic.Step.one Mist.kit
   have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q11 := World.loss w 2
   let q12 := Real.log q11
   let q13 := Model.rho E.toModel w (DFunLike.coe pr x - P i)
   let q14 := Tropic.Op.sup Mist.kit q4 q13
   let q15 := Real.log q14
   let q16 := Tropic.Op.mul Mist.kit q11 q14
   let q17 := Real.log q2
   let q18 := Real.log q3
   let q19 := Tropic.Op.sub Mist.kit q17 q18
   let q20 := Tropic.Op.mul Mist.kit q7 q13
   let q21 := Tropic.Op.mul Mist.kit q7 q3
   let q22 := Model.rho E.toModel w (DFunLike.coe pr y - P i)
   let q23 := Tropic.Op.sup Mist.kit q4 q6
   let q24 := Real.log q23
   let q25 := Tropic.Op.mul Mist.kit q11 q23
   let q26 := Model.rho E.toModel w (DFunLike.coe pr y)
   let q27 := Tropic.Op.sup Mist.kit q26 q22
   let q28 := Tropic.Op.mul Mist.kit q11 q27
   let q29 := Tropic.Op.sub Mist.kit (Real.log r) (Real.log q26)
   let q30 := Tropic.Op.mul Mist.kit q7 q2
   let q31 := Tropic.Op.mul Mist.kit q7 q22
   let q32 := Tropic.Op.sup Mist.kit q26 q6
   let q33 := Tropic.Op.mul Mist.kit q11 q32
   let q34 : (Tropic.Basis Mist.kit) := { base := 85, env := Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q5) (Tropic.fork Mist.kit 1 (fun h =>
                                            Real.log q4) fun h => Real.log r)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log r) (Real.log q6)) fun h => Real.log q6) (Tropic.fork Mist.kit 5
                                            (fun h => q8) fun h => Real.log q9))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit q12 q8) fun h => q12) (Tropic.fork Mist.kit 9
                                            (fun h => Tropic.Op.sub Mist.kit q15 (Real.log q4)) fun h => q15)) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.add Mist.kit q12 q15) fun h => Tropic.Op.sub Mist.kit
                                            (Tropic.Op.add Mist.kit q12 q15) (Real.log q16)) (Tropic.fork Mist.kit 13 (fun h => Real.log q16) fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q16))))) (Tropic.fork Mist.kit 21
                                            (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 15 (fun h => q19) (Tropic.fork Mist.kit 16 (fun h => q18) fun h => q17)) (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 18 (fun h => Real.log q13)
                                            fun h => Tropic.Op.add Mist.kit q8 (Real.log q13)) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q8 (Real.log q13)) (Real.log q20)) fun h => Real.log q20)))
                                            (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.sub Mist.kit q17 (Real.log q20)) fun h => Tropic.Op.add Mist.kit q8 q18) (Tropic.fork Mist.kit 24
                                            (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q8 q18) (Real.log q21)) fun h => Real.log q21)) (Tropic.fork Mist.kit 27 (Tropic.fork Mist.kit 26 (fun h => Tropic.Op.sub Mist.kit
                                            (Real.log q22) (Real.log q21)) fun h => Real.log q22) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit q24 (Real.log q6)) fun h => q24))))) (Tropic.fork Mist.kit 44
     (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 30 (fun h => Tropic.Op.add Mist.kit q12 q24) (Tropic.fork Mist.kit 31 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q12 q24) (Real.log q25)) fun h =>
     Real.log q25)) (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 33 (fun h => Tropic.Op.sub Mist.kit (Real.log q13) (Real.log q25)) fun h => Tropic.Op.sub Mist.kit (Real.log q27) (Real.log q22)) (Tropic.fork Mist.kit 35 (fun h =>
     Real.log q27) fun h => Tropic.Op.add Mist.kit q12 (Real.log q27)))) (Tropic.fork Mist.kit 40 (Tropic.fork Mist.kit 38 (Tropic.fork Mist.kit 37 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q12 (Real.log q27)) (Real.log q28))
     fun h => Real.log q28) (Tropic.fork Mist.kit 39 (fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q28)) fun h => q29)) (Tropic.fork Mist.kit 42 (Tropic.fork Mist.kit 41 (fun h => Real.log q26) fun h => Tropic.Op.sub Mist.kit
     (Real.log q27) (Real.log q26)) (Tropic.fork Mist.kit 43 (fun h => Tropic.Op.sub Mist.kit q24 (Real.log q4)) fun h => Tropic.Op.add Mist.kit q8 q17)))) (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 47 (Tropic.fork Mist.kit 45 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q8 q17) (Real.log q30)) (Tropic.fork Mist.kit 46 (fun h => Real.log q30) fun h => Tropic.Op.sub Mist.kit (Real.log q13) (Real.log q30))) (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48
     (fun h => Tropic.Op.add Mist.kit q8 (Real.log q22)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q8 (Real.log q22)) (Real.log q31)) (Tropic.fork Mist.kit 50 (fun h => Real.log q31) fun h => Tropic.Op.sub Mist.kit q18
     (Real.log q31)))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => Tropic.Op.sub Mist.kit q15 (Real.log q13)) fun h => Tropic.Op.sub Mist.kit (Real.log q32) (Real.log q6)) (Tropic.fork Mist.kit 54
     (fun h => Real.log q32) fun h => Tropic.Op.add Mist.kit q12 (Real.log q32))) (Tropic.fork Mist.kit 57 (Tropic.fork Mist.kit 56 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q12 (Real.log q32)) (Real.log q33)) fun h =>
     Real.log q33) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit (Real.log q22) (Real.log q33)) fun h => Tropic.Op.sub Mist.kit (Real.log q32) (Real.log q26)))))) }
   have q35 := Tropic.spot_intro Mist.kit q34 1 (Real.log q4) 85 rfl rfl
   have q36 := Tropic.spot_intro Mist.kit q34 2 (Real.log r) 85 rfl rfl
   have q37 := Tropic.Op.subRow Mist.kit (Real.log r) (Real.log q4)
   have q38 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q34 0 q5 85 rfl rfl) _ _ q35 _ _ q36 q37
   have q39 := Tropic.spot_intro Mist.kit q34 4 (Real.log q6) 85 rfl rfl
   have q40 := Tropic.Op.subRow Mist.kit (Real.log r) (Real.log q6)
   have q41 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q34 3 _ 85 rfl rfl) _ _ q39 _ _ q36 q40
   have q42 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q38) _ q41
   have q43 := Tropic.spot_intro Mist.kit q34 6 (Real.log q9) 85 rfl rfl
   have q44 := Tropic.Lin.req _ _ _ _ (Tropic.spot_intro Mist.kit q34 5 q8 85 rfl rfl) _ _ q43 (Mist.Rule.eq_log _ q9 good)
   have q45 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q34 7 _ 85 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q34 5 q8 85 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q34 8 q12 85 rfl rfl) (Tropic.Op.subRow Mist.kit q12 q8)
   have q46 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q44) _ q45
   have q47 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q34 _ _ (@Tropic.spot_intro _ q34 12 _ 85 rfl rfl) _ _ (@Tropic.spot_intro _ q34 13 _ 85 rfl rfl) _ _ (@Tropic.spot_intro _ q34 11 _ 85 rfl rfl) (@Tropic.Op.subRow _ _ _))
   have q48 := Tropic.spot_intro Mist.kit q34 14 (Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q16)) 85 rfl rfl
   have q49 := Tropic.spot_intro Mist.kit q34 13 (Real.log q16) 85 rfl rfl
   have q50 := Tropic.Op.subRow Mist.kit (Real.log q6) (Real.log q16)
   have q51 := Tropic.Lin.rzPlus _ _ _ q47 _ (Tropic.Lin.radd _ _ _ _ q48 _ _ q49 _ _ q39 q50)
   have q52 := Tropic.spot_intro Mist.kit q34 9 (Tropic.Op.sub Mist.kit q15 (Real.log q4)) 85 rfl rfl
   have q53 := Tropic.Lin.radd _ _ _ _ q52 _ _ q35 _ _ (Tropic.spot_intro Mist.kit q34 10 q15 85 rfl rfl) (Tropic.Op.subRow Mist.kit q15 (Real.log q4))
   have q54 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q34 8 q12 85 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q34 10 q15 85 rfl rfl) _ _ (@Tropic.spot_intro _ q34 11 _ 85 rfl rfl) rfl
   have q55 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q53 _ q54) _ q51
   have q56 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q42 _ q46) _ q55
   let q58 := Tropic.Op.sub Mist.kit r q26
   have q60 := fun (q57 : Tropic.Good Mist.kit true true q58) => have q59 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q58) (Tropic.Op.leSub Mist.kit r q26) q57 :); (Iff.mp (Tropic.Op.ltNot Mist.kit q26 r) hy q59 :)
   have q61 := Mist.Rule.bridge_pn r q26 false q60 (@And.left _ _ (@Model.rho_basic _ w _))
   have q62 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit r q6)) (Tropic.Op.leSub Mist.kit r q6) far
   have q63 := Tropic.Lin.ofGood _ _ true q5 true _ _ (@Tropic.spot_intro _ q34 3 _ 85 rfl rfl) (Mist.Rule.bridge_lr r q6 false q62 q61)
   have q64 := Tropic.Step.of_zero Mist.kit (Real.log q9) true Real.log_one
   have q65 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 3))) q63 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 6))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q43 q64)
   have q66 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q56) _ q65
   have q68 := @Iff.mp (q6 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q9)) (Tropic.Op.leSub Mist.kit q6 q9) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w _)))
   have q71 := fun (q67 : Tropic.Good Mist.kit true true q11) => have q69 := (Mist.Rule.bridge_nn q6 q9 true q68 (@Iff.mp _ _ (@Mist.Rule.eq_sign q11 q9 _ (@World.loss_ultra w qi1 _)) q67) :);
     (Mist.Rule.bridge_pn r q26 false q60 (@And.left _ _ (@Model.rho_basic _ w _)) (Mist.Rule.bridge_nn r q6 true q62 q69) :)
   have q72 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q11 q7)) (Tropic.Op.leSub Mist.kit q11 q7) (And.right (slack_basic E w))
   have q73 := Tropic.Lin.ofGood _ _ true q5 true _ _ (@Tropic.spot_intro _ q34 7 _ 85 rfl rfl) (Mist.Rule.bridge_lr q11 q7 false q72 q71)
   have q75 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q34 15 q19 85 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q34 16 q18 85 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q34 17 q17 85 rfl rfl) (Tropic.Op.subRow Mist.kit q17 q18)
   have q76 := Tropic.spot_intro Mist.kit q34 41 (Real.log q26) 85 rfl rfl
   have q77 := Tropic.Op.subRow Mist.kit (Real.log r) (Real.log q26)
   have q78 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q34 40 q29 85 rfl rfl) _ _ q76 _ _ q36 q77
   have q79 := Tropic.Lin.rzPlus _ _ _ q75 _ (Tropic.Lin.rzNeg _ _ _ q78)
   have q80 := Tropic.Lin.rzPlus _ _ _ q79 _ (@Tropic.Lin.rzPlus _ q34 _ q41 _ (@Tropic.Lin.rzTimes _ q34 _ (Tropic.Lin.rzNeg _ _ _ q44) 4))
   have q81 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q34 q8 _ (Tropic.spot_intro Mist.kit q34 5 q8 85 rfl rfl) q17 _ (Tropic.spot_intro Mist.kit q34 17 q17 85 rfl rfl) _ _ (@Tropic.spot_intro _ q34 44 _ 85 rfl rfl) rfl) _
     (@Tropic.Lin.rzNeg _ q34 _ (@Tropic.Lin.radd _ q34 _ _ (@Tropic.spot_intro _ q34 45 _ 85 rfl rfl) _ _ (@Tropic.spot_intro _ q34 46 _ 85 rfl rfl) _ _ (@Tropic.spot_intro _ q34 44 _ 85 rfl rfl) (@Tropic.Op.subRow _ _ _)))
   have q82 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q34 q8 _ (Tropic.spot_intro Mist.kit q34 5 q8 85 rfl rfl) _ _ (@Tropic.spot_intro _ q34 27 _ 85 rfl rfl) _ _ (@Tropic.spot_intro _ q34 48 _ 85 rfl rfl) rfl) _
     (@Tropic.Lin.rzNeg _ q34 _ (@Tropic.Lin.radd _ q34 _ _ (@Tropic.spot_intro _ q34 49 _ 85 rfl rfl) _ _ (@Tropic.spot_intro _ q34 50 _ 85 rfl rfl) _ _ (@Tropic.spot_intro _ q34 48 _ 85 rfl rfl) (@Tropic.Op.subRow _ _ _)))
   have q83 := Tropic.spot_intro Mist.kit q34 47 (Tropic.Op.sub Mist.kit (Real.log q13) (Real.log q30)) 85 rfl rfl
   have q84 := Tropic.spot_intro Mist.kit q34 46 (Real.log q30) 85 rfl rfl
   have q85 := Tropic.spot_intro Mist.kit q34 18 (Real.log q13) 85 rfl rfl
   have q86 := Tropic.Op.subRow Mist.kit (Real.log q13) (Real.log q30)
   have q87 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q83 _ _ q84 _ _ q85 q86) _ q82
   have q88 := Tropic.Lin.rzPlus _ _ _ q80 _ (Tropic.Lin.rzPlus _ _ _ q81 _ q87)
   have q89 := Tropic.spot_intro Mist.kit q34 51 (Tropic.Op.sub Mist.kit q18 (Real.log q31)) 85 rfl rfl
   have q90 := Tropic.spot_intro Mist.kit q34 50 (Real.log q31) 85 rfl rfl
   have q91 := Tropic.Lin.radd _ _ _ _ q89 _ _ q90 _ _ (Tropic.spot_intro Mist.kit q34 16 q18 85 rfl rfl) (Tropic.Op.subRow Mist.kit q18 (Real.log q31))
   have q92 := Tropic.Lin.rzPlus _ _ _ q91 _ (Tropic.Lin.rzTimes _ _ _ q45 2)
   have q93 := Tropic.spot_intro Mist.kit q34 52 (Tropic.Op.sub Mist.kit q15 (Real.log q13)) 85 rfl rfl
   have q94 := Tropic.Lin.radd _ _ _ _ q93 _ _ q85 _ _ (Tropic.spot_intro Mist.kit q34 10 q15 85 rfl rfl) (Tropic.Op.subRow Mist.kit q15 (Real.log q13))
   have q95 := Tropic.Lin.rzPlus _ _ _ q94 _ (Tropic.Lin.rzPlus _ _ _ q54 _ q47)
   have q96 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q34 _ _ (@Tropic.spot_intro _ q34 56 _ 85 rfl rfl) _ _ (@Tropic.spot_intro _ q34 57 _ 85 rfl rfl) _ _ (@Tropic.spot_intro _ q34 55 _ 85 rfl rfl) (@Tropic.Op.subRow _ _ _))
   have q97 := Tropic.spot_intro Mist.kit q34 58 (Tropic.Op.sub Mist.kit (Real.log q22) (Real.log q33)) 85 rfl rfl
   have q98 := Tropic.spot_intro Mist.kit q34 57 (Real.log q33) 85 rfl rfl
   have q99 := Tropic.spot_intro Mist.kit q34 27 (Real.log q22) 85 rfl rfl
   have q100 := Tropic.Op.subRow Mist.kit (Real.log q22) (Real.log q33)
   have q101 := Tropic.Lin.rzPlus _ _ _ q96 _ (Tropic.Lin.radd _ _ _ _ q97 _ _ q98 _ _ q99 q100)
   have q102 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q34 q12 _ (Tropic.spot_intro Mist.kit q34 8 q12 85 rfl rfl) _ _ (@Tropic.spot_intro _ q34 54 _ 85 rfl rfl) _ _ (@Tropic.spot_intro _ q34 55 _ 85 rfl rfl) rfl) _ q101
   have q103 := Tropic.spot_intro Mist.kit q34 59 (Tropic.Op.sub Mist.kit (Real.log q32) (Real.log q26)) 85 rfl rfl
   have q104 := Tropic.spot_intro Mist.kit q34 54 (Real.log q32) 85 rfl rfl
   have q105 := Tropic.Op.subRow Mist.kit (Real.log q32) (Real.log q26)
   have q106 := Tropic.Lin.radd _ _ _ _ q103 _ _ q76 _ _ q104 q105
   have q107 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q48 _ _ q49 _ _ q39 q50) _ q106
   have q108 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q92 _ q95) _ (Tropic.Lin.rzPlus _ _ _ q107 _ q102)
   have q109 := Tropic.Lin.ofZero _ _ true q19 _ (Tropic.Lin.rzPlus _ _ _ q88 _ q108)
   have q112 := fun (q110 : ¬Tropic.Good Mist.kit true false q58) => Iff.mp (Tropic.Op.ltNot Mist.kit q26 r) hy (@Iff.mpr _ _ (Tropic.Op.leSub Mist.kit r q26) (@Tropic.Step.sign_cover _ q58 q110))
   have q116 := fun (q114 : Tropic.Good Mist.kit true true q6) => Mist.Rule.bridge_pn r q26 false q60 (@And.left _ _ (@Model.rho_basic _ w _)) (Mist.Rule.bridge_nn r q6 true q62 q114)
   have q118 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q34 _ (@Tropic.Lin.radd _ q34 _ _ (@Tropic.spot_intro _ q34 49 _ 85 rfl rfl) _ _ q90 _ _ (@Tropic.spot_intro _ q34 48 _ 85 rfl rfl) (@Tropic.Op.subRow _ _ _))) _ q91
   have q119 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q34 _ (Tropic.Lin.radd _ _ _ _ q83 _ _ q84 _ _ q85 q86) _ (@Tropic.Lin.radd _ q34 q8 _ (Tropic.spot_intro Mist.kit q34 5 q8 85 rfl rfl) _ _ q99 _ _
     (@Tropic.spot_intro _ q34 48 _ 85 rfl rfl) rfl)) _ q118
   have q120 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q34 _ (@Tropic.Lin.rzPlus _ q34 _ q75 _ (@Tropic.Lin.rzTimes _ q34 _ (Tropic.Lin.rzNeg _ _ _ q44) 4)) _ q81) _ q119
   have q121 := Tropic.spot_intro Mist.kit q34 53 (Tropic.Op.sub Mist.kit (Real.log q32) (Real.log q6)) 85 rfl rfl
   have q122 := Tropic.Op.subRow Mist.kit (Real.log q32) (Real.log q6)
   have q123 := Tropic.Lin.radd _ _ _ _ q121 _ _ q39 _ _ q104 q122
   have q124 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q48 _ _ q49 _ _ q39 q50) _ q123
   have q125 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q34 _ (@Tropic.Lin.rzPlus _ q34 _ (Tropic.Lin.rzTimes _ _ _ q45 2) _ q94) _ (Tropic.Lin.rzPlus _ _ _ q54 _ q47)) _ (Tropic.Lin.rzPlus _ _ _ q124 _ q102)
   have q126 := Tropic.Lin.ofZero _ _ true q19 _ (Tropic.Lin.rzPlus _ _ _ q120 _ q125)
   have q127 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 6))) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q43 q64) 4
   have q132 := fun (q128 : Tropic.Good Mist.kit false false q7) => have q129 := (@Iff.mp (Tropic.Good Mist.kit true true q7) (Tropic.Good Mist.kit true true q9) (Mist.Rule.eq_sign _ q9 true good)
     (Tropic.Step.of_zero Mist.kit q7 true q128) :); have q130 := (Mist.Rule.bridge_nn r q6 true q62 (Mist.Rule.bridge_nn q6 q9 true q68 q129) :); (Mist.Rule.bridge_pn r q26 false q60 (@And.left _ _ (@Model.rho_basic _ w _)) q130 :)
   have q134 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q16)) (Tropic.Op.leSub Mist.kit q6 q16) (@And.right _ _ (@And.right _ _ (@Model.rho_sub_rules _ w _ _)))
   have q135 := Mist.Rule.eq_sign _ q9 false (@World.loss_ultra _ qi1 2)
   have q137 := @Iff.mp (q22 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q22 q9)) (Tropic.Op.leSub Mist.kit q22 q9) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w _)))
   have q139 := fun (q136 : ¬Tropic.Good Mist.kit true false q9) => Mist.Rule.bridge_np q22 q9 true q137 q136 (@And.left _ _ (@Model.rho_basic _ w _))
   have q140 := @Iff.mpr (Tropic.Good Mist.kit true false q11) (Tropic.Good Mist.kit true false q9) q135 (Classical.byContradiction q139)
   have q141 := @Iff.mpr (Tropic.Good Mist.kit true false q7) (Tropic.Good Mist.kit true false q9) (Mist.Rule.eq_sign _ q9 false good) (Classical.byContradiction q139)
   have q160 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q28)) (Tropic.Op.leSub Mist.kit q6 q28) (@And.right _ _ (@And.right _ _ (@Model.rho_sub_rules _ w _ _)))
   have q162 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q34 _ _ (@Tropic.spot_intro _ q34 37 _ 85 rfl rfl) _ _ (@Tropic.spot_intro _ q34 38 _ 85 rfl rfl) _ _ (@Tropic.spot_intro _ q34 36 _ 85 rfl rfl) (@Tropic.Op.subRow _ _ _))
   have q163 := Tropic.spot_intro Mist.kit q34 39 (Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q28)) 85 rfl rfl
   have q164 := Tropic.spot_intro Mist.kit q34 38 (Real.log q28) 85 rfl rfl
   have q165 := Tropic.Op.subRow Mist.kit (Real.log q6) (Real.log q28)
   have q166 := Tropic.Lin.radd _ _ _ _ q163 _ _ q164 _ _ q39 q165
   have q167 := Tropic.spot_intro Mist.kit q34 42 (Tropic.Op.sub Mist.kit (Real.log q27) (Real.log q26)) 85 rfl rfl
   have q168 := Tropic.spot_intro Mist.kit q34 35 (Real.log q27) 85 rfl rfl
   have q169 := Tropic.Op.subRow Mist.kit (Real.log q27) (Real.log q26)
   have q170 := Tropic.Lin.radd _ _ _ _ q167 _ _ q76 _ _ q168 q169
   have q171 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q34 8 q12 85 rfl rfl) _ _ q168 _ _ (@Tropic.spot_intro _ q34 36 _ 85 rfl rfl) rfl
   have q172 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q170 _ q171) _ (Tropic.Lin.rzPlus _ _ _ q162 _ q166)
   have q173 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q34 _ (@Tropic.Lin.rzPlus _ q34 _ (Tropic.Lin.rzNeg _ _ _ q78) _ q41) _ q46) _ q172
   have q174 := Tropic.Lin.ofGood _ _ true q29 true _ _ (@Tropic.spot_intro _ q34 3 _ 85 rfl rfl) (Mist.Rule.bridge_lr r q6 false q62 q61)
   have q175 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 3))) q174 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 6))) (Tropic.Lin.ofGood _ _ _ q29 _ _ _ q43 q64)
   have q176 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q29 _ q173) _ q175
   have q177 := Tropic.Lin.ofGood _ _ true q29 true _ _ (@Tropic.spot_intro _ q34 7 _ 85 rfl rfl) (Mist.Rule.bridge_lr q11 q7 false q72 q71)
   have q181 := Mist.Rule.eq_sign _ q9 true (@World.loss_ultra _ qi1 2)
   have q185 := fun (q180 : Tropic.Good Mist.kit false false q11) => have q182 := (@Iff.mp (Tropic.Good Mist.kit true true q11) (Tropic.Good Mist.kit true true q9) q181 (Tropic.Step.of_zero Mist.kit q11 true q180) :);
     have q183 := (Mist.Rule.bridge_nn r q6 true q62 (Mist.Rule.bridge_nn q6 q9 true q68 q182) :); (Mist.Rule.bridge_pn r q26 false q60 (@And.left _ _ (@Model.rho_basic _ w _)) q183 :)
   have q190 := fun (q186 : Tropic.Good Mist.kit false false q27) => have q187 := (Tropic.Step.prod_sign _ _ _ q28 rfl _ _ q140 (Tropic.Step.of_zero _ _ true q186) :); have q188 := (Mist.Rule.bridge_nn r q6 true q62
     (Mist.Rule.bridge_nn q6 q28 true q160 q187) :); (Mist.Rule.bridge_pn r q26 false q60 (@And.left _ _ (@Model.rho_basic _ w _)) q188 :)
   have q191 := Tropic.Step.prod_nz Mist.kit q11 q27 q28 (@Eq.refl ℝ q28) q185 q190
   have q192 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q12 (Real.log q27)) (Real.log q28)) false (Mist.Rule.log_mul _ _ _ rfl q191)
   have q193 := Tropic.Lin.ofGood _ _ _ q29 _ _ _ (@Tropic.spot_intro _ q34 37 _ 85 rfl rfl) q192
   have q194 := Tropic.Lin.ofGood _ _ true q29 true _ _ q163 (Mist.Rule.bridge_lr q6 q28 false q160 q116)
   have q195 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 85 37)) q193 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 39))) q194
   have q204 := fun (q161 : Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q27 q26)) => have q178 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q27) (Real.log q26)) true (Mist.Rule.bridge_eq _ _ q161) :);
     have q179 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 7))) q177 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 42))) (Tropic.Lin.ofGood _ _ _ q29 _ _ _ q167 q178) :);
     have q196 := (Tropic.Lin.plus _ _ _ _ _ q176 _ (Tropic.Lin.plus _ _ _ _ _ q179 _ q195) :); have q202 := (fun (q197 : Tropic.Good Mist.kit true true q26) => have q198 := (Mist.Rule.bridge_nn q27 q26 true
     (Tropic.Step.of_zero _ _ true q161) q197 :); have q199 := (Tropic.Step.prod_sign _ _ q27 q28 rfl _ true q140 q198 :); have q200 := (Mist.Rule.bridge_nn r q6 true q62 (Mist.Rule.bridge_nn q6 q28 true q160 q199) :);
     (Mist.Rule.bridge_pn r q26 false q60 (@And.left _ _ (@Model.rho_basic _ w _)) q200 :) :);
     (Tropic.Lin.finish Mist.kit q34 true q29 true (Tropic.Pack.spot (Nat.pow 85 40)) (Tropic.spot_intro Mist.kit q34 40 q29 85 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 40)) (Tropic.Pack.spot (Nat.pow 85 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 85 3)) (Tropic.Pack.spot (Nat.pow 85 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 5)) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 85 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 7)) (Tropic.Pack.spot (Nat.pow 85 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 8)))))) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 42)) (Tropic.Pack.spot (Nat.pow 85 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 35)))) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 85 8)) (Tropic.Pack.spot (Nat.pow 85 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 36))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 37))
        (Tropic.Pack.spot (Nat.pow 85 38))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 36))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 39)) (Tropic.Pack.spot (Nat.pow 85 38))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 85 4))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 85 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 42)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 37)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 39)))))) q196 0
        (@Tropic.checked _ q34 _ 85 rfl rfl) (Mist.Rule.bridge_s r q26 false q60 q202) :)
   have q205 := Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q26 q22 q204)
   have q212 := fun (q159 : Tropic.Good Mist.kit false false q31) => have q206 := (Mist.Rule.bridge_nn q3 q31 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q3 q31) (@And.left _ _ (@delta_compare E w _))) (Tropic.Step.of_zero _ _ true q159) :);
     have q207 := (Tropic.Step.prod_sign Mist.kit q7 q3 q21 (@Eq.refl ℝ q21) false true q141 q206 :); have q208 := (Mist.Rule.bridge_nn q22 q21 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q22 q21) (@And.right _ _ (@delta_compare E w _))) q207 :);
     have q209 := (Tropic.Step.prod_sign _ _ q27 q28 rfl _ true q140 (Mist.Rule.bridge_nn q27 q22 true q205 q208) :); have q210 := (Mist.Rule.bridge_nn r q6 true q62 (Mist.Rule.bridge_nn q6 q28 true q160 q209) :);
     (Mist.Rule.bridge_pn r q26 false q60 (@And.left _ _ (@Model.rho_basic _ w _)) q210 :)
   have q213 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q8 (Real.log q22)) (Real.log q31)) false (Mist.Rule.log_mul _ _ _ rfl q212)
   have q214 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@Tropic.spot_intro _ q34 49 _ 85 rfl rfl) q213
   have q221 := fun (q215 : Tropic.Good Mist.kit true true q3) => have q216 := (Tropic.Step.prod_sign _ _ _ q21 rfl _ _ q141 q215 :); have q217 := (Mist.Rule.bridge_nn q22 q21 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q22 q21) (@And.right _ _
     (@delta_compare E w _))) q216 :); have q218 := (Tropic.Step.prod_sign _ _ q27 q28 rfl _ true q140 (Mist.Rule.bridge_nn q27 q22 true q205 q217) :); have q219 := (Mist.Rule.bridge_nn r q6 true q62
     (Mist.Rule.bridge_nn q6 q28 true q160 q218) :); (Mist.Rule.bridge_pn r q26 false q60 (@And.left _ _ (@Model.rho_basic _ w _)) q219 :)
   have q222 := Mist.Rule.bridge_lr q3 q31 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q3 q31) (@And.left _ _ (@delta_compare E w _))) q221
   have q223 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 85 49)) q214 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 51))) (Tropic.Lin.ofGood _ _ true q19 true _ _ q89 q222)
   have q226 := Tropic.Lin.ofGood _ _ true q19 true _ _ (@Tropic.spot_intro _ q34 7 _ 85 rfl rfl) (Mist.Rule.bridge_lr q11 q7 false q72 q71)
   have q227 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 7))) q226 2
   have q232 := fun (q228 : Tropic.Good Mist.kit false false q14) => have q229 := (Tropic.Step.prod_sign _ _ _ q16 rfl _ _ q140 (Tropic.Step.of_zero _ _ true q228) :); have q230 := (Mist.Rule.bridge_nn r q6 true q62
     (Mist.Rule.bridge_nn q6 q16 true q134 q229) :); (Mist.Rule.bridge_pn r q26 false q60 (@And.left _ _ (@Model.rho_basic _ w _)) q230 :)
   have q233 := Tropic.Step.prod_nz Mist.kit q11 q14 q16 (@Eq.refl ℝ q16) q185 q232
   have q234 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q12 q15) (Real.log q16)) false (Mist.Rule.log_mul _ _ _ rfl q233)
   have q235 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@Tropic.spot_intro _ q34 12 _ 85 rfl rfl) q234
   have q239 := Mist.Rule.bridge_np q32 q6 false (Tropic.Op.maxY Mist.kit q26 q6) q116
   have q242 := Tropic.Lin.ofGood _ _ true q19 true _ _ q48 (Mist.Rule.bridge_lr q6 q16 false q134 q116)
   have q246 := fun (q244 : Tropic.Good Mist.kit false false q32) => Mist.Rule.bridge_np q32 q6 false (Tropic.Op.maxY Mist.kit q26 q6) q116 (Tropic.Step.of_zero _ _ true q244)
   have q247 := Tropic.Step.prod_nz Mist.kit q11 q32 q33 (@Eq.refl ℝ q33) q185 q246
   have q248 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q12 (Real.log q32)) (Real.log q33)) false (Mist.Rule.log_mul _ _ _ rfl q247)
   have q249 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@Tropic.spot_intro _ q34 56 _ 85 rfl rfl) q248
   have q254 := fun (q250 : Tropic.Good Mist.kit true true q22) => have q251 := (Tropic.Step.prod_sign _ _ q27 q28 rfl _ true q140 (Mist.Rule.bridge_nn q27 q22 true q205 q250) :); have q252 := (Mist.Rule.bridge_nn r q6 true q62
     (Mist.Rule.bridge_nn q6 q28 true q160 q251) :); (Mist.Rule.bridge_pn r q26 false q60 (@And.left _ _ (@Model.rho_basic _ w _)) q252 :)
   have q255 := Mist.Rule.bridge_lr q22 q33 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q22 q33) (@And.left _ _ (@Model.rho_sub_rules _ w _ _))) q254
   have q256 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 85 56)) q249 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 58))) (Tropic.Lin.ofGood _ _ true q19 true _ _ q97 q255)
   let q259 := Tropic.Op.sub Mist.kit q2 q3
   have q262 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q34 q8 _ (Tropic.spot_intro Mist.kit q34 5 q8 85 rfl rfl) _ _ q85 _ _ (@Tropic.spot_intro _ q34 19 _ 85 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg _ q34 _ (@Tropic.Lin.radd _ q34 _ _
     (@Tropic.spot_intro _ q34 20 _ 85 rfl rfl) _ _ (@Tropic.spot_intro _ q34 21 _ 85 rfl rfl) _ _ (@Tropic.spot_intro _ q34 19 _ 85 rfl rfl) (@Tropic.Op.subRow _ _ _)))
   have q263 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q34 _ (@Tropic.Lin.rzNeg _ q34 _ q75) _ (@Tropic.Lin.rzTimes _ q34 _ (Tropic.Lin.rzNeg _ _ _ q44) 4)) _ q262
   have q264 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q34 _ _ (@Tropic.spot_intro _ q34 24 _ 85 rfl rfl) _ _ (@Tropic.spot_intro _ q34 25 _ 85 rfl rfl) _ _ (@Tropic.spot_intro _ q34 23 _ 85 rfl rfl) (@Tropic.Op.subRow _ _ _))
   have q265 := Tropic.spot_intro Mist.kit q34 26 (Tropic.Op.sub Mist.kit (Real.log q22) (Real.log q21)) 85 rfl rfl
   have q266 := Tropic.spot_intro Mist.kit q34 25 (Real.log q21) 85 rfl rfl
   have q267 := Tropic.Op.subRow Mist.kit (Real.log q22) (Real.log q21)
   have q268 := Tropic.Lin.radd _ _ _ _ q265 _ _ q266 _ _ q99 q267
   have q269 := Tropic.spot_intro Mist.kit q34 22 (Tropic.Op.sub Mist.kit q17 (Real.log q20)) 85 rfl rfl
   have q270 := Tropic.spot_intro Mist.kit q34 21 (Real.log q20) 85 rfl rfl
   have q271 := Tropic.Lin.radd _ _ _ _ q269 _ _ q270 _ _ (Tropic.spot_intro Mist.kit q34 17 q17 85 rfl rfl) (Tropic.Op.subRow Mist.kit q17 (Real.log q20))
   have q272 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q34 5 q8 85 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q34 16 q18 85 rfl rfl) _ _ (@Tropic.spot_intro _ q34 23 _ 85 rfl rfl) rfl
   have q273 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q271 _ q272) _ (Tropic.Lin.rzPlus _ _ _ q264 _ q268)
   have q274 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q34 q12 _ (Tropic.spot_intro Mist.kit q34 8 q12 85 rfl rfl) q24 _ (@Tropic.spot_intro _ q34 29 q24 85 rfl rfl) _ _ (@Tropic.spot_intro _ q34 30 _ 85 rfl rfl) rfl) _
     (@Tropic.Lin.rzNeg _ q34 _ (@Tropic.Lin.radd _ q34 _ _ (@Tropic.spot_intro _ q34 31 _ 85 rfl rfl) _ _ (@Tropic.spot_intro _ q34 32 _ 85 rfl rfl) _ _ (@Tropic.spot_intro _ q34 30 _ 85 rfl rfl) (@Tropic.Op.subRow _ _ _)))
   have q275 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q34 28 _ 85 rfl rfl) _ _ q39 _ _ (Tropic.spot_intro Mist.kit q34 29 q24 85 rfl rfl) (Tropic.Op.subRow Mist.kit q24 (Real.log q6))
   have q276 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q45 2) _ q275
   have q277 := Tropic.spot_intro Mist.kit q34 33 (Tropic.Op.sub Mist.kit (Real.log q13) (Real.log q25)) 85 rfl rfl
   have q278 := Tropic.spot_intro Mist.kit q34 32 (Real.log q25) 85 rfl rfl
   have q279 := Tropic.Op.subRow Mist.kit (Real.log q13) (Real.log q25)
   have q280 := Tropic.Lin.radd _ _ _ _ q277 _ _ q278 _ _ q85 q279
   have q281 := Tropic.spot_intro Mist.kit q34 34 (Tropic.Op.sub Mist.kit (Real.log q27) (Real.log q22)) 85 rfl rfl
   have q282 := Tropic.Op.subRow Mist.kit (Real.log q27) (Real.log q22)
   have q283 := Tropic.Lin.radd _ _ _ _ q281 _ _ q99 _ _ q168 q282
   have q284 := Tropic.Lin.rzPlus _ _ _ q171 _ (Tropic.Lin.rzPlus _ _ _ q162 _ q166)
   have q285 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q280 _ q283) _ q284
   have q286 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q276 _ q274) _ q285
   have q287 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q263 _ q273) _ q286
   have q315 := fun (q309 : Tropic.Good Mist.kit false false q3) => have q310 := (Tropic.Step.prod_sign _ _ _ q21 rfl _ _ q141 (Tropic.Step.of_zero Mist.kit q3 true q309) :); have q311 := (Mist.Rule.bridge_nn q22 q21 true (@Iff.mp _ _
     (@Tropic.Op.leSub _ q22 q21) (@And.right _ _ (@delta_compare E w _))) q310 :); have q312 := (Tropic.Step.prod_sign _ _ q27 q28 rfl _ true q140 (Mist.Rule.bridge_nn q27 q22 true q205 q311) :);
     have q313 := (Mist.Rule.bridge_nn r q6 true q62 (Mist.Rule.bridge_nn q6 q28 true q160 q312) :); (Mist.Rule.bridge_pn r q26 false q60 (@And.left _ _ (@Model.rho_basic _ w _)) q313 :)
   have q316 := Tropic.Step.prod_nz Mist.kit q7 q3 q21 rfl q132 q315
   have q317 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q8 q18) (Real.log q21)) false (Mist.Rule.log_mul _ _ _ rfl q316)
   have q318 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@Tropic.spot_intro _ q34 24 _ 85 rfl rfl) q317
   have q319 := Mist.Rule.bridge_lr q22 q21 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q22 q21) (@And.right _ _ (@delta_compare E w _))) q254
   have q320 := Tropic.Lin.ofGood _ _ true q19 true _ _ q265 q319
   have q321 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 85 24)) q318 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 26))) q320
   have q324 := Tropic.spot_intro Mist.kit q34 43 (Tropic.Op.sub Mist.kit q24 (Real.log q4)) 85 rfl rfl
   have q325 := Tropic.Lin.radd _ _ _ _ q324 _ _ q35 _ _ (Tropic.spot_intro Mist.kit q34 29 q24 85 rfl rfl) (Tropic.Op.subRow Mist.kit q24 (Real.log q4))
   have q326 := Tropic.Lin.rzPlus _ _ _ q325 _ (Tropic.Lin.rzNeg _ _ _ q275)
   have q327 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q42 _ q326)
   have q328 := Tropic.Lin.plus _ _ _ _ _ q327 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 3))) q63
   have q330 := Mist.Rule.bridge_l q23 q6 false (Tropic.Op.maxY Mist.kit q4 q6) q116
   have q331 := Tropic.Lin.ofGood _ _ true q5 false _ _ (@Tropic.spot_intro _ q34 28 _ 85 rfl rfl) q330
   have q335 := fun (q333 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit r q4)) => have q334 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit r q4)) (Tropic.Op.leSub Mist.kit r q4) q333 :);
     (Iff.mp (Tropic.Op.ltNot Mist.kit q4 r) hx q334 :)
   have q341 := fun (q323 : Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q23 q4)) => have q329 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q24 (Real.log q4)) true (Mist.Rule.bridge_eq _ _ q323) :);
     have q332 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 43))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q324 q329) (Tropic.Pack.spot (Nat.pow 85 28)) q331 :); have q339 := (fun
     (q336 : Tropic.Good Mist.kit true true q4) => have q337 := (Mist.Rule.bridge_nn q23 q4 true (Tropic.Step.of_zero _ _ true q323) q336 :); (Mist.Rule.bridge_np q23 q6 false (Tropic.Op.maxY Mist.kit q4 q6) q116 q337 :) :);
     (Tropic.Lin.finish Mist.kit q34 true q5 true (Tropic.Pack.spot (Nat.pow 85 0)) (Tropic.spot_intro Mist.kit q34 0 q5 85 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 0)) (Tropic.Pack.spot (Nat.pow 85 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 3)) (Tropic.Pack.spot
        (Nat.pow 85 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 43)) (Tropic.Pack.spot (Nat.pow 85 1))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 85 29)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 28)) (Tropic.Pack.spot (Nat.pow 85 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 29))))))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 85 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 43))) (Tropic.Pack.spot (Nat.pow 85 28)))) (Tropic.Lin.plus _ _ _ _ _ q328 _ q332) 0 (@Tropic.checked _ q34 _ 85 rfl rfl)
        (Mist.Rule.bridge_s r q4 false q335 q339) :)
   have q342 := Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q4 q6 q341)
   have q343 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q24 (Real.log q6)) true q342
   have q344 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@Tropic.spot_intro _ q34 28 _ 85 rfl rfl) q343
   have q347 := fun (q345 : Tropic.Good Mist.kit false false q23) => Mist.Rule.bridge_np q23 q6 false (Tropic.Op.maxY Mist.kit q4 q6) q116 (Tropic.Step.of_zero _ _ true q345)
   have q348 := Tropic.Step.prod_nz Mist.kit q11 q23 q25 (@Eq.refl ℝ q25) q185 q347
   have q349 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q12 q24) (Real.log q25)) false (Mist.Rule.log_mul _ _ _ rfl q348)
   have q350 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@Tropic.spot_intro _ q34 31 _ 85 rfl rfl) q349
   have q351 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 28))) q344 (Tropic.Pack.spot (Nat.pow 85 31)) q350
   have q354 := Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q26 q22 q204)
   have q355 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q27) (Real.log q22)) true q354
   have q357 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@Tropic.spot_intro _ q34 37 _ 85 rfl rfl) q192
   have q358 := Tropic.Lin.ofGood _ _ true q19 true _ _ q163 (Mist.Rule.bridge_lr q6 q28 false q160 q116)
   have q359 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 85 37)) q357 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 39))) q358
   have q376 := Tropic.Lin.ofGood _ _ true q19 true _ _ (@Tropic.spot_intro _ q34 3 _ 85 rfl rfl) (Mist.Rule.bridge_lr r q6 false q62 q61)
   have q383 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 51))) (Tropic.Lin.ofGood _ _ true q19 true _ _ q89 q222) _ q227
   have q390 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (@Tropic.spot_intro _ q34 12 _ 85 rfl rfl) q234
   have q391 := Tropic.Lin.ofGood _ _ true q5 true _ _ q48 (Mist.Rule.bridge_lr q6 q16 false q134 q116)
   have q392 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 85 12)) q390 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 14))) q391
   have q401 := fun (q1 : ¬q2 = q3) => have q386 := (fun (q74 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q14 q4)) => have q144 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q4 q13 q74) :); have q148 := (fun
     (q133 : Tropic.Good Mist.kit false false q2) => have q142 := (Tropic.Step.prod_sign _ _ _ q30 rfl _ _ q141 (Tropic.Step.of_zero Mist.kit q2 true q133) :); have q143 := (Mist.Rule.bridge_nn q13 q30 true (@Iff.mp _ _
     (@Tropic.Op.leSub _ q13 q30) (@And.right _ _ (@delta_compare E w _))) q142 :); have q145 := (Tropic.Step.prod_sign _ _ q14 q16 rfl _ true q140 (Mist.Rule.bridge_nn q14 q13 true q144 q143) :);
     have q146 := (Mist.Rule.bridge_nn r q6 true q62 (Mist.Rule.bridge_nn q6 q16 true q134 q145) :); (Mist.Rule.bridge_pn r q26 false q60 (@And.left _ _ (@Model.rho_basic _ w _)) q146 :) :);
     have q149 := (Tropic.Step.prod_nz Mist.kit q7 q2 q30 rfl q132 q148 :); have q150 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q8 q17) (Real.log q30)) false (Mist.Rule.log_mul _ _ _ rfl q149) :);
     have q151 := (Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@Tropic.spot_intro _ q34 45 _ 85 rfl rfl) q150 :); have q152 := (Tropic.Lin.plus _ _ _ _ _ q127 (Tropic.Pack.spot (Nat.pow 85 45)) q151 :); have q157 := (fun
     (q153 : Tropic.Good Mist.kit true true q13) => have q154 := (Tropic.Step.prod_sign _ _ q14 q16 rfl _ true q140 (Mist.Rule.bridge_nn q14 q13 true q144 q153) :); have q155 := (Mist.Rule.bridge_nn r q6 true q62
     (Mist.Rule.bridge_nn q6 q16 true q134 q154) :); (Mist.Rule.bridge_pn r q26 false q60 (@And.left _ _ (@Model.rho_basic _ w _)) q155 :) :); have q158 := (Mist.Rule.bridge_lr q13 q30 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q13 q30)
     (@And.right _ _ (@delta_compare E w _))) q157 :); have q224 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 47))) (Tropic.Lin.ofGood _ _ true q19 true _ _ q83 q158) _ q223 :);
     have q225 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q126 _ q152) _ q224 :); have q236 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q4 q13 q74) :); have q237 := (Tropic.Step.of_zero Mist.kit
     (Tropic.Op.sub Mist.kit q15 (Real.log q13)) true q236 :); have q238 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 52))) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q93 q237) (Tropic.Pack.spot
     (Nat.pow 85 12)) q235 :); have q295 := (fun (q288 : Tropic.Good Mist.kit false false q20) => have q289 := (Mist.Rule.bridge_nn q2 q20 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q20) (@And.left _ _ (@delta_compare E w _)))
     (Tropic.Step.of_zero _ _ true q288) :); have q290 := (Tropic.Step.prod_sign Mist.kit q7 q2 q30 (@Eq.refl ℝ q30) false true q141 q289 :); have q291 := (Mist.Rule.bridge_nn q13 q30 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q13 q30)
     (@And.right _ _ (@delta_compare E w _))) q290 :); have q292 := (Tropic.Step.prod_sign _ _ q14 q16 rfl _ true q140 (Mist.Rule.bridge_nn q14 q13 true q144 q291) :); have q293 := (Mist.Rule.bridge_nn r q6 true q62
     (Mist.Rule.bridge_nn q6 q16 true q134 q292) :); (Mist.Rule.bridge_pn r q26 false q60 (@And.left _ _ (@Model.rho_basic _ w _)) q293 :) :); have q296 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q8
     (Real.log q13)) (Real.log q20)) false (Mist.Rule.log_mul _ _ _ rfl q295) :); have q297 := (Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@Tropic.spot_intro _ q34 20 _ 85 rfl rfl) q296 :); have q298 := (Tropic.Lin.plus _ _ _ _ _ q127
     (Tropic.Pack.spot (Nat.pow 85 20)) q297 :); have q299 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q287) _ q298 :); have q306 := (fun (q300 : Tropic.Good Mist.kit true true q2) =>
     have q301 := (Tropic.Step.prod_sign _ _ _ q30 rfl _ _ q141 q300 :); have q302 := (Mist.Rule.bridge_nn q13 q30 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q13 q30) (@And.right _ _ (@delta_compare E w _))) q301 :);
     have q303 := (Tropic.Step.prod_sign _ _ q14 q16 rfl _ true q140 (Mist.Rule.bridge_nn q14 q13 true q144 q302) :); have q304 := (Mist.Rule.bridge_nn r q6 true q62 (Mist.Rule.bridge_nn q6 q16 true q134 q303) :);
     (Mist.Rule.bridge_pn r q26 false q60 (@And.left _ _ (@Model.rho_basic _ w _)) q304 :) :); have q307 := (Mist.Rule.bridge_lr q2 q20 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q20) (@And.left _ _ (@delta_compare E w _))) q306 :);
     have q308 := (Tropic.Lin.ofGood _ _ true q19 true _ _ q269 q307 :); have q322 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 22))) q308 _ q321 :); have q352 := (Mist.Rule.bridge_lr q13 q25 false
     (@Iff.mp _ _ (@Tropic.Op.leSub _ q13 q25) (@And.left _ _ (@Model.rho_sub_rules _ w _ _))) q157 :); have q353 := (Tropic.Lin.ofGood _ _ true q19 true _ _ q277 q352 :); have q356 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 85 33))) q353 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 34))) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q281 q355) :); have q360 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q227 _ q351) _
     (Tropic.Lin.plus _ _ _ _ _ q356 _ q359) :); have q361 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q299 _ q322) _ q360 :); have q363 := (fun (q261 : ¬Tropic.Good Mist.kit true true q19) =>
     Tropic.Lin.finish Mist.kit q34 true q19 true (Tropic.Pack.spot (Nat.pow 85 15)) (Tropic.spot_intro Mist.kit q34 15 q19 85 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 15)) (Tropic.Pack.spot (Nat.pow 85 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 17))))) (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 6))))) 4)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 5)) (Tropic.Pack.spot
     (Nat.pow 85 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 19)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 20)) (Tropic.Pack.spot (Nat.pow 85 21))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 85 19))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 22)) (Tropic.Pack.spot (Nat.pow 85 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 17))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 5)) (Tropic.Pack.spot (Nat.pow 85 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 23))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 85 24)) (Tropic.Pack.spot (Nat.pow 85 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 23))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 26)) (Tropic.Pack.spot (Nat.pow 85 25)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 27))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 7)) (Tropic.Pack.spot (Nat.pow 85 5)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 8)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 28)) (Tropic.Pack.spot (Nat.pow 85 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 29)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 8)) (Tropic.Pack.spot (Nat.pow 85 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 30)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 85 31)) (Tropic.Pack.spot (Nat.pow 85 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 30))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 33))
     (Tropic.Pack.spot (Nat.pow 85 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 18)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 34)) (Tropic.Pack.spot (Nat.pow 85 27))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 85 35))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 8)) (Tropic.Pack.spot (Nat.pow 85 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 36)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 37)) (Tropic.Pack.spot (Nat.pow 85 38))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 36))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 39))
     (Tropic.Pack.spot (Nat.pow 85 38))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 4))))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 6))) 4) (Tropic.Pack.spot (Nat.pow 85 20))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 22))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 24)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 26)))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 7))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 28))) (Tropic.Pack.spot (Nat.pow 85 31)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 34)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 37)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 39))))))) q361 0
     (@Tropic.checked _ q34 _ 85 rfl rfl) q261 :); have q365 := (fun (q260 : ¬Tropic.Good Mist.kit true true q259) => Mist.Rule.bridge_s _ _ false q260 q221 (Classical.byContradiction q363) :); have q368 := (fun
     (q258 : Tropic.Good Mist.kit true false q259) => have q366 := (Tropic.Step.sign_zero _ _ q258 (Classical.byContradiction q365) :); have q367 := (@Iff.mpr _ (Tropic.Good Mist.kit false false q259)
     (Tropic.Op.eqSub Mist.kit q2 q3) q366 :); (q1 q367 :) :); have q370 := (fun (q117 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q32 q26)) => have q240 := (Tropic.Step.of_zero _ _ true
     (Tropic.Op.maxComp Mist.kit q26 q6 q117) :); have q241 := (Tropic.Lin.ofGood _ _ true q19 true _ _ q121 (Mist.Rule.bridge_lr q32 q6 false q240 q239) :); have q243 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 85 14))) q242 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 53))) q241 :); have q257 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q227 _ q238) _ (Tropic.Lin.plus _ _ _ _ _ q243 _ q256) :);
     (Tropic.Lin.finish Mist.kit q34 true q19 false (Tropic.Pack.spot (Nat.pow 85 15)) (Tropic.spot_intro Mist.kit q34 15 q19 85 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 15)) (Tropic.Pack.spot (Nat.pow 85 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 17)))) (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 6))))) 4)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 5)) (Tropic.Pack.spot (Nat.pow 85 17)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 44)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 45)) (Tropic.Pack.spot (Nat.pow 85 46))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 85 44))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 47)) (Tropic.Pack.spot (Nat.pow 85 46))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 18))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 5)) (Tropic.Pack.spot (Nat.pow 85 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 48))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 85 49)) (Tropic.Pack.spot (Nat.pow 85 50))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 48))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 51)) (Tropic.Pack.spot (Nat.pow 85 50)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 16))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 7)) (Tropic.Pack.spot (Nat.pow 85 5)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 8)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 52)) (Tropic.Pack.spot (Nat.pow 85 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 10)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 8)) (Tropic.Pack.spot (Nat.pow 85 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 85 12)) (Tropic.Pack.spot (Nat.pow 85 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 11))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 14))
     (Tropic.Pack.spot (Nat.pow 85 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 53)) (Tropic.Pack.spot (Nat.pow 85 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 85 54))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 8)) (Tropic.Pack.spot (Nat.pow 85 54))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 55)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 56)) (Tropic.Pack.spot (Nat.pow 85 57))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 55))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 58))
     (Tropic.Pack.spot (Nat.pow 85 57))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 27))))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 6))) 4) (Tropic.Pack.spot (Nat.pow 85 45))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 47))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 49)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 51)))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 7))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 52))) (Tropic.Pack.spot (Nat.pow 85 12)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 53)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 56)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 58)))))))
     (Tropic.Lin.plus _ _ _ _ _ q225 _ q257) 0 (@Tropic.checked _ q34 _ 85 rfl rfl) (Mist.Rule.bridge_sr q2 q3 false q368 q306) :) :); have q371 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q370) :); have q373 := (fun
     (q113 : Tropic.Good Mist.kit true true q26) => Mist.Rule.bridge_np q32 q6 false (Tropic.Op.maxY Mist.kit q26 q6) q116 (Mist.Rule.bridge_nn q32 q26 true q371 q113) :); have q374 := (Mist.Rule.bridge_l r q26 false
     (Classical.byContradiction q112) q373 :); have q375 := (Tropic.Lin.ofGood _ _ true q19 false _ _ (Tropic.spot_intro Mist.kit q34 40 q29 85 rfl rfl) q374 :); have q377 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 85 40)) q375
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 3))) q376 :); have q378 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 47))) (Tropic.Lin.ofGood _ _ true q19 true _ _ q83 q158) (Tropic.Pack.spot
     (Nat.pow 85 49)) q214 :); have q379 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q109 _ q377) _ (Tropic.Lin.plus _ _ _ _ _ q152 _ q378) :); have q380 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q370) :);
     have q381 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q32) (Real.log q26)) true q380 :); have q382 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 14))) q242 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 85 59))) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q103 q381) :); have q384 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q383 _ q238) _ (Tropic.Lin.plus _ _ _ _ _ q382 _ q256) :);
     (Tropic.Lin.finish Mist.kit q34 true q19 false (Tropic.Pack.spot (Nat.pow 85 15)) (Tropic.spot_intro Mist.kit q34 15 q19 85 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 15)) (Tropic.Pack.spot (Nat.pow 85 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 17)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 40)) (Tropic.Pack.spot (Nat.pow 85 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 3))
     (Tropic.Pack.spot (Nat.pow 85 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 5)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 85 6))))) 4))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 5)) (Tropic.Pack.spot (Nat.pow 85 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 44))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 45)) (Tropic.Pack.spot (Nat.pow 85 46))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 44)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 85 47)) (Tropic.Pack.spot (Nat.pow 85 46))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 18)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 5)) (Tropic.Pack.spot
     (Nat.pow 85 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 48)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 49)) (Tropic.Pack.spot (Nat.pow 85 50))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 85 48))))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 51)) (Tropic.Pack.spot (Nat.pow 85 50))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 85 16)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 7)) (Tropic.Pack.spot (Nat.pow 85 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 8)))) 2)) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 52)) (Tropic.Pack.spot (Nat.pow 85 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 85 8)) (Tropic.Pack.spot (Nat.pow 85 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 12)) (Tropic.Pack.spot (Nat.pow 85 13)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 11)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 14)) (Tropic.Pack.spot (Nat.pow 85 13))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 85 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 59)) (Tropic.Pack.spot (Nat.pow 85 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 54))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 8)) (Tropic.Pack.spot (Nat.pow 85 54))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 55)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 85 56)) (Tropic.Pack.spot (Nat.pow 85 57))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 55))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 58)) (Tropic.Pack.spot (Nat.pow 85 57))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 85 27))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 40)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 85 6))) 4) (Tropic.Pack.spot (Nat.pow 85 45))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 47))) (Tropic.Pack.spot (Nat.pow 85 49))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 51))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 7))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 52)))
     (Tropic.Pack.spot (Nat.pow 85 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 59)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 56))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 58))))))) (Tropic.Lin.plus _ _ _ _ _ q379 _ q384) 0 (@Tropic.checked _ q34 _ 85 rfl rfl) (Mist.Rule.bridge_sr q2 q3 false q368 q306) :) :); have q387 := (Mist.Rule.bridge_eq _ _
     (Classical.byContradiction q386) :); have q388 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q15 (Real.log q4)) true q387 :); have q389 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 7))) q73
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 9))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q52 q388) :); have q393 := (Tropic.Lin.plus _ _ _ _ _ q66 _ (Tropic.Lin.plus _ _ _ _ _ q389 _ q392) :); have q395 := (Tropic.Step.of_zero _ _ true
     (Classical.byContradiction q386) :); have q399 := (fun (q394 : Tropic.Good Mist.kit true true q4) => have q396 := (Tropic.Step.prod_sign _ _ q14 q16 rfl _ true q140 (Mist.Rule.bridge_nn q14 q4 true q395 q394) :);
     have q397 := (Mist.Rule.bridge_nn r q6 true q62 (Mist.Rule.bridge_nn q6 q16 true q134 q396) :); (Mist.Rule.bridge_pn r q26 false q60 (@And.left _ _ (@Model.rho_basic _ w _)) q397 :) :);
     (Tropic.Lin.finish Mist.kit q34 true q5 true (Tropic.Pack.spot (Nat.pow 85 0)) (@Tropic.spot_intro _ _ 0 _ 85 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 0)) (Tropic.Pack.spot (Nat.pow 85 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 3))
        (Tropic.Pack.spot (Nat.pow 85 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 6)))))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 7)) (Tropic.Pack.spot (Nat.pow 85 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 85 9)) (Tropic.Pack.spot (Nat.pow 85 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 8)) (Tropic.Pack.spot (Nat.pow 85 10)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 12)) (Tropic.Pack.spot (Nat.pow 85 13))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 85 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 14)) (Tropic.Pack.spot (Nat.pow 85 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 4))))))) (Tropic.Pack.plus
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 7))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 85 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 85 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 85 14)))))) q393 0 (@Tropic.checked _ q34 _ 85 rfl rfl) (Mist.Rule.bridge_s r q4 false q335 q399) :)
   exact Classical.byContradiction q401)

lemma rim_regular (good : E.slack w = 1)
    (hf : E.T.Regular d z {x | E.rho w (pr x) < r} f) {x} (hx : E.rho w (pr x) < r) :
    ∀ᶠ y in E.rim w r,
      w.v (f x) / E.weight w d z x ≤ w.v (f y) / E.weight w d z y := by
  obtain ⟨k,t,n,b,hn,hb,e⟩ := hf
  filter_upwards [E.rim_sec w good hn hx,E.rim_lt w r] with y h hy
  rw [(e x hx).2,(e y hy).2,E.weight_add,E.weight_add] at h
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := DFunLike.coe (World.v w) (f x)
   let q3 := weight E w d z x
   let q4 := DFunLike.coe (World.v w) (f y)
   let q5 := weight E w d z y
   let q6 := Tropic.Op.inv Mist.kit q3
   let q7 := Real.log q2
   let q8 := Tropic.Op.add Mist.kit q7 (Real.log q6)
   let q9 := Tropic.Op.div Mist.kit q2 q3
   let q10 := Real.log q9
   let q11 := Tropic.Op.sub Mist.kit q8 q10
   let q12 := Tropic.Op.inv Mist.kit q5
   let q13 := Real.log q4
   let q14 := Tropic.Op.add Mist.kit q13 (Real.log q12)
   let q15 := Tropic.Op.div Mist.kit q4 q5
   let q16 := Real.log q15
   let q17 := Tropic.Op.sub Mist.kit q14 q16
   let q18 := Tropic.Op.sub Mist.kit q10 q16
   let q19 := weight E w k t x
   let q20 := Tropic.Op.add Mist.kit (Real.log q3) (Real.log q19)
   let q21 := Tropic.Op.mul Mist.kit q3 q19
   let q22 := Tropic.Op.sub Mist.kit q20 (Real.log q21)
   let q23 := Tropic.Op.inv Mist.kit q21
   let q24 := DFunLike.coe (World.v w) (f x * b x)
   let q25 := Tropic.Op.div Mist.kit q24 q21
   let q26 := Real.log q25
   let q27 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q24) (Real.log q23)) q26
   let q28 := weight E w k t y
   let q29 := Tropic.Op.mul Mist.kit q5 q28
   let q30 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q28)) (Real.log q29)
   let q31 := Tropic.Op.inv Mist.kit q29
   let q32 := Real.log q31
   let q33 := DFunLike.coe (World.v w) (f y * b y)
   let q34 := Tropic.Op.add Mist.kit (Real.log q33) q32
   let q35 := Tropic.Op.div Mist.kit q33 q29
   let q36 := Real.log q35
   let q37 := Tropic.Op.sub Mist.kit q34 q36
   let q38 := Tropic.Op.inv Mist.kit q19
   let q39 := DFunLike.coe (World.v w) (b x)
   let q40 := Real.log q39
   let q41 := Tropic.Op.add Mist.kit q40 (Real.log q38)
   let q42 := Tropic.Op.div Mist.kit q39 q19
   let q43 := Real.log q42
   let q44 := Tropic.Op.sub Mist.kit q41 q43
   let q45 := Tropic.Op.inv Mist.kit q28
   let q46 := DFunLike.coe (World.v w) (b y)
   let q47 := Real.log q46
   let q48 := Tropic.Op.div Mist.kit q46 q28
   let q49 := Real.log q48
   let q50 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q47 (Real.log q45)) q49
   let q51 := Tropic.Op.mul Mist.kit q2 q39
   let q52 := Real.log q51
   let q53 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q7 q40) q52
   let q54 := Tropic.Op.add Mist.kit q13 q47
   let q55 := Tropic.Op.mul Mist.kit q4 q46
   let q56 := Tropic.Op.sub Mist.kit q54 (Real.log q55)
   let q57 : (Tropic.Basis Mist.kit) := { base := 103, env := Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q6) (Tropic.fork Mist.kit 1 (fun h =>
                                            Real.log q3) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 3 (fun h => q7) (Tropic.fork Mist.kit 4 (fun h => q8) fun h => q11))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6
                                            (fun h => q10) (Tropic.fork Mist.kit 7 (fun h => Real.log q12) fun h => Real.log q5)) (Tropic.fork Mist.kit 9 (fun h => q13) (Tropic.fork Mist.kit 10 (fun h => q14) fun h => q17))))
                                            (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 12 (fun h => q16) (Tropic.fork Mist.kit 13 (fun h => q18) fun h => Real.log q19)) (Tropic.fork Mist.kit 15 (fun h => q20)
                                            (Tropic.fork Mist.kit 16 (fun h => q22) fun h => Real.log q21))) (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 18 (fun h => Real.log q23) (Tropic.fork Mist.kit 19 (fun h => Real.log q24) fun h =>
                                            Tropic.Op.add Mist.kit (Real.log q24) (Real.log q23))) (Tropic.fork Mist.kit 21 (fun h => q27) (Tropic.fork Mist.kit 22 (fun h => q26) fun h => Real.log q28))))) (Tropic.fork Mist.kit 35
     (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 24 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q28)) (Tropic.fork Mist.kit 25 (fun h => q30) fun h => Real.log q29)) (Tropic.fork Mist.kit 27
     (fun h => q32) (Tropic.fork Mist.kit 28 (fun h => Real.log q33) fun h => q34))) (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 30 (fun h => q37) (Tropic.fork Mist.kit 31 (fun h => q36) fun h => Tropic.Op.sub Mist.kit q26 q36))
     (Tropic.fork Mist.kit 33 (fun h => Real.log q38) (Tropic.fork Mist.kit 34 (fun h => q40) fun h => q41)))) (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 38 (Tropic.fork Mist.kit 36 (fun h => q44) (Tropic.fork Mist.kit 37 (fun h => q43)
     fun h => Real.log q45)) (Tropic.fork Mist.kit 39 (fun h => q47) (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.add Mist.kit q47 (Real.log q45)) fun h => q50))) (Tropic.fork Mist.kit 44 (Tropic.fork Mist.kit 42 (fun h => q49)
     (Tropic.fork Mist.kit 43 (fun h => Tropic.Op.add Mist.kit q7 q40) fun h => q53)) (Tropic.fork Mist.kit 46 (Tropic.fork Mist.kit 45 (fun h => q52) fun h => q54) (Tropic.fork Mist.kit 47 (fun h => q56) fun h => Real.log q55))))) }
   have q58 := Tropic.spot_intro Mist.kit q57 0 (Real.log q6) 103 rfl rfl
   have q59 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q57 3 q7 103 rfl rfl) _ _ q58 _ _ (Tropic.spot_intro Mist.kit q57 4 q8 103 rfl rfl) (@Eq.refl ℝ q8)
   have q60 := Tropic.Lin.radd Mist.kit q57 q11 (Tropic.Pack.spot (Nat.pow 103 5)) (Tropic.spot_intro Mist.kit q57 5 q11 103 rfl rfl) q10 (Tropic.Pack.spot (Nat.pow 103 6)) (Tropic.spot_intro Mist.kit q57 6 q10 103 rfl rfl) q8
     (Tropic.Pack.spot (Nat.pow 103 4)) (Tropic.spot_intro Mist.kit q57 4 q8 103 rfl rfl) (Tropic.Op.subRow Mist.kit q8 q10)
   have q61 := Tropic.Lin.rzNeg Mist.kit q57 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 103 5)) (Tropic.Pack.spot (Nat.pow 103 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103 4)))) q60
   have q62 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 103 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 103 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 103 rfl rfl)
     (@Mist.Rule.log_inv q3))) _ (Tropic.Lin.rzPlus _ _ _ q59 _ q61)
   have q63 := Tropic.spot_intro Mist.kit q57 7 (Real.log q12) 103 rfl rfl
   have q64 := Tropic.spot_intro Mist.kit q57 8 (Real.log q5) 103 rfl rfl
   have q65 := Tropic.spot_intro Mist.kit q57 2 (Tropic.Step.zero Mist.kit) 103 rfl rfl
   have q66 := Tropic.Lin.radd Mist.kit q57 (Real.log q12) (Tropic.Pack.spot (Nat.pow 103 7)) q63 (Real.log q5) (Tropic.Pack.spot (Nat.pow 103 8)) q64 (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 103 2)) q65 (Mist.Rule.log_inv q5)
   have q67 := Tropic.spot_intro Mist.kit q57 10 q14 103 rfl rfl
   have q68 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q57 9 q13 103 rfl rfl) _ _ q63 _ _ q67 rfl
   have q69 := Tropic.Lin.rzPlus _ _ _ q66 _ (Tropic.Lin.rzNeg _ _ _ q68)
   have q70 := Tropic.spot_intro Mist.kit q57 11 q17 103 rfl rfl
   have q71 := Tropic.spot_intro Mist.kit q57 12 q16 103 rfl rfl
   have q72 := Tropic.Lin.radd Mist.kit q57 q17 (Tropic.Pack.spot (Nat.pow 103 11)) q70 q16 (Tropic.Pack.spot (Nat.pow 103 12)) q71 q14 (Tropic.Pack.spot (Nat.pow 103 10)) q67 (Tropic.Op.subRow Mist.kit q14 q16)
   have q73 := Tropic.spot_intro Mist.kit q57 13 q18 103 rfl rfl
   have q74 := Tropic.Lin.radd _ _ _ _ q73 _ _ q71 _ _ (Tropic.spot_intro Mist.kit q57 6 q10 103 rfl rfl) (Tropic.Op.subRow Mist.kit q10 q16)
   have q75 := Tropic.Lin.rzNeg Mist.kit q57 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 103 13)) (Tropic.Pack.spot (Nat.pow 103 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103 6)))) q74
   have q76 := Tropic.Lin.rzPlus _ _ _ q69 _ (Tropic.Lin.rzPlus _ _ _ q72 _ q75)
   have q77 := Tropic.spot_intro Mist.kit q57 1 (Real.log q3) 103 rfl rfl
   have q78 := Tropic.spot_intro Mist.kit q57 14 (Real.log q19) 103 rfl rfl
   have q79 := Tropic.spot_intro Mist.kit q57 15 q20 103 rfl rfl
   have q80 := Tropic.Lin.radd _ _ _ _ q77 _ _ q78 _ _ q79 (@Eq.refl ℝ q20)
   have q81 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q57 q22 _ (@Tropic.spot_intro _ q57 16 q22 103 rfl rfl) _ _ (@Tropic.spot_intro _ q57 17 _ 103 rfl rfl) q20 _ q79 (@Tropic.Op.subRow _ q20 _))
   have q82 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q57 _ _ (@Tropic.spot_intro _ q57 18 _ 103 rfl rfl) _ _ (@Tropic.spot_intro _ q57 17 _ 103 rfl rfl) _ _ q65 (@Mist.Rule.log_inv q21)) _ (@Tropic.Lin.rzNeg _ q57 _
     (@Tropic.Lin.radd _ q57 _ _ (@Tropic.spot_intro _ q57 19 _ 103 rfl rfl) _ _ (@Tropic.spot_intro _ q57 18 _ 103 rfl rfl) _ _ (@Tropic.spot_intro _ q57 20 _ 103 rfl rfl) rfl))
   have q83 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q80 _ q81) _ q82
   have q84 := Tropic.spot_intro Mist.kit q57 21 q27 103 rfl rfl
   have q85 := Tropic.spot_intro Mist.kit q57 22 q26 103 rfl rfl
   have q86 := Tropic.spot_intro Mist.kit q57 20 (Tropic.Op.add Mist.kit (Real.log q24) (Real.log q23)) 103 rfl rfl
   have q87 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q24) (Real.log q23)) q26
   have q88 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q57 _ _ q64 _ _ (@Tropic.spot_intro _ q57 23 _ 103 rfl rfl) _ _ (@Tropic.spot_intro _ q57 24 _ 103 rfl rfl) rfl)
   have q89 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q84 _ _ q85 _ _ q86 q87) _ q88
   have q90 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q57 q30 _ (@Tropic.spot_intro _ q57 25 q30 103 rfl rfl) _ _ (@Tropic.spot_intro _ q57 26 _ 103 rfl rfl) _ _ (@Tropic.spot_intro _ q57 24 _ 103 rfl rfl) (@Tropic.Op.subRow _ _ _)) _
     (@Tropic.Lin.rzNeg _ q57 _ (@Tropic.Lin.radd _ q57 q32 _ (@Tropic.spot_intro _ q57 27 q32 103 rfl rfl) _ _ (@Tropic.spot_intro _ q57 26 _ 103 rfl rfl) _ _ q65 (@Mist.Rule.log_inv q29)))
   have q91 := Tropic.Lin.rzPlus _ _ _ q83 _ (Tropic.Lin.rzPlus _ _ _ q89 _ q90)
   have q92 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q62 _ q76) _ q91
   have q93 := Tropic.spot_intro Mist.kit q57 28 (Real.log q33) 103 rfl rfl
   have q94 := Tropic.spot_intro Mist.kit q57 27 q32 103 rfl rfl
   have q95 := Tropic.spot_intro Mist.kit q57 29 q34 103 rfl rfl
   have q96 := Tropic.Lin.radd _ _ _ _ q93 _ _ q94 _ _ q95 (@Eq.refl ℝ q34)
   have q97 := Tropic.spot_intro Mist.kit q57 30 q37 103 rfl rfl
   have q98 := Tropic.spot_intro Mist.kit q57 31 q36 103 rfl rfl
   have q99 := Tropic.Lin.radd _ _ _ _ q97 _ _ q98 _ _ q95 (Tropic.Op.subRow Mist.kit q34 q36)
   have q100 := Tropic.Lin.rzPlus _ _ _ q96 _ (Tropic.Lin.rzNeg _ _ _ q99)
   have q101 := Tropic.spot_intro Mist.kit q57 32 (Tropic.Op.sub Mist.kit q26 q36) 103 rfl rfl
   have q102 := Tropic.Lin.radd _ _ _ _ q101 _ _ q98 _ _ q85 (Tropic.Op.subRow Mist.kit q26 q36)
   have q103 := Tropic.spot_intro Mist.kit q57 33 (Real.log q38) 103 rfl rfl
   have q104 := Tropic.Lin.radd _ _ _ _ q103 _ _ q78 _ _ q65 (Mist.Rule.log_inv q19)
   have q105 := Tropic.Lin.rzPlus _ _ _ q102 _ (Tropic.Lin.rzNeg _ _ _ q104)
   have q106 := Tropic.spot_intro Mist.kit q57 34 q40 103 rfl rfl
   have q107 := Tropic.spot_intro Mist.kit q57 35 q41 103 rfl rfl
   have q108 := Tropic.Lin.radd _ _ _ _ q106 _ _ q103 _ _ q107 (@Eq.refl ℝ q41)
   have q109 := Tropic.spot_intro Mist.kit q57 36 q44 103 rfl rfl
   have q110 := Tropic.spot_intro Mist.kit q57 37 q43 103 rfl rfl
   have q111 := Tropic.Lin.radd _ _ _ _ q109 _ _ q110 _ _ q107 (Tropic.Op.subRow Mist.kit q41 q43)
   have q112 := Tropic.Lin.rzPlus _ _ _ q108 _ (Tropic.Lin.rzNeg _ _ _ q111)
   have q113 := Tropic.spot_intro Mist.kit q57 38 (Real.log q45) 103 rfl rfl
   have q114 := Tropic.spot_intro Mist.kit q57 23 (Real.log q28) 103 rfl rfl
   have q115 := Tropic.Lin.radd _ _ _ _ q113 _ _ q114 _ _ q65 (Mist.Rule.log_inv q28)
   have q116 := Tropic.Lin.rzPlus _ _ _ q115 _ (@Tropic.Lin.rzNeg _ q57 _ (@Tropic.Lin.radd _ q57 q47 _ (@Tropic.spot_intro _ q57 39 q47 103 rfl rfl) _ _ q113 _ _ (@Tropic.spot_intro _ q57 40 _ 103 rfl rfl) rfl))
   have q117 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q100 _ q105) _ (Tropic.Lin.rzPlus _ _ _ q112 _ q116)
   have q118 := Tropic.spot_intro Mist.kit q57 42 q49 103 rfl rfl
   have q121 := fun (q119 : Z) (q120 : Model.rho E.toModel w (DFunLike.coe pr q119) < r) => And.left (e _ q120)
   have q122 := @cost_constant _ _ qi1 _ _ _ _ good hb q121 _ _ hx hy
   have q123 := Tropic.Lin.req Mist.kit q57 q43 (Tropic.Pack.spot (Nat.pow 103 37)) q110 q49 (Tropic.Pack.spot (Nat.pow 103 42)) q118 (Mist.Rule.eq_log _ _ q122)
   have q124 := Tropic.spot_intro Mist.kit q57 41 q50 103 rfl rfl
   have q125 := Tropic.spot_intro Mist.kit q57 40 (Tropic.Op.add Mist.kit q47 (Real.log q45)) 103 rfl rfl
   have q126 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q47 (Real.log q45)) q49
   have q127 := Tropic.Lin.radd _ _ _ _ q124 _ _ q118 _ _ q125 q126
   have q128 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q57 q7 _ (Tropic.spot_intro Mist.kit q57 3 q7 103 rfl rfl) q40 _ q106 _ _ (@Tropic.spot_intro _ q57 43 _ 103 rfl rfl) rfl)
   have q129 := Tropic.spot_intro Mist.kit q57 44 q53 103 rfl rfl
   have q130 := Tropic.spot_intro Mist.kit q57 45 q52 103 rfl rfl
   have q131 := Tropic.spot_intro Mist.kit q57 43 (Tropic.Op.add Mist.kit q7 q40) 103 rfl rfl
   have q132 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q7 q40) q52
   have q133 := Tropic.Lin.radd _ _ _ _ q129 _ _ q130 _ _ q131 q132
   have q134 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q127 _ q123) _ (Tropic.Lin.rzPlus _ _ _ q128 _ q133)
   have q135 := Tropic.spot_intro Mist.kit q57 19 (Real.log q24) 103 rfl rfl
   have q136 := @Mist.Abs.mul ℂ Complex.instField (World.v w) (f x) (b x)
   have q137 := Tropic.Lin.req Mist.kit q57 (Real.log q24) (Tropic.Pack.spot (Nat.pow 103 19)) q135 q52 (Tropic.Pack.spot (Nat.pow 103 45)) q130 (Mist.Rule.eq_log _ _ q136)
   have q138 := Tropic.spot_intro Mist.kit q57 39 q47 103 rfl rfl
   have q139 := Tropic.spot_intro Mist.kit q57 46 q54 103 rfl rfl
   have q140 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q57 9 q13 103 rfl rfl) _ _ q138 _ _ q139 (@Eq.refl ℝ q54)
   have q141 := Tropic.Lin.rzPlus Mist.kit q57 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 103 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103 45)))) q137 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 103 9))
     (Tropic.Pack.spot (Nat.pow 103 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103 46)))) q140
   have q142 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q57 _ _ q93 _ _ (@Tropic.spot_intro _ q57 48 _ 103 rfl rfl) (@Mist.Rule.eq_log q33 q55 (@Mist.Abs.mul _ _ _ _ _)))
   have q143 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q57 _ (@Tropic.Lin.radd _ q57 q56 _ (@Tropic.spot_intro _ q57 47 q56 103 rfl rfl) _ _ (@Tropic.spot_intro _ q57 48 _ 103 rfl rfl) q54 _ q139 (@Tropic.Op.subRow _ q54 _))) _ q142
   have q144 := Tropic.Lin.rzPlus _ _ _ q134 _ (Tropic.Lin.rzPlus _ _ _ q141 _ q143)
   have q145 := Tropic.Lin.rzPlus _ _ _ q92 _ (Tropic.Lin.rzPlus _ _ _ q117 _ q144)
   have q151 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q5
   have q152 := Tropic.Step.inv_good Mist.kit q5 q12 rfl true true
   have q154 := fun (q150 : ¬Tropic.Good Mist.kit true false q12) => @Iff.mp (0 < q5) (¬Tropic.Good Mist.kit true true q5) q151 (weight_pos E w d z y) (Iff.mp q152 (Tropic.Step.sign_cover _ _ q150))
   have q155 := Tropic.Step.prod_sign _ q4 _ q15 (Tropic.Op.divRow Mist.kit q4 q5) false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Classical.byContradiction q154)
   have q157 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q3
   have q158 := Tropic.Step.inv_good Mist.kit q3 q6 rfl true true
   have q160 := fun (q156 : ¬Tropic.Good Mist.kit true false q6) => @Iff.mp (0 < q3) (¬Tropic.Good Mist.kit true true q3) q157 (weight_pos E w d z x) (Iff.mp q158 (Tropic.Step.sign_cover _ _ q156))
   have q165 := fun (q163 : Tropic.Good Mist.kit false false q6) => @Iff.mp (0 < q3) (¬Tropic.Good Mist.kit true true q3) q157 (weight_pos E w d z x) (@Iff.mp _ _ q158 (@Tropic.Step.of_zero _ q6 _ q163))
   have q174 := fun (q171 : Tropic.Good Mist.kit false false q39) => have q172 := (Iff.mp (@And.right _ _ (@Mist.Abs.basic _ _ _ _)) q171 :); (Iff.mp (Iff.refl (¬b x = 0)) (And.left (e _ hx)) q172 :)
   have q175 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (f x * b x)
   have q176 := @Iff.mp (Tropic.Good Mist.kit true false q24) (Tropic.Good Mist.kit true false q51) (Mist.Rule.eq_sign _ _ false q136) (And.left q175)
   have q182 := Tropic.Step.inv_good Mist.kit q3 q6 rfl false false
   have q185 := fun (q181 : Tropic.Good Mist.kit false false q3) => have q183 := (Iff.mp q158 (Tropic.Step.of_zero _ _ true (Iff.mpr q182 q181)) :); (@Iff.mp (0 < q3) (¬Tropic.Good Mist.kit true true q3) q157 (weight_pos E w d z x) q183 :)
   have q187 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q19
   have q188 := Tropic.Step.inv_good Mist.kit q19 q38 rfl true true
   have q189 := Tropic.Step.inv_good Mist.kit q19 q38 rfl false false
   have q192 := fun (q186 : Tropic.Good Mist.kit false false q19) => have q190 := (Iff.mp q188 (Tropic.Step.of_zero _ _ true (Iff.mpr q189 q186)) :);
     (@Iff.mp (0 < q19) (¬Tropic.Good Mist.kit true true q19) q187 (weight_pos E w k t x) q190 :)
   have q193 := Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q23) false false
   have q195 := fun (q180 : Tropic.Good Mist.kit false false q23) => Tropic.Step.prod_nz Mist.kit q3 q19 q21 (@Eq.refl ℝ q21) q185 q192 (Iff.mp q193 q180)
   have q196 := Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q23) true false
   have q197 := Tropic.Step.inv_good Mist.kit q19 q38 rfl true false
   have q200 := fun (q198 : ¬Tropic.Good Mist.kit true false q38) => @Iff.mp (0 < q19) (¬Tropic.Good Mist.kit true true q19) q187 (weight_pos E w k t x) (@Iff.mp _ _ q188 (@Tropic.Step.sign_cover _ q38 q198))
   have q201 := Tropic.Step.prod_sign _ _ _ q21 rfl _ _ (@Iff.mp _ _ (@Tropic.Step.inv_good _ q3 q6 rfl _ _) (Classical.byContradiction q160)) (Iff.mp q197 (Classical.byContradiction q200))
   have q202 := Tropic.Step.prod_sign Mist.kit q24 q23 q25 (Tropic.Op.divRow Mist.kit q24 q21) false false (And.left q175) (Iff.mpr q196 q201)
   have q203 := @Mist.Abs.mul ℂ Complex.instField (World.v w) (f y) (b y)
   have q206 := Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q31) true false
   have q207 := Tropic.Step.inv_good Mist.kit q28 q45 rfl true false
   have q209 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q28
   have q210 := Tropic.Step.inv_good Mist.kit q28 q45 rfl true true
   have q212 := fun (q208 : ¬Tropic.Good Mist.kit true false q45) => @Iff.mp (0 < q28) (¬Tropic.Good Mist.kit true true q28) q209 (weight_pos E w k t y) (Iff.mp q210 (Tropic.Step.sign_cover _ _ q208))
   have q213 := Tropic.Step.prod_sign _ _ _ q29 rfl _ _ (@Iff.mp _ _ (@Tropic.Step.inv_good _ q5 q12 rfl _ _) (Classical.byContradiction q154)) (Iff.mp q207 (Classical.byContradiction q212))
   have q220 := fun (q218 : Tropic.Good Mist.kit false false q12) => @Iff.mp (0 < q5) (¬Tropic.Good Mist.kit true true q5) q151 (weight_pos E w d z y) (@Iff.mp _ _ q152 (@Tropic.Step.of_zero _ q12 _ q218))
   have q226 := Tropic.spot_intro Mist.kit q57 16 q22 103 rfl rfl
   have q227 := Tropic.Step.prod_nz Mist.kit q3 q19 q21 rfl q185 q192
   have q228 := Tropic.Step.of_zero Mist.kit q22 false (Mist.Rule.log_mul _ _ _ rfl q227)
   have q229 := Tropic.Lin.ofGood Mist.kit q57 true q18 false q22 (Tropic.Pack.spot (Nat.pow 103 16)) q226 q228
   have q233 := Tropic.spot_intro Mist.kit q57 25 q30 103 rfl rfl
   have q235 := Tropic.Step.inv_good Mist.kit q5 q12 rfl false false
   have q238 := fun (q234 : Tropic.Good Mist.kit false false q5) => have q236 := (Iff.mp q152 (Tropic.Step.of_zero _ _ true (Iff.mpr q235 q234)) :); (@Iff.mp (0 < q5) (¬Tropic.Good Mist.kit true true q5) q151 (weight_pos E w d z y) q236 :)
   have q240 := Tropic.Step.inv_good Mist.kit q28 q45 rfl false false
   have q243 := fun (q239 : Tropic.Good Mist.kit false false q28) => have q241 := (Iff.mp q210 (Tropic.Step.of_zero _ _ true (Iff.mpr q240 q239)) :);
     (@Iff.mp (0 < q28) (¬Tropic.Good Mist.kit true true q28) q209 (weight_pos E w k t y) q241 :)
   have q244 := Tropic.Step.prod_nz Mist.kit q5 q28 q29 rfl q238 q243
   have q245 := Tropic.Step.of_zero Mist.kit q30 true (Mist.Rule.log_mul _ _ _ rfl q244)
   have q246 := Tropic.Lin.ofGood Mist.kit q57 true q18 true q30 (Tropic.Pack.spot (Nat.pow 103 25)) q233 q245
   have q255 := Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q31) false false
   have q257 := fun (q254 : Tropic.Good Mist.kit false false q31) => Tropic.Step.prod_nz Mist.kit q5 q28 q29 (@Eq.refl ℝ q29) q238 q243 (Iff.mp q255 q254)
   have q268 := fun (q266 : Tropic.Good Mist.kit false false q38) => @Iff.mp (0 < q19) (¬Tropic.Good Mist.kit true true q19) q187 (weight_pos E w k t x) (@Iff.mp _ _ q188 (@Tropic.Step.of_zero _ q38 _ q266))
   have q269 := Tropic.Step.prod_nz Mist.kit q39 q38 q42 (Tropic.Op.divRow Mist.kit q39 q19) q174 q268
   have q270 := Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q39 q19) q269
   have q271 := Tropic.Lin.ofGood Mist.kit q57 true q18 false q44 (Tropic.Pack.spot (Nat.pow 103 36)) q109 (Tropic.Step.of_zero Mist.kit q44 false q270)
   have q275 := Tropic.Step.prod_sign _ q46 _ q48 (Tropic.Op.divRow Mist.kit q46 q28) false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Classical.byContradiction q212)
   have q276 := @Iff.mpr (Tropic.Good Mist.kit true false q42) (Tropic.Good Mist.kit true false q48) (Mist.Rule.eq_sign _ _ false q122) q275
   have q280 := fun (q274 : Tropic.Good Mist.kit false false q46) => have q277 := (Tropic.Step.prod_sign _ _ _ q48 (Tropic.Op.divRow Mist.kit q46 q28) _ _ (Tropic.Step.of_zero Mist.kit q46 true q274) (Classical.byContradiction q212) :);
     have q278 := (@Iff.mpr (Tropic.Good Mist.kit true true q42) (Tropic.Good Mist.kit true true q48) (Mist.Rule.eq_sign _ _ true q122) q277 :);
     (Tropic.Step.prod_nz Mist.kit q39 q38 q42 (Tropic.Op.divRow Mist.kit q39 q19) q174 q268 (Tropic.Step.sign_zero _ _ q276 q278) :)
   have q283 := fun (q281 : Tropic.Good Mist.kit false false q45) => @Iff.mp (0 < q28) (¬Tropic.Good Mist.kit true true q28) q209 (weight_pos E w k t y) (@Iff.mp _ _ q210 (@Tropic.Step.of_zero _ q45 _ q281))
   have q284 := Tropic.Step.prod_nz Mist.kit q46 q45 q48 (Tropic.Op.divRow Mist.kit q46 q28) q280 q283
   have q285 := Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q46 q28) q284
   have q286 := Tropic.Lin.ofGood Mist.kit q57 true q18 true q50 (Tropic.Pack.spot (Nat.pow 103 41)) q124 (Tropic.Step.of_zero Mist.kit q50 true q285)
   have q290 := Tropic.spot_intro Mist.kit q57 47 q56 103 rfl rfl
   have q301 := fun (q1 : ¬q2 / q3 ≤ q4 / q5) => have q149 := (fun (q147 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q9 q15)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub _ q9 q15) q147) :); have q162 := (fun
     (q146 : Tropic.Good Mist.kit false false q2) => have q161 := (Tropic.Step.prod_sign _ _ _ q9 (Tropic.Op.divRow Mist.kit q2 q3) _ _ (Tropic.Step.of_zero Mist.kit q2 true q146) (Classical.byContradiction q160) :);
     (Mist.Rule.bridge_pn q9 q15 false q149 q155 q161 :) :); have q166 := (Tropic.Step.prod_nz Mist.kit q2 q6 q9 (Tropic.Op.divRow Mist.kit q2 q3) q162 q165 :); have q167 := (Mist.Rule.log_mul _ _ _
     (Tropic.Op.divRow Mist.kit q2 q3) q166 :); have q168 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro Mist.kit q57 5 q11 103 rfl rfl) (Tropic.Step.of_zero Mist.kit q11 false q167) :); have q179 := (fun
     (q170 : Tropic.Good Mist.kit false false q24) => have q177 := (@Iff.mp (Tropic.Good Mist.kit true true q24) (Tropic.Good Mist.kit true true q51) (Mist.Rule.eq_sign _ _ true q136) (Tropic.Step.of_zero Mist.kit q24 true q170) :);
     (Tropic.Step.prod_nz Mist.kit q2 q39 q51 (@Eq.refl ℝ q51) q162 q174 (Tropic.Step.sign_zero _ _ q176 q177) :) :); have q217 := (fun (q169 : Tropic.Good Mist.kit false false q4) =>
     have q204 := (Tropic.Step.prod_sign _ _ q46 q55 rfl _ false (Tropic.Step.of_zero Mist.kit q4 true q169) (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :); have q205 := (@Iff.mpr (Tropic.Good Mist.kit true true q33)
     (Tropic.Good Mist.kit true true q55) (Mist.Rule.eq_sign _ _ true q203) q204 :); have q214 := (Tropic.Step.prod_sign _ _ _ q35 (Tropic.Op.divRow Mist.kit q33 q29) _ _ q205 (Iff.mpr q206 q213) :);
     have q215 := (Mist.Rule.bridge_nn q25 q35 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q25 q35) h) q214 :); (Tropic.Step.prod_nz Mist.kit q24 q23 q25 (Tropic.Op.divRow Mist.kit q24 q21) q179 q195 (Tropic.Step.sign_zero _ _ q202 q215) :) :);
     have q221 := (Tropic.Step.prod_nz Mist.kit q4 q12 q15 (Tropic.Op.divRow Mist.kit q4 q5) q217 q220 :); have q222 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q4 q5) q221 :); have q223 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q70
     (Tropic.Step.of_zero Mist.kit q17 true q222) :); have q224 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 103 5)) q168 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103 11))) q223 :); have q225 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q18 _ q145) _ q224 :); have q230 := (Tropic.Step.prod_nz Mist.kit q24 q23 q25 (Tropic.Op.divRow Mist.kit q24 q21) q179 q195 :); have q231 := (Mist.Rule.log_mul _ _ _
     (Tropic.Op.divRow Mist.kit q24 q21) q230 :); have q232 := (Tropic.Lin.ofGood Mist.kit q57 true q18 true q27 (Tropic.Pack.spot (Nat.pow 103 21)) q84 (Tropic.Step.of_zero Mist.kit q27 true q231) :); have q247 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103 21))) q232 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103 25))) q246 :); have q248 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 103 16)) q229 _ q247 :); have q253 := (fun
     (q249 : Tropic.Good Mist.kit false false q33) => have q250 := (Tropic.Step.prod_sign _ _ _ q35 (Tropic.Op.divRow Mist.kit q33 q29) _ _ (Tropic.Step.of_zero Mist.kit q33 true q249) (Iff.mpr q206 q213) :);
     have q251 := (Mist.Rule.bridge_nn q25 q35 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q25 q35) h) q250 :); (Tropic.Step.prod_nz Mist.kit q24 q23 q25 (Tropic.Op.divRow Mist.kit q24 q21) q179 q195 (Tropic.Step.sign_zero _ _ q202 q251) :) :);
     have q258 := (Tropic.Step.prod_nz Mist.kit q33 q31 q35 (Tropic.Op.divRow Mist.kit q33 q29) q253 q257 :); have q259 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q33 q29) q258 :);
     have q260 := (Tropic.Lin.ofGood Mist.kit q57 true q18 false q37 (Tropic.Pack.spot (Nat.pow 103 30)) q97 (Tropic.Step.of_zero Mist.kit q37 false q259) :); have q263 := (fun (q261 : Tropic.Good Mist.kit true true q25) =>
     Tropic.Step.prod_nz Mist.kit q24 q23 q25 (Tropic.Op.divRow Mist.kit q24 q21) q179 q195 (Tropic.Step.sign_zero _ _ q202 q261) :); have q264 := (Mist.Rule.bridge_lr q25 q35 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q25 q35) h) q263 :);
     have q265 := (Tropic.Lin.ofGood _ _ true q18 true _ _ q101 q264 :); have q272 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103 32))) q265 (Tropic.Pack.spot (Nat.pow 103 36)) q271 :);
     have q273 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 103 30)) q260 _ q272 :); have q287 := (Tropic.Step.prod_nz Mist.kit q2 q39 q51 rfl q162 q174 :); have q288 := (@Tropic.Step.of_zero.{0} Mist.kit q53 true
     (Mist.Rule.log_mul _ _ _ (@Eq.refl ℝ q51) q287) :); have q289 := (Tropic.Lin.ofGood Mist.kit q57 true q18 true q53 (Tropic.Pack.spot (Nat.pow 103 44)) q129 q288 :);
     have q291 := (Tropic.Step.prod_nz Mist.kit q4 q46 q55 rfl q217 q280 :); have q292 := (@Tropic.Step.of_zero.{0} Mist.kit q56 false (Mist.Rule.log_mul _ _ _ (@Eq.refl ℝ q55) q291) :);
     have q293 := (Tropic.Lin.ofGood Mist.kit q57 true q18 false q56 (Tropic.Pack.spot (Nat.pow 103 47)) q290 q292 :); have q294 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103 44))) q289 (Tropic.Pack.spot
     (Nat.pow 103 47)) q293 :); have q295 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103 41))) q286 _ q294 :); have q296 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q225 _ q248) _
     (Tropic.Lin.plus _ _ _ _ _ q273 _ q295) :); have q299 := (fun (q297 : Tropic.Good Mist.kit true true q15) => Tropic.Step.prod_nz Mist.kit q4 q12 q15 (Tropic.Op.divRow Mist.kit q4 q5) q217 q220 (Tropic.Step.sign_zero _ _ q155 q297) :);
     (Tropic.Lin.finish Mist.kit q57 true q18 true (Tropic.Pack.spot (Nat.pow 103 13)) (@Tropic.spot_intro _ _ 13 _ 103 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 103 0)) (Tropic.Pack.spot (Nat.pow 103 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103 2))))) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 103 3)) (Tropic.Pack.spot (Nat.pow 103 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 103 5)) (Tropic.Pack.spot (Nat.pow 103 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 103 7)) (Tropic.Pack.spot (Nat.pow 103 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 103 9)) (Tropic.Pack.spot (Nat.pow 103 7)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 103 11)) (Tropic.Pack.spot (Nat.pow 103 12))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 103 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 103 13)) (Tropic.Pack.spot (Nat.pow 103 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103 6)))))))) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 103 1)) (Tropic.Pack.spot (Nat.pow 103 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103 15)))) (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 103 16)) (Tropic.Pack.spot (Nat.pow 103 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103 15)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 103 18)) (Tropic.Pack.spot (Nat.pow 103 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 103 19))
        (Tropic.Pack.spot (Nat.pow 103 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103 20))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 103 21)) (Tropic.Pack.spot
        (Nat.pow 103 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103 20)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 103 8)) (Tropic.Pack.spot (Nat.pow 103 23))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 103 24)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 103 25)) (Tropic.Pack.spot (Nat.pow 103 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103 24))))
        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 103 27)) (Tropic.Pack.spot (Nat.pow 103 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103 2))))))))) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 103 28)) (Tropic.Pack.spot (Nat.pow 103 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103 29)))) (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 103 30)) (Tropic.Pack.spot (Nat.pow 103 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103 29)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 103 32)) (Tropic.Pack.spot (Nat.pow 103 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103 22)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 103 33))
        (Tropic.Pack.spot (Nat.pow 103 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 103 34)) (Tropic.Pack.spot
        (Nat.pow 103 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103 35)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 103 36)) (Tropic.Pack.spot (Nat.pow 103 37))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 103 35)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 103 38)) (Tropic.Pack.spot (Nat.pow 103 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103 2))))
        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 103 39)) (Tropic.Pack.spot (Nat.pow 103 38))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103 40)))))))) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 103 41)) (Tropic.Pack.spot (Nat.pow 103 42))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103 40)))) (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 103 37)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103 42))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 103 3)) (Tropic.Pack.spot (Nat.pow 103 34)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103 43))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 103 44)) (Tropic.Pack.spot (Nat.pow 103 45))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103 43))))))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 103 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103 45)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 103 9))
        (Tropic.Pack.spot (Nat.pow 103 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103 46))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 103 47)) (Tropic.Pack.spot
        (Nat.pow 103 48))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103 46))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 103 28)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103 48)))))))))) (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 103 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103 11))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 103 16)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103 21)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103 25)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 103 30)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103 32))) (Tropic.Pack.spot
        (Nat.pow 103 36)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103 41))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 103 44))) (Tropic.Pack.spot (Nat.pow 103 47)))))) q296 0
        (@Tropic.checked _ q57 _ 103 rfl rfl) (Mist.Rule.bridge_s q9 q15 false q149 q299) :)
   exact Classical.byContradiction q301)

end Geo

lemma Theta.Regular.divide_sigma {T : Theta} {d z f S}
    (hf : T.Regular d z S f) (hs : 0 ∈ S) (h0 : f 0 = 0) :
    ∃ g, T.Regular (d-1) z S g ∧ ∀ x ∈ S, f x = T.sigma x * g x := by
  obtain ⟨k,t,n,b,hn,hb,e⟩ := hf
  obtain ⟨m,hm,eq⟩ := hn.divide_psi (a := 0) (by rw [neg_zero,(e 0 hs).2,h0,zero_mul])
  refine ⟨fun x ↦ m x / b x,⟨k,t,m,b,hm.adjust (by abel) (by abel),hb,
    fun x hx ↦ ⟨(e x hx).1,(div_mul_cancel₀ _ (e x hx).1).symm⟩⟩,fun x hx ↦ ?_⟩
  rw [←mul_div_assoc, eq_div_iff (e x hx).1, ←(e x hx).2,eq,Theta.psi_zero_left]

namespace Geo

variable (E : Geo) (w : World) [Mist.Ultra w.v]
  (good : E.slack w = 1) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
  {d : ℤ} {z : Z} {f : Z → ℂ}

include good hr hr1

set_option maxHeartbeats 4000000 in
lemma schwarz (hf : E.T.Regular d z {x | E.rho w (pr x) < r} f)
    (h0 : f 0 = 0) {B : ℝ}
    (b : ∀ᶠ x in E.rim w r, w.v (f x) / E.weight w d z x ≤ B)
    {x} (hx : E.rho w (pr x) < r) :
    w.v (f x) / E.weight w d z x ≤ B * (E.rho w (pr x) / r) := by
  have := E.rim_neBot w hr hr1
  obtain ⟨g,hg,e⟩ := hf.divide_sigma (by simpa) h0
  let v y := w.v (g y) / E.weight w (d-1) z y
  have m y (hy : E.rho w (pr y) < r) :
      w.v (f y) / E.weight w d z y = E.rho w (pr y) * v y := by
    have a := E.weight_sub w d 1 z 0 y
    rw [sub_zero,weight_zero,Int.cast_one,one_mul] at a
    rw [e y hy,map_mul,metric]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := E.delta w (DFunLike.coe pr y)
     let q3 := Real.exp (E.logN w (DFunLike.coe pr y))
     let q4 := DFunLike.coe (World.v w) (g y)
     let q5 := weight E w d z y
     let q6 := Model.rho E.toModel w (DFunLike.coe pr y)
     let q7 := Real.log q2
     let q8 := Tropic.Op.add Mist.kit q7 (Real.log q3)
     let q9 := Tropic.Op.mul Mist.kit q2 q3
     let q10 := Real.log q9
     let q11 := Tropic.Op.sub Mist.kit q8 q10
     let q12 := Real.log q4
     let q13 := Tropic.Op.add Mist.kit q10 q12
     let q14 := Tropic.Op.mul Mist.kit q9 q4
     let q15 := Real.log q14
     let q16 := Tropic.Op.sub Mist.kit q13 q15
     let q17 := Tropic.Op.inv Mist.kit q5
     let q18 := Tropic.Op.add Mist.kit q15 (Real.log q17)
     let q19 := Tropic.Op.div Mist.kit q14 q5
     let q20 := Real.log q19
     let q21 := Tropic.Op.sub Mist.kit q18 q20
     let q22 := weight E w (d - 1) z y
     let q23 := Tropic.Op.inv Mist.kit q22
     let q24 := Tropic.Op.add Mist.kit q12 (Real.log q23)
     let q25 := Tropic.Op.div Mist.kit q4 q22
     let q26 := Real.log q25
     let q27 := Tropic.Op.sub Mist.kit q24 q26
     let q28 := Real.log q6
     let q29 := Tropic.Op.add Mist.kit q28 q26
     let q30 := Tropic.Op.mul Mist.kit q6 q25
     let q31 := Real.log q30
     let q32 := Tropic.Op.sub Mist.kit q29 q31
     let q33 := Tropic.Op.sub Mist.kit q20 q31
     let q34 := slack E w
     let q35 := Tropic.Step.one Mist.kit
     let q36 := Tropic.Op.inv Mist.kit q3
     let q37 := Tropic.Op.div Mist.kit q5 q3
     let q38 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q36)) (Real.log q37)
     let q39 := Tropic.Op.add Mist.kit (Real.log q34) q7
     let q40 := Tropic.Op.mul Mist.kit q34 q2
     let q41 := Real.log q40
     let q42 := Tropic.Op.sub Mist.kit q39 q41
     let q43 := Tropic.Op.add Mist.kit (Real.log q34) q28
     let q44 := Tropic.Op.mul Mist.kit q34 q6
     let q45 := Real.log q44
     let q46 := Tropic.Op.sub Mist.kit q43 q45
     let q47 : (Tropic.Basis Mist.kit) := { base := 73, env := Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q7) fun h => Real.log q3)
                                              (Tropic.fork Mist.kit 2 (fun h => q8) fun h => q11)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q10) fun h => q12) (Tropic.fork Mist.kit 6 (fun h => q13) (Tropic.fork Mist.kit 7
                                              (fun h => q16) fun h => q15)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Real.log q17) fun h => Real.log q5) (Tropic.fork Mist.kit 11 (fun h =>
                                              Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 12 (fun h => q18) fun h => q21))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => q20) fun h => Real.log q23)
                                              (Tropic.fork Mist.kit 16 (fun h => Real.log q22) (Tropic.fork Mist.kit 17 (fun h => q24) fun h => q27))))) (Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 20
       (Tropic.fork Mist.kit 19 (fun h => q26) fun h => q28) (Tropic.fork Mist.kit 21 (fun h => q29) (Tropic.fork Mist.kit 22 (fun h => q32) fun h => q31))) (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q33) fun h =>
       Real.log q34) (Tropic.fork Mist.kit 26 (fun h => Real.log q35) (Tropic.fork Mist.kit 27 (fun h => Real.log q36) fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q36))))) (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 30
       (Tropic.fork Mist.kit 29 (fun h => q38) fun h => Real.log q37) (Tropic.fork Mist.kit 31 (fun h => q39) (Tropic.fork Mist.kit 32 (fun h => q42) fun h => q41))) (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 34 (fun h =>
       Tropic.Op.sub Mist.kit q28 q41) fun h => q43) (Tropic.fork Mist.kit 36 (fun h => q46) (Tropic.fork Mist.kit 37 (fun h => q45) fun h => Tropic.Op.sub Mist.kit q7 q45))))) }
     have q48 := Tropic.spot_intro Mist.kit q47 1 (Real.log q3) 73 rfl rfl
     have q49 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q47 0 q7 73 rfl rfl) _ _ q48 _ _ (Tropic.spot_intro Mist.kit q47 2 q8 73 rfl rfl) (@Eq.refl ℝ q8)
     have q50 := Tropic.Lin.radd Mist.kit q47 q11 (Tropic.Pack.spot (Nat.pow 73 3)) (Tropic.spot_intro Mist.kit q47 3 q11 73 rfl rfl) q10 (Tropic.Pack.spot (Nat.pow 73 4)) (Tropic.spot_intro Mist.kit q47 4 q10 73 rfl rfl) q8
       (Tropic.Pack.spot (Nat.pow 73 2)) (Tropic.spot_intro Mist.kit q47 2 q8 73 rfl rfl) (Tropic.Op.subRow Mist.kit q8 q10)
     have q51 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q49) _ q50
     have q52 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q47 4 q10 73 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q47 5 q12 73 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q47 6 q13 73 rfl rfl) rfl
     have q53 := Tropic.Lin.radd Mist.kit q47 q16 (Tropic.Pack.spot (Nat.pow 73 7)) (Tropic.spot_intro Mist.kit q47 7 q16 73 rfl rfl) q15 (Tropic.Pack.spot (Nat.pow 73 8)) (Tropic.spot_intro Mist.kit q47 8 q15 73 rfl rfl) q13
       (Tropic.Pack.spot (Nat.pow 73 6)) (Tropic.spot_intro Mist.kit q47 6 q13 73 rfl rfl) (Tropic.Op.subRow Mist.kit q13 q15)
     have q54 := Tropic.spot_intro Mist.kit q47 9 (Real.log q17) 73 rfl rfl
     have q55 := Tropic.spot_intro Mist.kit q47 10 (Real.log q5) 73 rfl rfl
     have q56 := Tropic.spot_intro Mist.kit q47 11 (Tropic.Step.zero Mist.kit) 73 rfl rfl
     have q57 := Tropic.Lin.radd _ _ _ _ q54 _ _ q55 _ _ q56 (Mist.Rule.log_inv q5)
     have q58 := Tropic.Lin.rzPlus Mist.kit q47 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 7)) (Tropic.Pack.spot (Nat.pow 73 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 6)))) q53 (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 9)) (Tropic.Pack.spot (Nat.pow 73 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 11)))) q57
     have q59 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q52) _ q58
     have q60 := Tropic.Lin.radd Mist.kit q47 q21 (Tropic.Pack.spot (Nat.pow 73 13)) (Tropic.spot_intro Mist.kit q47 13 q21 73 rfl rfl) q20 (Tropic.Pack.spot (Nat.pow 73 14)) (Tropic.spot_intro Mist.kit q47 14 q20 73 rfl rfl) q18
       (Tropic.Pack.spot (Nat.pow 73 12)) (Tropic.spot_intro Mist.kit q47 12 q18 73 rfl rfl) (Tropic.Op.subRow Mist.kit q18 q20)
     have q61 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q47 8 q15 73 rfl rfl) _ _ q54 _ _ (Tropic.spot_intro Mist.kit q47 12 q18 73 rfl rfl) rfl
     have q62 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q61) _ q60
     have q63 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q47 5 q12 73 rfl rfl) _ _ (@Tropic.spot_intro _ q47 15 _ 73 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q47 17 q24 73 rfl rfl) rfl
     have q64 := Tropic.Lin.radd Mist.kit q47 q27 (Tropic.Pack.spot (Nat.pow 73 18)) (Tropic.spot_intro Mist.kit q47 18 q27 73 rfl rfl) q26 (Tropic.Pack.spot (Nat.pow 73 19)) (Tropic.spot_intro Mist.kit q47 19 q26 73 rfl rfl) q24
       (Tropic.Pack.spot (Nat.pow 73 17)) (Tropic.spot_intro Mist.kit q47 17 q24 73 rfl rfl) (Tropic.Op.subRow Mist.kit q24 q26)
     have q65 := Tropic.Lin.rzNeg Mist.kit q47 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 18)) (Tropic.Pack.spot (Nat.pow 73 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 17)))) q64
     have q66 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q47 _ (@Tropic.Lin.radd _ q47 _ _ (@Tropic.spot_intro _ q47 15 _ 73 rfl rfl) _ _ (@Tropic.spot_intro _ q47 16 _ 73 rfl rfl) _ _ q56 (@Mist.Rule.log_inv q22))) _
       (Tropic.Lin.rzPlus _ _ _ q63 _ q65)
     have q67 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q51 _ q59) _ (Tropic.Lin.rzPlus _ _ _ q62 _ q66)
     have q68 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q47 20 q28 73 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q47 19 q26 73 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q47 21 q29 73 rfl rfl) rfl
     have q69 := Tropic.Lin.radd Mist.kit q47 q32 (Tropic.Pack.spot (Nat.pow 73 22)) (Tropic.spot_intro Mist.kit q47 22 q32 73 rfl rfl) q31 (Tropic.Pack.spot (Nat.pow 73 23)) (Tropic.spot_intro Mist.kit q47 23 q31 73 rfl rfl) q29
       (Tropic.Pack.spot (Nat.pow 73 21)) (Tropic.spot_intro Mist.kit q47 21 q29 73 rfl rfl) (Tropic.Op.subRow Mist.kit q29 q31)
     have q70 := Tropic.Lin.rzNeg Mist.kit q47 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 22)) (Tropic.Pack.spot (Nat.pow 73 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 21)))) q69
     have q71 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q47 24 q33 73 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q47 23 q31 73 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q47 14 q20 73 rfl rfl) (Tropic.Op.subRow Mist.kit q20 q31)
     have q72 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q47 _ (@Tropic.Lin.req _ q47 _ _ (@Tropic.spot_intro _ q47 25 _ 73 rfl rfl) _ _ (@Tropic.spot_intro _ q47 26 _ 73 rfl rfl) (@Mist.Rule.eq_log q34 q35 good))) _
       (@Tropic.Lin.radd _ q47 _ _ (@Tropic.spot_intro _ q47 27 _ 73 rfl rfl) _ _ q48 _ _ q56 (@Mist.Rule.log_inv q3))
     have q73 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q68 _ q70) _ (Tropic.Lin.rzPlus _ _ _ q71 _ q72)
     have q74 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q47 _ (@Tropic.Lin.radd _ q47 _ _ q55 _ _ (@Tropic.spot_intro _ q47 27 _ 73 rfl rfl) _ _ (@Tropic.spot_intro _ q47 28 _ 73 rfl rfl) rfl)) _ (@Tropic.Lin.rzPlus _ q47 _
       (@Tropic.Lin.radd _ q47 q38 _ (@Tropic.spot_intro _ q47 29 q38 73 rfl rfl) _ _ (@Tropic.spot_intro _ q47 30 _ 73 rfl rfl) _ _ (@Tropic.spot_intro _ q47 28 _ 73 rfl rfl) (@Tropic.Op.subRow _ _ _)) _ (@Tropic.Lin.req _ q47 _ _
       (@Tropic.spot_intro _ q47 16 _ 73 rfl rfl) _ _ (@Tropic.spot_intro _ q47 30 _ 73 rfl rfl) (@Mist.Rule.eq_log q22 q37 a)))
     have q75 := Tropic.spot_intro Mist.kit q47 25 (Real.log q34) 73 rfl rfl
     have q76 := Tropic.Lin.radd _ _ _ _ q75 _ _ (Tropic.spot_intro Mist.kit q47 0 q7 73 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q47 31 q39 73 rfl rfl) rfl
     have q77 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q47 32 q42 73 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q47 33 q41 73 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q47 31 q39 73 rfl rfl) (Tropic.Op.subRow Mist.kit q39 q41)
     have q78 := Tropic.spot_intro Mist.kit q47 34 (Tropic.Op.sub Mist.kit q28 q41) 73 rfl rfl
     have q79 := Tropic.Lin.radd _ _ _ _ q78 _ _ (Tropic.spot_intro Mist.kit q47 33 q41 73 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q47 20 q28 73 rfl rfl) (Tropic.Op.subRow Mist.kit q28 q41)
     have q80 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q77) _ q79
     have q81 := Tropic.Lin.rzPlus _ _ _ q74 _ (Tropic.Lin.rzPlus _ _ _ q76 _ q80)
     have q82 := Tropic.Lin.rzPlus _ _ _ q67 _ (Tropic.Lin.rzPlus _ _ _ q73 _ q81)
     have q83 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
     have q84 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q33 _ q82) (Tropic.Pack.spot (Nat.pow 73 11)) (Tropic.Lin.ofGood _ _ _ q33 _ _ _ q56 q83)
     let q87 := Tropic.Op.sub Mist.kit q19 q30
     have q89 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q47 _ q49 _ (@Tropic.Lin.rzNeg _ q47 _ q50)) _ (@Tropic.Lin.rzPlus _ q47 _ q52 _ (@Tropic.Lin.rzPlus _ q47 _ (@Tropic.Lin.rzNeg _ q47 _ q53) _ (@Tropic.Lin.rzNeg _ q47 _ q57)))
     have q90 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q47 _ q61 _ (@Tropic.Lin.rzNeg _ q47 _ q60)) _ (@Tropic.Lin.rzPlus _ q47 _ (@Tropic.Lin.radd _ q47 _ _ (@Tropic.spot_intro _ q47 15 _ 73 rfl rfl) _ _
       (@Tropic.spot_intro _ q47 16 _ 73 rfl rfl) _ _ q56 (@Mist.Rule.log_inv q22)) _ (@Tropic.Lin.rzPlus _ q47 _ (@Tropic.Lin.rzNeg _ q47 _ q63) _ q64))
     have q91 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q47 _ (@Tropic.Lin.req _ q47 _ _ q75 _ _ (@Tropic.spot_intro _ q47 26 _ 73 rfl rfl) (@Mist.Rule.eq_log q34 q35 good))) _ (@Tropic.Lin.rzNeg _ q47 _ (@Tropic.Lin.radd _ q47 _ _
       (@Tropic.spot_intro _ q47 27 _ 73 rfl rfl) _ _ q48 _ _ q56 (@Mist.Rule.log_inv q3)))
     have q92 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q47 _ q71) _ q91
     have q93 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q47 _ (@Tropic.Lin.rzNeg _ q47 _ q68) _ q69) _ q92
     have q94 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q47 _ (@Tropic.Lin.radd _ q47 q38 _ (@Tropic.spot_intro _ q47 29 q38 73 rfl rfl) _ _ (@Tropic.spot_intro _ q47 30 _ 73 rfl rfl) _ _ (@Tropic.spot_intro _ q47 28 _ 73 rfl rfl)
       (@Tropic.Op.subRow _ _ _))) _ (@Tropic.Lin.rzNeg _ q47 _ (@Tropic.Lin.req _ q47 _ _ (@Tropic.spot_intro _ q47 16 _ 73 rfl rfl) _ _ (@Tropic.spot_intro _ q47 30 _ 73 rfl rfl) (@Mist.Rule.eq_log q22 q37 a)))
     have q95 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q47 _ _ q55 _ _ (@Tropic.spot_intro _ q47 27 _ 73 rfl rfl) _ _ (@Tropic.spot_intro _ q47 28 _ 73 rfl rfl) rfl) _ q94
     have q96 := Tropic.Lin.radd _ _ _ _ q75 _ _ (Tropic.spot_intro Mist.kit q47 20 q28 73 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q47 35 q43 73 rfl rfl) rfl
     have q97 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q47 36 q46 73 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q47 37 q45 73 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q47 35 q43 73 rfl rfl) (Tropic.Op.subRow Mist.kit q43 q45)
     have q98 := Tropic.spot_intro Mist.kit q47 38 (Tropic.Op.sub Mist.kit q7 q45) 73 rfl rfl
     have q99 := Tropic.Lin.radd _ _ _ _ q98 _ _ (Tropic.spot_intro Mist.kit q47 37 q45 73 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q47 0 q7 73 rfl rfl) (Tropic.Op.subRow Mist.kit q7 q45)
     have q100 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q97) _ q99
     have q101 := Tropic.Lin.rzPlus _ _ _ q95 _ (Tropic.Lin.rzPlus _ _ _ q96 _ q100)
     have q102 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q89 _ q90) _ (Tropic.Lin.rzPlus _ _ _ q93 _ q101)
     have q103 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
     have q104 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q33 _ q102) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 11))) (Tropic.Lin.ofGood _ _ _ q33 _ _ _ q56 q103)
     have q107 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q22
     have q108 := Tropic.Step.inv_good Mist.kit q22 q23 rfl true true
     have q110 := fun (q106 : ¬Tropic.Good Mist.kit true false q23) => @Iff.mp (0 < q22) (¬Tropic.Good Mist.kit true true q22) q107 (weight_pos E w (d - 1) z y) (Iff.mp q108 (Tropic.Step.sign_cover _ _ q106))
     have q111 := Tropic.Step.prod_sign _ q4 _ q25 (Tropic.Op.divRow Mist.kit q4 q22) false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Classical.byContradiction q110)
     have q112 := And.left (Model.rho_basic E.toModel w (DFunLike.coe pr y))
     have q113 := Tropic.Step.prod_sign Mist.kit q6 q25 q30 (@Eq.refl ℝ q30) false false q112 q111
     have q116 := fun (q114 : ¬Tropic.Good Mist.kit true false q35) => Mist.Rule.bridge_np q6 q35 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q6 q35) (@And.left _ _ (@And.right _ _ (Model.rho_basic E.toModel w (DFunLike.coe pr y))))) q114 q112
     have q117 := @Iff.mpr (Tropic.Good Mist.kit true false q34) (Tropic.Good Mist.kit true false q35) (Mist.Rule.eq_sign _ q35 false good) (Classical.byContradiction q116)
     have q123 := Tropic.Step.inv_good Mist.kit q5 q17 rfl true false
     have q125 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q5
     have q126 := Tropic.Step.inv_good Mist.kit q5 q17 rfl true true
     have q128 := fun (q124 : ¬Tropic.Good Mist.kit true false q17) => @Iff.mp (0 < q5) (¬Tropic.Good Mist.kit true true q5) q125 (weight_pos E w d z y) (Iff.mp q126 (Tropic.Step.sign_cover _ _ q124))
     have q129 := Tropic.Step.inv_good Mist.kit q3 q36 rfl true true
     have q134 := fun (q122 : ¬Tropic.Good Mist.kit true false q3) => have q130 := (@Iff.mpr (Tropic.Good Mist.kit true true q36) (Tropic.Good Mist.kit true true q3) q129 (Tropic.Step.sign_cover _ _ q122) :);
       have q131 := (Tropic.Step.prod_sign _ _ _ q37 (Tropic.Op.divRow Mist.kit q5 q3) _ _ (Iff.mp q123 (Classical.byContradiction q128)) q130 :); have q132 := (@Iff.mpr (Tropic.Good Mist.kit true true q22)
       (Tropic.Good Mist.kit true true q37) (Mist.Rule.eq_sign _ _ true a) q131 :); (@Iff.mp (0 < q22) (¬Tropic.Good Mist.kit true true q22) q107 (weight_pos E w (d - 1) z y) q132 :)
     have q136 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (g y)
     have q141 := Tropic.Step.inv_good Mist.kit q3 q36 rfl false false
     have q146 := fun (q140 : Tropic.Good Mist.kit false false q3) => have q142 := (@Iff.mpr (Tropic.Good Mist.kit false false q36) (Tropic.Good Mist.kit false false q3) q141 q140 :); have q143 := (Tropic.Step.prod_right _ q5 _ q37
       (Tropic.Op.divRow Mist.kit q5 q3) q142 :); have q144 := (@Iff.mpr (Tropic.Good Mist.kit true true q22) (Tropic.Good Mist.kit true true q37) (Mist.Rule.eq_sign _ _ true a) (Tropic.Step.of_zero Mist.kit q37 true q143) :);
       (@Iff.mp (0 < q22) (¬Tropic.Good Mist.kit true true q22) q107 (weight_pos E w (d - 1) z y) q144 :)
     have q166 := fun (q162 : Tropic.Good Mist.kit false false q17) => have q163 := (Tropic.Step.prod_left Mist.kit q5 q36 q37 (Tropic.Op.divRow Mist.kit q5 q3) (@Iff.mp _ _ (@Tropic.Step.inv_good _ q5 q17 rfl _ _) q162) :);
       have q164 := (@Iff.mpr (Tropic.Good Mist.kit true true q22) (Tropic.Good Mist.kit true true q37) (Mist.Rule.eq_sign _ _ true a) (Tropic.Step.of_zero _ _ true q163) :);
       (@Iff.mp (0 < q22) (¬Tropic.Good Mist.kit true true q22) q107 (weight_pos E w (d - 1) z y) q164 :)
     have q174 := fun (q172 : Tropic.Good Mist.kit false false q23) => @Iff.mp (0 < q22) (¬Tropic.Good Mist.kit true true q22) q107 (weight_pos E w (d - 1) z y) (@Iff.mp _ _ q108 (@Tropic.Step.of_zero _ q23 _ q172))
     have q188 := Tropic.spot_intro Mist.kit q47 26 (Real.log q35) 73 rfl rfl
     have q189 := Tropic.Step.of_zero Mist.kit (Real.log q35) true Real.log_one
     have q195 := fun (q192 : Tropic.Good Mist.kit false false q37) => have q193 := (@Iff.mpr (Tropic.Good Mist.kit true true q22) (Tropic.Good Mist.kit true true q37) (Mist.Rule.eq_sign _ _ true a) (Tropic.Step.of_zero _ _ true q192) :);
       (@Iff.mp (0 < q22) (¬Tropic.Good Mist.kit true true q22) q107 (weight_pos E w (d - 1) z y) q193 :)
     have q196 := Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q5 q3) q195
     have q197 := Tropic.Lin.ofGood _ _ _ q33 _ _ _ (Tropic.spot_intro Mist.kit q47 29 q38 73 rfl rfl) (Tropic.Step.of_zero Mist.kit q38 false q196)
     have q200 := fun (q198 : Tropic.Good Mist.kit false false q34) => have q199 := (@Iff.mp (Tropic.Good Mist.kit true true q34) (Tropic.Good Mist.kit true true q35) (Mist.Rule.eq_sign _ q35 true good)
       (Tropic.Step.of_zero Mist.kit q34 true q198) :); (Tropic.Step.pos_one _ q199 :)
     have q217 := fun (q88 : ¬Tropic.Good Mist.kit true true q87) => have q139 := (fun (q105 : Tropic.Good Mist.kit false false q2) => have q118 := (Tropic.Step.prod_right Mist.kit q34 q2 q40 rfl q105 :);
       have q119 := (Mist.Rule.bridge_nn q6 q40 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q6 q40) (@And.right _ _ (@delta_compare E w _))) (Tropic.Step.of_zero _ _ true q118) :); have q120 := (Tropic.Step.prod_sign Mist.kit q34 q6 q44
       (@Eq.refl ℝ q44) false true q117 q119 :); have q121 := (Mist.Rule.bridge_nn q2 q44 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q44) (@And.left _ _ (@delta_compare E w _))) q120 :); have q135 := (Tropic.Step.prod_sign Mist.kit q2 q3 q9
       (@Eq.refl ℝ q9) true false q121 (Classical.byContradiction q134) :); have q137 := (Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ q14) true false q135 (And.left q136) :); have q138 := (Tropic.Step.prod_sign _ _ _ _
       (Tropic.Op.divRow Mist.kit q14 q5) true _ q137 (Classical.byContradiction q128) :); (Mist.Rule.bridge_pn q19 q30 false q88 q113 q138 :) :); have q147 := (Tropic.Step.prod_nz Mist.kit q2 q3 q9 rfl q139 q146 :);
       have q148 := (Tropic.Step.of_zero Mist.kit q11 false (Mist.Rule.log_mul _ _ _ rfl q147) :); have q149 := (Tropic.Lin.ofGood _ _ _ q33 _ _ _ (Tropic.spot_intro Mist.kit q47 3 q11 73 rfl rfl) q148 :); have q155 := (fun
       (q151 : ¬Tropic.Good Mist.kit true false q2) => have q152 := (Tropic.Step.prod_sign _ q2 _ q9 rfl true _ (Tropic.Step.sign_cover _ _ q151) (Classical.byContradiction q134) :);
       have q153 := (Tropic.Step.prod_sign _ _ _ _ rfl true false q152 (And.left q136) :); have q154 := (Tropic.Step.prod_sign _ _ _ _ (Tropic.Op.divRow Mist.kit q14 q5) true _ q153 (Classical.byContradiction q128) :);
       (Mist.Rule.bridge_pn q19 q30 false q88 q113 q154 :) :); have q156 := (Tropic.Step.prod_sign _ _ _ q9 rfl _ _ (Classical.byContradiction q155) (Classical.byContradiction q134) :); have q159 := (fun
       (q150 : Tropic.Good Mist.kit false false q4) => have q157 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q156 (Tropic.Step.of_zero Mist.kit q4 true q150) :); have q158 := (Tropic.Step.prod_sign _ _ _ _
       (Tropic.Op.divRow Mist.kit q14 q5) true _ q157 (Classical.byContradiction q128) :); (Mist.Rule.bridge_pn q19 q30 false q88 q113 q158 :) :); have q160 := (Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz _ _ _ _ rfl q147 q159) :);
       have q161 := (Tropic.Lin.ofGood _ _ _ q33 _ _ _ (Tropic.spot_intro Mist.kit q47 7 q16 73 rfl rfl) (Tropic.Step.of_zero Mist.kit q16 false q160) :); have q167 := (Tropic.Step.prod_nz _ _ _ _ (Tropic.Op.divRow Mist.kit q14 q5)
       (Tropic.Step.prod_nz _ _ _ _ rfl q147 q159) q166 :); have q168 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q14 q5) q167 :); have q169 := (Tropic.Lin.ofGood _ _ _ q33 _ _ _ (Tropic.spot_intro Mist.kit q47 13 q21 73 rfl rfl)
       (Tropic.Step.of_zero Mist.kit q21 false q168) :); have q170 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 73 7)) q161 (Tropic.Pack.spot (Nat.pow 73 13)) q169 :); have q171 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 73 3)) q149 _ q170 :); have q175 := (Tropic.Step.prod_nz Mist.kit q4 q23 q25 (Tropic.Op.divRow Mist.kit q4 q22) q159 q174 :); have q176 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q4 q22) q175 :);
       have q177 := (Tropic.Lin.ofGood _ _ _ q33 _ _ _ (Tropic.spot_intro Mist.kit q47 18 q27 73 rfl rfl) (Tropic.Step.of_zero Mist.kit q27 true q176) :); have q184 := (fun (q178 : Tropic.Good Mist.kit false false q6) =>
       have q179 := (Tropic.Step.prod_sign _ _ _ q44 rfl _ _ q117 (Tropic.Step.of_zero Mist.kit q6 true q178) :); have q180 := (Mist.Rule.bridge_nn q2 q44 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q44) (@And.left _ _
       (@delta_compare E w _))) q179 :); have q181 := (Tropic.Step.prod_sign Mist.kit q2 q3 q9 (@Eq.refl ℝ q9) true false q180 (Classical.byContradiction q134) :); have q182 := (Tropic.Step.prod_sign _ _ _ _ rfl true false q181
       (And.left q136) :); have q183 := (Tropic.Step.prod_sign _ _ _ _ (Tropic.Op.divRow Mist.kit q14 q5) true _ q182 (Classical.byContradiction q128) :); (Mist.Rule.bridge_pn q19 q30 false q88 q113 q183 :) :);
       have q185 := (Tropic.Step.prod_nz Mist.kit q6 q25 q30 (@Eq.refl ℝ q30) q184 q175 :); have q186 := (Tropic.Step.of_zero Mist.kit q32 true (Mist.Rule.log_mul _ _ _ rfl q185) :); have q187 := (Tropic.Lin.ofGood _ _ _ q33 _ _ _
       (Tropic.spot_intro Mist.kit q47 22 q32 73 rfl rfl) q186 :); have q190 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 22))) q187 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 26)))
       (Tropic.Lin.ofGood _ _ _ q33 _ _ _ q188 q189) :); have q191 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 18))) q177 _ q190 :); have q201 := (Tropic.Step.prod_nz Mist.kit q34 q6 q44 rfl q200 q184 :);
       have q202 := (Tropic.Step.of_zero Mist.kit q46 false (Mist.Rule.log_mul _ _ _ rfl q201) :); have q203 := (Tropic.Lin.ofGood _ _ _ q33 _ _ _ (Tropic.spot_intro Mist.kit q47 36 q46 73 rfl rfl) q202 :); have q208 := (fun
       (q204 : Tropic.Good Mist.kit true true q2) => have q205 := (Tropic.Step.prod_sign _ _ _ q9 rfl _ _ q204 (Classical.byContradiction q134) :); have q206 := (Tropic.Step.prod_sign _ _ _ _ rfl true false q205 (And.left q136) :);
       have q207 := (Tropic.Step.prod_sign _ _ _ _ (Tropic.Op.divRow Mist.kit q14 q5) true _ q206 (Classical.byContradiction q128) :); (Mist.Rule.bridge_pn q19 q30 false q88 q113 q207 :) :); have q209 := (Mist.Rule.bridge_lr q2 q44 false
       (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q44) (@And.left _ _ (@delta_compare E w _))) q208 :); have q210 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 73 36)) q203 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 38)))
       (Tropic.Lin.ofGood _ _ true q33 true _ _ q98 q209) :); have q211 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 73 29)) q197 _ q210 :); have q212 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q104 _ q171) _
       (Tropic.Lin.plus _ _ _ _ _ q191 _ q211) :); have q215 := (fun (q213 : Tropic.Good Mist.kit true true q30) => Tropic.Step.prod_nz Mist.kit q6 q25 q30 (@Eq.refl ℝ q30) q184 q175 (Tropic.Step.sign_zero _ _ q113 q213) :);
       (Tropic.Lin.finish Mist.kit q47 true q33 true (Tropic.Pack.spot (Nat.pow 73 24)) (Tropic.spot_intro Mist.kit q47 24 q33 73 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 0)) (Tropic.Pack.spot (Nat.pow 73 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 3)) (Tropic.Pack.spot (Nat.pow 73 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 4))
          (Tropic.Pack.spot (Nat.pow 73 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 7)) (Tropic.Pack.spot (Nat.pow 73 8)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 9)) (Tropic.Pack.spot (Nat.pow 73 10))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 73 11)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 8)) (Tropic.Pack.spot (Nat.pow 73 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 12))))
          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 13)) (Tropic.Pack.spot (Nat.pow 73 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 15)) (Tropic.Pack.spot (Nat.pow 73 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 73 5)) (Tropic.Pack.spot (Nat.pow 73 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 18)) (Tropic.Pack.spot
          (Nat.pow 73 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 17)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 20))
          (Tropic.Pack.spot (Nat.pow 73 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 22)) (Tropic.Pack.spot (Nat.pow 73 23))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 73 21))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 24)) (Tropic.Pack.spot (Nat.pow 73 23))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 73 14))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 25)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 26))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 73 27)) (Tropic.Pack.spot (Nat.pow 73 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 11)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 73 10)) (Tropic.Pack.spot (Nat.pow 73 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 28)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 29))
          (Tropic.Pack.spot (Nat.pow 73 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 28))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 30)))))))
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 25)) (Tropic.Pack.spot (Nat.pow 73 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 35)))) (Tropic.Pack.plus (Tropic.Pack.swap
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 36)) (Tropic.Pack.spot (Nat.pow 73 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 35))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 73 38)) (Tropic.Pack.spot (Nat.pow 73 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 0))))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 11)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 3))
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 7)) (Tropic.Pack.spot (Nat.pow 73 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 18))) (Tropic.Pack.plus (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 73 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 26))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 29)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 36)) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 73 38))))))) q212 0 (@Tropic.checked _ q47 _ 73 rfl rfl) (Mist.Rule.bridge_s q19 q30 false q88 q215) :)
     have q282 := fun (q280 : ¬Tropic.Good Mist.kit true false q40) => Mist.Rule.bridge_np q6 q40 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q6 q40) (@And.right _ _ (@delta_compare E w _))) q280 q112
     have q306 := Tropic.Lin.ofGood Mist.kit q47 true q33 true q38 (Tropic.Pack.spot (Nat.pow 73 29)) (Tropic.spot_intro Mist.kit q47 29 q38 73 rfl rfl) (Tropic.Step.of_zero Mist.kit q38 true q196)
     have q325 := fun (q1 : ¬q2 * q3 * q4 / q5 = q6 * v y) => have q220 := (fun (q86 : Tropic.Good Mist.kit true false q87) => have q218 := (Tropic.Step.sign_zero _ _ q86 (Classical.byContradiction q217) :); have q219 := (@Iff.mpr _
       (Tropic.Good Mist.kit false false q87) (Tropic.Op.eqSub Mist.kit q19 q30) q218 :); (q1 q219 :) :); have q235 := (fun (q85 : Tropic.Good Mist.kit false false q9) => have q226 := (Tropic.Step.prod_left _ _ _ _ (@Eq.refl ℝ q14) q85 :);
       have q227 := (Tropic.Step.prod_sign _ _ _ _ (Tropic.Op.divRow Mist.kit q14 q5) _ _ (Tropic.Step.of_zero _ _ false q226) (Classical.byContradiction q128) :); have q228 := (fun (q223 : Tropic.Good Mist.kit false false q4) =>
       have q224 := (Tropic.Step.prod_sign _ _ _ q25 (Tropic.Op.divRow Mist.kit q4 q22) _ _ (Tropic.Step.of_zero Mist.kit q4 true q223) (Classical.byContradiction q110) :); have q225 := (Tropic.Step.prod_sign Mist.kit q6 q25 q30
       (@Eq.refl ℝ q30) false true q112 q224 :); (Mist.Rule.bridge_pn q19 q30 true q220 q225 q227 :) :); have q229 := (fun (q222 : ¬Tropic.Good Mist.kit false false q9) => Tropic.Step.prod_nz _ _ _ _ rfl q222 q228 q226 :); have q231 := (fun
       (q221 : ¬Tropic.Good Mist.kit false false q2) => Tropic.Step.prod_nz Mist.kit q2 q3 q9 (@Eq.refl ℝ q9) q221 q146 (Classical.byContradiction q229) :); have q232 := (Tropic.Step.prod_right Mist.kit q34 q2 q40 rfl
       (Classical.byContradiction q231) :); have q233 := (Mist.Rule.bridge_nn q6 q40 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q6 q40) (@And.right _ _ (@delta_compare E w _))) (Tropic.Step.of_zero _ _ true q232) :);
       have q234 := (Tropic.Step.prod_sign Mist.kit q6 q25 q30 (@Eq.refl ℝ q30) true false q233 q111 :); (Mist.Rule.bridge_pn q19 q30 true q220 q234 q227 :) :); have q236 := (Tropic.Step.of_zero Mist.kit q11 true
       (Mist.Rule.log_mul _ _ _ rfl q235) :); have q237 := (Tropic.Lin.ofGood _ _ _ q33 _ _ _ (Tropic.spot_intro Mist.kit q47 3 q11 73 rfl rfl) q236 :); have q252 := (fun (q238 : Tropic.Good Mist.kit false false q14) =>
       have q244 := (Tropic.Step.prod_sign _ _ _ _ (Tropic.Op.divRow Mist.kit q14 q5) _ _ (Tropic.Step.of_zero _ _ false q238) (Classical.byContradiction q128) :); have q245 := (fun (q241 : Tropic.Good Mist.kit false false q4) =>
       have q242 := (Tropic.Step.prod_sign _ _ _ q25 (Tropic.Op.divRow Mist.kit q4 q22) _ _ (Tropic.Step.of_zero Mist.kit q4 true q241) (Classical.byContradiction q110) :); have q243 := (Tropic.Step.prod_sign Mist.kit q6 q25 q30
       (@Eq.refl ℝ q30) false true q112 q242 :); (Mist.Rule.bridge_pn q19 q30 true q220 q243 q244 :) :); have q246 := (fun (q240 : ¬Tropic.Good Mist.kit false false q9) => Tropic.Step.prod_nz _ _ _ _ rfl q240 q245 q238 :); have q248 := (fun
       (q239 : ¬Tropic.Good Mist.kit false false q2) => Tropic.Step.prod_nz Mist.kit q2 q3 q9 (@Eq.refl ℝ q9) q239 q146 (Classical.byContradiction q246) :); have q249 := (Tropic.Step.prod_right Mist.kit q34 q2 q40 rfl
       (Classical.byContradiction q248) :); have q250 := (Mist.Rule.bridge_nn q6 q40 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q6 q40) (@And.right _ _ (@delta_compare E w _))) (Tropic.Step.of_zero _ _ true q249) :);
       have q251 := (Tropic.Step.prod_sign Mist.kit q6 q25 q30 (@Eq.refl ℝ q30) true false q250 q111 :); (Mist.Rule.bridge_pn q19 q30 true q220 q251 q244 :) :); have q253 := (Tropic.Step.of_zero Mist.kit q16 true
       (Mist.Rule.log_mul _ _ _ rfl q252) :); have q254 := (Tropic.Lin.ofGood _ _ _ q33 _ _ _ (Tropic.spot_intro Mist.kit q47 7 q16 73 rfl rfl) q253 :); have q255 := (Tropic.Step.prod_nz _ _ _ _
       (Tropic.Op.divRow Mist.kit q14 q5) q252 q166 :); have q256 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q14 q5) q255 :); have q257 := (Tropic.Lin.ofGood _ _ _ q33 _ _ _ (Tropic.spot_intro Mist.kit q47 13 q21 73 rfl rfl)
       (Tropic.Step.of_zero Mist.kit q21 true q256) :); have q258 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 7))) q254 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 13))) q257 :);
       have q259 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 3))) q237 _ q258 :); have q279 := (fun (q264 : Tropic.Good Mist.kit false false q2) => have q270 := (Tropic.Step.prod_left _ _ _ _ (@Eq.refl ℝ q14)
       (Tropic.Step.prod_left Mist.kit q2 q3 q9 rfl q264) :); have q271 := (Tropic.Step.prod_sign _ _ _ _ (Tropic.Op.divRow Mist.kit q14 q5) _ _ (Tropic.Step.of_zero _ _ false q270) (Classical.byContradiction q128) :); have q272 := (fun
       (q267 : Tropic.Good Mist.kit false false q4) => have q268 := (Tropic.Step.prod_sign _ _ _ q25 (Tropic.Op.divRow Mist.kit q4 q22) _ _ (Tropic.Step.of_zero Mist.kit q4 true q267) (Classical.byContradiction q110) :);
       have q269 := (Tropic.Step.prod_sign Mist.kit q6 q25 q30 (@Eq.refl ℝ q30) false true q112 q268 :); (Mist.Rule.bridge_pn q19 q30 true q220 q269 q271 :) :); have q273 := (fun (q266 : ¬Tropic.Good Mist.kit false false q9) =>
       Tropic.Step.prod_nz _ _ _ _ rfl q266 q272 q270 :); have q275 := (fun (q265 : ¬Tropic.Good Mist.kit false false q2) => Tropic.Step.prod_nz Mist.kit q2 q3 q9 (@Eq.refl ℝ q9) q265 q146 (Classical.byContradiction q273) :);
       have q276 := (Tropic.Step.prod_right Mist.kit q34 q2 q40 rfl (Classical.byContradiction q275) :); have q277 := (Mist.Rule.bridge_nn q6 q40 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q6 q40) (@And.right _ _ (@delta_compare E w _)))
       (Tropic.Step.of_zero _ _ true q276) :); have q278 := (Tropic.Step.prod_sign Mist.kit q6 q25 q30 (@Eq.refl ℝ q30) true false q277 q111 :); (Mist.Rule.bridge_pn q19 q30 true q220 q278 q271 :) :); have q286 := (fun
       (q263 : ¬Tropic.Good Mist.kit true false q2) => have q283 := (Tropic.Step.prod_sign _ _ q2 q40 rfl _ true q117 (Tropic.Step.sign_cover _ _ q263) :); have q284 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q282) q283 :);
       (Tropic.Step.prod_nz Mist.kit q34 q2 q40 (@Eq.refl ℝ q40) q200 q279 q284 :) :); have q287 := (Tropic.Step.prod_sign _ _ _ q9 rfl _ _ (Classical.byContradiction q286) (Classical.byContradiction q134) :);
       have q288 := (Tropic.Step.prod_sign _ _ _ _ rfl false false q287 (And.left q136) :); have q289 := (Tropic.Step.prod_sign _ _ _ _ (Tropic.Op.divRow Mist.kit q14 q5) false _ q288 (Classical.byContradiction q128) :); have q290 := (fun
       (q260 : Tropic.Good Mist.kit false false q4) => have q261 := (Tropic.Step.prod_sign _ _ _ q25 (Tropic.Op.divRow Mist.kit q4 q22) _ _ (Tropic.Step.of_zero Mist.kit q4 true q260) (Classical.byContradiction q110) :);
       have q262 := (Tropic.Step.prod_sign Mist.kit q6 q25 q30 (@Eq.refl ℝ q30) false true q112 q261 :); (Mist.Rule.bridge_pn q19 q30 true q220 q262 q289 :) :); have q291 := (Tropic.Step.prod_nz Mist.kit q4 q23 q25
       (Tropic.Op.divRow Mist.kit q4 q22) q290 q174 :); have q292 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q4 q22) q291 :); have q293 := (Tropic.Lin.ofGood _ _ _ q33 _ _ _ (Tropic.spot_intro Mist.kit q47 18 q27 73 rfl rfl)
       (Tropic.Step.of_zero Mist.kit q27 false q292) :); have q300 := (fun (q294 : Tropic.Good Mist.kit false false q6) => have q295 := (Tropic.Step.prod_sign _ _ _ q44 rfl _ _ q117 (Tropic.Step.of_zero Mist.kit q6 true q294) :);
       have q296 := (Mist.Rule.bridge_nn q2 q44 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q44) (@And.left _ _ (@delta_compare E w _))) q295 :); have q297 := (Tropic.Step.prod_sign Mist.kit q34 q2 q40 (@Eq.refl ℝ q40) false true q117 q296 :);
       have q298 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q282) q297 :); (Tropic.Step.prod_nz Mist.kit q34 q2 q40 (@Eq.refl ℝ q40) q200 q279 q298 :) :); have q301 := (Tropic.Step.prod_nz Mist.kit q6 q25 q30
       (@Eq.refl ℝ q30) q300 q291 :); have q302 := (Tropic.Step.of_zero Mist.kit q32 false (Mist.Rule.log_mul _ _ _ rfl q301) :); have q303 := (Tropic.Lin.ofGood _ _ _ q33 _ _ _ (Tropic.spot_intro Mist.kit q47 22 q32 73 rfl rfl) q302 :);
       have q304 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 73 22)) q303 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 26))) (Tropic.Lin.ofGood _ _ _ q33 _ _ _ q188 q189) :); have q305 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.spot (Nat.pow 73 18)) q293 _ q304 :); have q307 := (Tropic.Step.prod_nz Mist.kit q34 q2 q40 rfl q200 q279 :); have q308 := (Tropic.Step.of_zero Mist.kit q42 false (Mist.Rule.log_mul _ _ _ rfl q307) :);
       have q309 := (Tropic.Lin.ofGood Mist.kit q47 true q33 false q42 (Tropic.Pack.spot (Nat.pow 73 32)) (Tropic.spot_intro Mist.kit q47 32 q42 73 rfl rfl) q308 :); have q316 := (fun (q310 : Tropic.Good Mist.kit true true q6) =>
       have q311 := (Tropic.Step.prod_sign _ _ _ q44 rfl _ _ q117 q310 :); have q312 := (Mist.Rule.bridge_nn q2 q44 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q44) (@And.left _ _ (@delta_compare E w _))) q311 :);
       have q313 := (Tropic.Step.prod_sign Mist.kit q34 q2 q40 (@Eq.refl ℝ q40) false true q117 q312 :); have q314 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q282) q313 :); (Tropic.Step.prod_nz Mist.kit q34 q2 q40
       (@Eq.refl ℝ q40) q200 q279 q314 :) :); have q317 := (Mist.Rule.bridge_lr q6 q40 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q6 q40) (@And.right _ _ (@delta_compare E w _))) q316 :); have q318 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 73 32)) q309 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 34))) (Tropic.Lin.ofGood _ _ true q33 true _ _ q78 q317) :); have q319 := (Tropic.Lin.plus Mist.kit q47 true q33 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 73 29))) q306 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 32)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 34)))) q318 :); have q320 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q84 _ q259) _
       (Tropic.Lin.plus _ _ _ _ _ q305 _ q319) :); have q323 := (fun (q321 : Tropic.Good Mist.kit true true q19) => Tropic.Step.prod_nz _ _ _ _ (Tropic.Op.divRow Mist.kit q14 q5) q252 q166 (Tropic.Step.sign_zero _ _ q289 q321) :);
       (Tropic.Lin.finish Mist.kit q47 true q33 false (Tropic.Pack.spot (Nat.pow 73 24)) (@Tropic.spot_intro _ _ 24 _ 73 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 0)) (Tropic.Pack.spot (Nat.pow 73 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 2))))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 3)) (Tropic.Pack.spot (Nat.pow 73 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 73 4)) (Tropic.Pack.spot (Nat.pow 73 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 7)) (Tropic.Pack.spot
          (Nat.pow 73 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 9)) (Tropic.Pack.spot (Nat.pow 73 10))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 73 11))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 8)) (Tropic.Pack.spot (Nat.pow 73 9))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 73 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 13)) (Tropic.Pack.spot (Nat.pow 73 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 12))))) (Tropic.Pack.plus (Tropic.Pack.swap
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 15)) (Tropic.Pack.spot (Nat.pow 73 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 73 5)) (Tropic.Pack.spot (Nat.pow 73 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 17)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 18))
          (Tropic.Pack.spot (Nat.pow 73 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 17))))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 20))
          (Tropic.Pack.spot (Nat.pow 73 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 21)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 22)) (Tropic.Pack.spot (Nat.pow 73 23)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 21)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 24)) (Tropic.Pack.spot (Nat.pow 73 23))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 73 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 25)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 26))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 73 27)) (Tropic.Pack.spot (Nat.pow 73 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 11))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 73 10)) (Tropic.Pack.spot (Nat.pow 73 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 28))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 29)) (Tropic.Pack.spot
          (Nat.pow 73 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 28)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 30)))))) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 25)) (Tropic.Pack.spot (Nat.pow 73 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 31)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 73 32)) (Tropic.Pack.spot (Nat.pow 73 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 31))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 34)) (Tropic.Pack.spot
          (Nat.pow 73 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 20))))))))) (Tropic.Pack.spot (Nat.pow 73 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 3))) (Tropic.Pack.plus (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 73 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 13)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 18)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 22))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 26))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 29))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 32)) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 73 34))))))) q320 0 (@Tropic.checked _ q47 _ 73 rfl rfl) (Mist.Rule.bridge_sr q19 q30 false q220 q323) :)
     exact Classical.byContradiction q325)
  have t : r * v x ≤ B := by
    apply le_of_tendsto ((E.rim_lim w r).mul_const (v x))
    filter_upwards [E.rim_regular w good hg hx,b,E.rim_lt w r] with y h l hy
    rw [m y hy] at l
    exact (mul_le_mul_of_nonneg_left h (E.rho_nonneg ..)).trans l
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := DFunLike.coe (World.v w) (f x)
   let q3 := weight E w d z x
   let q4 := Model.rho E.toModel w (DFunLike.coe pr x)
   let q7 := Tropic.Op.div Mist.kit q2 q3
   let q8 := Tropic.Op.div Mist.kit q4 r
   let q9 := Tropic.Op.mul Mist.kit B q8
   let q13 := Tropic.Op.inv Mist.kit r
   have q14 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) r
   have q15 := Tropic.Step.inv_good Mist.kit r q13 rfl true true
   have q17 := fun (q12 : ¬Tropic.Good Mist.kit true false q13) => @Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q14 hr (Iff.mp q15 (Tropic.Step.sign_cover _ _ q12))
   have q18 := And.left (Model.rho_basic E.toModel w (DFunLike.coe pr x))
   have q19 := Tropic.Step.prod_sign Mist.kit q4 q13 q8 (Tropic.Op.divRow Mist.kit q4 r) false false q18 (Classical.byContradiction q17)
   let q22 := Tropic.Op.mul Mist.kit q4 (v x)
   let q23 := Real.log q4
   let q24 := Tropic.Op.add Mist.kit q23 (Real.log q13)
   let q25 := Real.log q8
   let q26 := Tropic.Op.sub Mist.kit q24 q25
   let q27 := Tropic.Op.add Mist.kit (Real.log B) q25
   let q28 := Real.log q9
   let q29 := Tropic.Op.sub Mist.kit q27 q28
   let q30 := Real.log q7
   let q31 := Tropic.Op.sub Mist.kit q30 q28
   let q32 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q23 (Real.log (v x))) (Real.log q22)
   let q33 := Tropic.Op.add Mist.kit (Real.log r) (Real.log (v x))
   let q34 := Tropic.Op.mul Mist.kit r (v x)
   let q35 := Real.log q34
   let q36 := Tropic.Op.sub Mist.kit q33 q35
   let q37 : (Tropic.Basis Mist.kit) := { base := 43, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q13) fun h => Real.log r) (Tropic.fork Mist.kit 2 (fun h =>
                                            Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 3 (fun h => q23) fun h => q24))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => q26) fun h => q25) (Tropic.fork Mist.kit 7 (fun h =>
                                            Real.log B) (Tropic.fork Mist.kit 8 (fun h => q27) fun h => q29)))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => q28) fun h => q31) (Tropic.fork Mist.kit 12
     (fun h => q30) (Tropic.fork Mist.kit 13 (fun h => Real.log (v x)) fun h => Tropic.Op.add Mist.kit q23 (Real.log (v x))))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 15 (fun h => q32) (Tropic.fork Mist.kit 16 (fun h => Real.log q22)
     fun h => q33)) (Tropic.fork Mist.kit 18 (fun h => q36) (Tropic.fork Mist.kit 19 (fun h => q35) fun h => Tropic.Op.sub Mist.kit q35 (Real.log B))))) }
   have q38 := Tropic.spot_intro Mist.kit q37 0 (Real.log q13) 43 rfl rfl
   have q39 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q37 3 q23 43 rfl rfl) _ _ q38 _ _ (Tropic.spot_intro Mist.kit q37 4 q24 43 rfl rfl) (@Eq.refl ℝ q24)
   have q40 := Tropic.Lin.radd Mist.kit q37 q26 (Tropic.Pack.spot (Nat.pow 43 5)) (Tropic.spot_intro Mist.kit q37 5 q26 43 rfl rfl) q25 (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.spot_intro Mist.kit q37 6 q25 43 rfl rfl) q24
     (Tropic.Pack.spot (Nat.pow 43 4)) (Tropic.spot_intro Mist.kit q37 4 q24 43 rfl rfl) (Tropic.Op.subRow Mist.kit q24 q25)
   have q41 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q39) _ q40
   have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 43 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 43 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 43 rfl rfl) (@Mist.Rule.log_inv r)) _ q41
   have q43 := Tropic.Lin.radd Mist.kit q37 q29 (Tropic.Pack.spot (Nat.pow 43 9)) (Tropic.spot_intro Mist.kit q37 9 q29 43 rfl rfl) q28 (Tropic.Pack.spot (Nat.pow 43 10)) (Tropic.spot_intro Mist.kit q37 10 q28 43 rfl rfl) q27
     (Tropic.Pack.spot (Nat.pow 43 8)) (Tropic.spot_intro Mist.kit q37 8 q27 43 rfl rfl) (Tropic.Op.subRow Mist.kit q27 q28)
   have q44 := Tropic.Lin.radd Mist.kit q37 q31 (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.spot_intro Mist.kit q37 11 q31 43 rfl rfl) q28 (Tropic.Pack.spot (Nat.pow 43 10)) (Tropic.spot_intro Mist.kit q37 10 q28 43 rfl rfl) q30
     (Tropic.Pack.spot (Nat.pow 43 12)) (Tropic.spot_intro Mist.kit q37 12 q30 43 rfl rfl) (Tropic.Op.subRow Mist.kit q30 q28)
   have q45 := Tropic.Lin.rzNeg Mist.kit q37 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.Pack.spot (Nat.pow 43 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12)))) q44
   have q46 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q37 _ (@Tropic.Lin.radd _ q37 _ _ (@Tropic.spot_intro _ q37 7 _ 43 rfl rfl) q25 _ (Tropic.spot_intro Mist.kit q37 6 q25 43 rfl rfl) q27 _
     (@Tropic.spot_intro _ q37 8 q27 43 rfl rfl) rfl)) _ (Tropic.Lin.rzPlus _ _ _ q43 _ q45)
   have q47 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q37 _ (@Tropic.Lin.radd _ q37 q32 _ (@Tropic.spot_intro _ q37 15 q32 43 rfl rfl) _ _ (@Tropic.spot_intro _ q37 16 _ 43 rfl rfl) _ _ (@Tropic.spot_intro _ q37 14 _ 43 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) _ (@Tropic.Lin.rzNeg _ q37 _ (@Tropic.Lin.req _ q37 q30 _ (Tropic.spot_intro Mist.kit q37 12 q30 43 rfl rfl) _ _ (@Tropic.spot_intro _ q37 16 _ 43 rfl rfl) (@Mist.Rule.eq_log q7 q22 (m _ hx))))
   have q48 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q37 q23 _ (Tropic.spot_intro Mist.kit q37 3 q23 43 rfl rfl) _ _ (@Tropic.spot_intro _ q37 13 _ 43 rfl rfl) _ _ (@Tropic.spot_intro _ q37 14 _ 43 rfl rfl) rfl) _ q47
   have q49 := Tropic.spot_intro Mist.kit q37 1 (Real.log r) 43 rfl rfl
   have q50 := Tropic.spot_intro Mist.kit q37 13 (Real.log (v x)) 43 rfl rfl
   have q51 := Tropic.Lin.radd _ _ _ _ q49 _ _ q50 _ _ (Tropic.spot_intro Mist.kit q37 17 q33 43 rfl rfl) (@Eq.refl ℝ q33)
   have q52 := Tropic.Lin.rzNeg Mist.kit q37 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.Pack.spot (Nat.pow 43 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 17)))) q51
   have q53 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q37 18 q36 43 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q37 19 q35 43 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q37 17 q33 43 rfl rfl) (Tropic.Op.subRow Mist.kit q33 q35)
   have q54 := Tropic.spot_intro Mist.kit q37 7 (Real.log B) 43 rfl rfl
   have q55 := Tropic.spot_intro Mist.kit q37 20 (Tropic.Op.sub Mist.kit q35 (Real.log B)) 43 rfl rfl
   have q56 := Tropic.Lin.radd _ _ _ _ q55 _ _ q54 _ _ (Tropic.spot_intro Mist.kit q37 19 q35 43 rfl rfl) (Tropic.Op.subRow Mist.kit q35 (Real.log B))
   have q57 := Tropic.Lin.rzPlus _ _ _ q52 _ (Tropic.Lin.rzPlus _ _ _ q53 _ q56)
   have q58 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q42 _ q46) _ (Tropic.Lin.rzPlus _ _ _ q48 _ q57)
   have q59 := Tropic.spot_intro Mist.kit q37 2 (Tropic.Step.zero Mist.kit) 43 rfl rfl
   have q60 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
   have q61 := Tropic.Lin.ofGood Mist.kit q37 true q31 false (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 43 2)) q59 q60
   have q70 := fun (q68 : Tropic.Good Mist.kit false false q13) => @Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q14 hr (Iff.mp q15 (Tropic.Step.of_zero _ _ true q68))
   have q78 := Tropic.Step.inv_good Mist.kit r q13 rfl false false
   have q81 := fun (q77 : Tropic.Good Mist.kit false false r) => have q79 := (Iff.mp q15 (Tropic.Step.of_zero _ _ true (Iff.mpr q78 q77)) :); (@Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q14 hr q79 :)
   have q85 := Tropic.Step.inv_good Mist.kit r q13 rfl true false
   have q125 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q3
   have q126 := Tropic.Step.inv_good Mist.kit q3 (Tropic.Op.inv Mist.kit q3) rfl true true
   have q128 := fun (q124 : ¬Tropic.Good Mist.kit true false (Tropic.Op.inv Mist.kit q3)) => @Iff.mp (0 < q3) (¬Tropic.Good Mist.kit true true q3) q125 (weight_pos E w d z x) (Iff.mp q126 (Tropic.Step.sign_cover _ _ q124))
   have q129 := Tropic.Step.prod_sign _ q2 _ q7 (Tropic.Op.divRow Mist.kit q2 q3) false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Classical.byContradiction q128)
   have q130 := @Iff.mp (Tropic.Good Mist.kit true false q7) (Tropic.Good Mist.kit true false q22) (Mist.Rule.eq_sign _ _ false (m _ hx)) q129
   have q133 := fun (q1 : ¬q2 / q3 ≤ B * (q4 / r)) => have q10 := (fun (q6 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 q9)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub _ q7 q9) q6) :); have q114 := (fun
     (q21 : ¬Tropic.Good Mist.kit true true q22) => have q65 := (fun (q63 : ¬Tropic.Good Mist.kit true false (v x)) => have q64 := (Tropic.Step.prod_sign Mist.kit q4 (v x) q22 rfl false true q18 (Tropic.Step.sign_cover _ _ q63) :);
     (q21 q64 :) :); have q67 := (fun (q62 : Tropic.Good Mist.kit false false q4) => have q66 := (Tropic.Step.prod_sign _ _ _ q22 rfl _ _ (Tropic.Step.of_zero Mist.kit q4 true q62) (Classical.byContradiction q65) :); (q21 q66 :) :);
     have q71 := (Tropic.Step.prod_nz Mist.kit q4 q13 q8 (Tropic.Op.divRow Mist.kit q4 r) q67 q70 :); have q72 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q4 r) q71 :); have q73 := (Tropic.Lin.ofGood _ _ _ q31 _ _ _
     (Tropic.spot_intro Mist.kit q37 5 q26 43 rfl rfl) (Tropic.Step.of_zero Mist.kit q26 true q72) :); have q74 := (Tropic.Lin.plus Mist.kit q37 true q31 (Tropic.Pack.spot (Nat.pow 43 2)) q61 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 5))) q73 :); have q75 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q31 _ q58) _ q74 :); have q84 := (fun (q82 : Tropic.Good Mist.kit false false (v x)) => have q83 := (Tropic.Step.prod_sign Mist.kit q4
     (v x) q22 (@Eq.refl ℝ q22) false true q18 (Tropic.Step.of_zero Mist.kit (v x) true q82) :); (q21 q83 :) :); have q86 := (Tropic.Step.prod_sign _ _ _ q34 (@Eq.refl ℝ q34) _ _ (Iff.mp q85 (Classical.byContradiction q17))
     (Classical.byContradiction q65) :); have q89 := (fun (q76 : Tropic.Good Mist.kit false false B) => have q87 := (Mist.Rule.bridge_nn q34 B true (@Iff.mp _ _ (@Tropic.Op.leSub _ q34 B) t) (Tropic.Step.of_zero Mist.kit B true q76) :);
     (Tropic.Step.prod_nz Mist.kit r (v x) q34 (@Eq.refl ℝ q34) q81 q84 (Tropic.Step.sign_zero _ _ q86 q87) :) :); have q90 := (Tropic.Step.prod_nz Mist.kit B q8 q9 (@Eq.refl ℝ q9) q89 q71 :);
     have q91 := (Tropic.Step.of_zero Mist.kit q29 true (Mist.Rule.log_mul _ _ _ rfl q90) :); have q92 := (Tropic.Lin.ofGood _ _ _ q31 _ _ _ (Tropic.spot_intro Mist.kit q37 9 q29 43 rfl rfl) q91 :);
     have q93 := (Tropic.Step.prod_nz Mist.kit q4 (v x) q22 rfl q67 q84 :); have q94 := (Tropic.Step.of_zero Mist.kit q32 false (Mist.Rule.log_mul _ _ _ rfl q93) :); have q95 := (Tropic.Lin.ofGood Mist.kit q37 true q31 false q32
     (Tropic.Pack.spot (Nat.pow 43 15)) (Tropic.spot_intro Mist.kit q37 15 q32 43 rfl rfl) q94 :); have q96 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9))) q92 (Tropic.Pack.spot (Nat.pow 43 15)) q95 :);
     have q97 := (Tropic.Step.prod_nz Mist.kit r (v x) q34 rfl q81 q84 :); have q98 := (Tropic.Step.of_zero Mist.kit q36 true (Mist.Rule.log_mul _ _ _ rfl q97) :); have q99 := (Tropic.Lin.ofGood Mist.kit q37 true q31 true q36
     (Tropic.Pack.spot (Nat.pow 43 18)) (Tropic.spot_intro Mist.kit q37 18 q36 43 rfl rfl) q98 :); have q102 := (fun (q100 : Tropic.Good Mist.kit true true q34) => Tropic.Step.prod_nz Mist.kit r (v x) q34 (@Eq.refl ℝ q34) q81 q84
     (Tropic.Step.sign_zero _ _ q86 q100) :); have q103 := (Mist.Rule.bridge_lr q34 B false (@Iff.mp _ _ (@Tropic.Op.leSub _ q34 B) t) q102 :); have q104 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 18))) q99
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 20))) (Tropic.Lin.ofGood _ _ true q31 true _ _ q55 q103) :); have q105 := (Tropic.Lin.plus _ _ _ _ _ q75 _ (Tropic.Lin.plus _ _ _ _ _ q96 _ q104) :); have q109 := (fun
     (q107 : ¬Tropic.Good Mist.kit true false B) => Mist.Rule.bridge_np q34 B true (@Iff.mp _ _ (@Tropic.Op.leSub _ q34 B) t) q107 q86 :); have q110 := (Tropic.Step.prod_sign _ _ _ q9 rfl _ false (Classical.byContradiction q109) q19 :);
     have q112 := (fun (q106 : Tropic.Good Mist.kit true true q9) => Tropic.Step.prod_nz Mist.kit B q8 q9 (@Eq.refl ℝ q9) q89 q71 (Tropic.Step.sign_zero _ _ q110 q106) :); (Tropic.Lin.finish Mist.kit q37 true q31 true (Tropic.Pack.spot
     (Nat.pow 43 11)) (@Tropic.spot_intro _ _ 11 _ 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.spot
     (Nat.pow 43 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.spot (Nat.pow 43 0))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 5)) (Tropic.Pack.spot (Nat.pow 43 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot (Nat.pow 43 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 43 9)) (Tropic.Pack.spot (Nat.pow 43 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.Pack.spot (Nat.pow 43 10)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.spot (Nat.pow 43 13))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 15)) (Tropic.Pack.spot (Nat.pow 43 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 14)))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 16))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 1))
     (Tropic.Pack.spot (Nat.pow 43 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 18)) (Tropic.Pack.spot (Nat.pow 43 19))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 17)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 20)) (Tropic.Pack.spot (Nat.pow 43 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 19)))))))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 43 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9))) (Tropic.Pack.spot (Nat.pow 43 15))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 20)))))) q105 0 (@Tropic.checked _ q37 _ 43 rfl rfl) (Mist.Rule.bridge_s q7 q9 false q10 q112) :) :); have q115 := (@Iff.mpr
     (Tropic.Good Mist.kit true true q7) (Tropic.Good Mist.kit true true q22) (Mist.Rule.eq_sign _ _ true (m _ hx)) (Classical.byContradiction q114) :); have q116 := (fun (q11 : Tropic.Good Mist.kit true false B) =>
     have q20 := (Tropic.Step.prod_sign _ _ _ q9 rfl _ false q11 q19 :); (Mist.Rule.bridge_pn q7 q9 false q10 q20 q115 :) :); have q119 := (fun (q5 : Tropic.Good Mist.kit false false q4) => have q117 := (Tropic.Step.prod_sign _ _ _ q8
     (Tropic.Op.divRow Mist.kit q4 r) _ _ (Tropic.Step.of_zero Mist.kit q4 true q5) (Classical.byContradiction q17) :); have q118 := (Tropic.Step.prod_sign _ B _ q9 rfl true true (Tropic.Step.sign_cover _ _ q116) q117 :);
     (Mist.Rule.bridge_pn q7 q9 false q10 q118 q115 :) :); have q123 := (fun (q120 : Tropic.Good Mist.kit false false (v x)) => have q121 := (Tropic.Step.prod_sign _ _ _ q34 rfl _ _ (Iff.mp q85 (Classical.byContradiction q17))
     (Tropic.Step.of_zero Mist.kit (v x) false q120) :); (Mist.Rule.bridge_np q34 B true (@Iff.mp _ _ (@Tropic.Op.leSub _ q34 B) t) q116 q121 :) :); have q131 := (Tropic.Step.sign_zero _ _ q130 (Classical.byContradiction q114) :);
     (Tropic.Step.prod_nz Mist.kit q4 (v x) q22 (@Eq.refl ℝ q22) q119 q123 q131 :)
   exact Classical.byContradiction q133)

lemma ell_schwarz {g : Pt → ℂ} (hg : E.T.Ell {P | E.rho w P < r} g) (h0 : g 0 = 0) {B : ℝ}
    (b : ∀ P, E.rho w P < r → w.v (g P) ≤ B) {P} (hp : E.rho w P < r) :
    w.v (g P) ≤ B * (E.rho w P / r) := by
  obtain ⟨x,rfl⟩ := pr_surjective P
  simpa using E.schwarz w good hr hr1 hg.regular (by simpa) (B := B) (by
    filter_upwards [E.rim_lt w r] with y hy; simpa using b _ hy) hp

lemma ell_lipschitz {g : Pt → ℂ} (hg : E.T.Ell {P | E.rho w P < r} g) {B : ℝ}
    (b : ∀ P, E.rho w P < r → w.v (g P) ≤ B) {P Q} (hp : E.rho w P < r) (hq : E.rho w Q < r) :
    w.v (g P - g Q) ≤ B * (E.rho w (P-Q) / r) := by
  have add (X) (h : E.rho w X < r) : E.rho w (X+Q) < r := by (set_option backward.isDefEq.respectTransparency false in
                                                              rename_i qi1
                                                              let q2 := Model.rho E.toModel w (X + Q)
                                                              let q3 := Model.rho E.toModel w X
                                                              let q4 := Real.log q3
                                                              let q5 := Real.log q2
                                                              let q6 := Tropic.Op.sub Mist.kit (Real.log r) q4
                                                              let q7 := Model.rho E.toModel w Q
                                                              let q8 := Tropic.Op.sup Mist.kit q3 q7
                                                              let q9 := Real.log q8
                                                              have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                              let q11 := World.loss w 2
                                                              let q12 := Tropic.Op.mul Mist.kit q11 q8
                                                              let q13 := Real.log q12
                                                              let q14 := Tropic.Step.one Mist.kit
                                                              let q15 := Real.log q7
                                                              let q16 := Tropic.Op.sub Mist.kit (Real.log r) q15
                                                              let q17 := Tropic.Op.sub Mist.kit q9 q15
                                                              let q18 : (Tropic.Basis Mist.kit) := { base := 27, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h =>
                                                                                                       Tropic.Op.sub Mist.kit (Real.log r) q5) fun h => q5) (Tropic.fork Mist.kit 2 (fun h => Real.log r) fun h => q6)) (Tropic.fork Mist.kit 5
                                                                                                       (Tropic.fork Mist.kit 4 (fun h => q4) fun h => Tropic.Op.sub Mist.kit q9 q4) (Tropic.fork Mist.kit 6 (fun h => q9) fun h =>
                                                                                                       Real.log q11))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit
                                                                (Real.log q11) q9) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) q9) q13) (Tropic.fork Mist.kit 10 (fun h => q13) fun h =>
                                                                Tropic.Op.sub Mist.kit q5 q13)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => Real.log q14) fun h => q16) (Tropic.fork Mist.kit 14 (fun h => q15) fun h =>
                                                                q17))) }
                                                              have q19 := Tropic.spot_intro Mist.kit q18 2 (Real.log r) 27 rfl rfl
                                                              have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q18 3 q6 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 4 q4 27 rfl rfl) _ _ q19 (Tropic.Op.subRow Mist.kit
                                                                (Real.log r) q4)
                                                              have q21 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q18 5 _ 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 4 q4 27 rfl rfl) _ _
                                                                (Tropic.spot_intro Mist.kit q18 6 q9 27 rfl rfl) (Tropic.Op.subRow Mist.kit q9 q4)
                                                              have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q20) _ q21
                                                              have q23 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q18 0 _ 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 1 q5 27 rfl rfl) _ _ q19 (Tropic.Op.subRow Mist.kit
                                                                (Real.log r) q5)
                                                              have q24 := Tropic.spot_intro Mist.kit q18 7 (Real.log q11) 27 rfl rfl
                                                              have q25 := Tropic.Lin.radd _ _ _ _ q24 _ _ (Tropic.spot_intro Mist.kit q18 6 q9 27 rfl rfl) _ _ (@Tropic.spot_intro _ q18 8 _ 27 rfl rfl) rfl
                                                              have q26 := Tropic.spot_intro Mist.kit q18 9 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) q9) q13) 27 rfl rfl
                                                              have q27 := Tropic.spot_intro Mist.kit q18 8 (Tropic.Op.add Mist.kit (Real.log q11) q9) 27 rfl rfl
                                                              have q28 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) q9) q13
                                                              have q29 := Tropic.Lin.radd _ _ _ _ q26 _ _ (Tropic.spot_intro Mist.kit q18 10 q13 27 rfl rfl) _ _ q27 q28
                                                              have q30 := Tropic.Lin.rzPlus _ _ _ q25 _ (Tropic.Lin.rzNeg _ _ _ q29)
                                                              have q31 := Tropic.spot_intro Mist.kit q18 12 (Real.log q14) 27 rfl rfl
                                                              have q32 := Mist.Rule.eq_log _ q14 (@World.loss_ultra _ qi1 2)
                                                              have q33 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.req _ _ _ _ q24 _ _ q31 q32)
                                                              have q34 := Tropic.spot_intro Mist.kit q18 11 (Tropic.Op.sub Mist.kit q5 q13) 27 rfl rfl
                                                              have q35 := Tropic.Lin.radd _ _ _ _ q34 _ _ (Tropic.spot_intro Mist.kit q18 10 q13 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 1 q5 27 rfl rfl)
                                                                (Tropic.Op.subRow Mist.kit q5 q13)
                                                              have q36 := Tropic.Lin.rzPlus _ _ _ q30 _ (Tropic.Lin.rzPlus _ _ _ q35 _ q33)
                                                              have q37 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q23 _ q22) _ q36
                                                              have q43 := fun (q41 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit r q7)) => have q42 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit r q7))
                                                                (Tropic.Op.leSub Mist.kit r q7) q41 :); (Iff.mp (Tropic.Op.ltNot Mist.kit q7 r) hq q42 :)
                                                              have q44 := Mist.Rule.bridge_pn r q7 false q43 (@And.left _ _ (@Model.rho_basic _ w Q))
                                                              have q46 := Tropic.Step.of_zero Mist.kit (Real.log q14) true Real.log_one
                                                              have q50 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q18 15 q17 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 14 q15 27 rfl rfl) _ _
                                                                (Tropic.spot_intro Mist.kit q18 6 q9 27 rfl rfl) (Tropic.Op.subRow Mist.kit q9 q15)
                                                              have q51 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q18 13 q16 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 14 q15 27 rfl rfl) _ _ q19 (Tropic.Op.subRow Mist.kit
                                                                (Real.log r) q15)
                                                              have q52 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q51) _ q50
                                                              have q53 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q23 _ q52) _ q36
                                                              have q60 := @Iff.mp (q2 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q14)) (Tropic.Op.leSub Mist.kit q2 q14) (@And.left _ _ (@And.right _ _
                                                                (@Model.rho_basic _ w _)))
                                                              have q61 := Mist.Rule.eq_sign _ q14 true (@World.loss_ultra _ qi1 2)
                                                              have q67 := Mist.Rule.eq_sign _ q14 false (@World.loss_ultra _ qi1 2)
                                                              have q69 := @Iff.mp (q7 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 q14)) (Tropic.Op.leSub Mist.kit q7 q14) (@And.left _ _ (@And.right _ _
                                                                (@Model.rho_basic _ w Q)))
                                                              have q71 := fun (q68 : ¬Tropic.Good Mist.kit true false q14) => Mist.Rule.bridge_np q7 q14 true q69 q68 (@And.left _ _ (@Model.rho_basic _ w Q))
                                                              have q72 := @Iff.mpr (Tropic.Good Mist.kit true false q11) (Tropic.Good Mist.kit true false q14) q67 (Classical.byContradiction q71)
                                                              have q100 := fun (q98 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit r q3)) => have q99 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit r q3))
                                                                (Tropic.Op.leSub Mist.kit r q3) q98 :); (Iff.mp (Tropic.Op.ltNot Mist.kit q3 r) h q99 :)
                                                              have q108 := fun (q1 : ¬q2 < r) => have q39 := (fun (q38 : ¬Tropic.Op.le Mist.kit r q2) => q1 (Iff.mpr (Tropic.Op.ltNot Mist.kit q2 r) q38) :); have q40 := (@Iff.mp _
                                                                (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit r q2)) (Tropic.Op.leSub Mist.kit r q2) (Classical.byContradiction q39) :);
                                                                have q45 := (Tropic.Lin.ofGood _ _ true q6 true _ _ (@Tropic.spot_intro _ q18 0 _ 27 rfl rfl) (Mist.Rule.bridge_lr r q2 false q40 q44) :); have q47 := (Tropic.Lin.plus _ _ _ _
                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) q45 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q31 q46) :);
                                                                have q48 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q37) _ q47 :); have q54 := (Tropic.Lin.ofGood _ _ true q16 true _ _
                                                                (@Tropic.spot_intro _ q18 0 _ 27 rfl rfl) (Mist.Rule.bridge_lr r q2 false q40 q44) :); have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                (Nat.pow 27 0))) q54 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q31 q46) :); have q56 := (Tropic.Lin.plus _ _ _ _ _
                                                                (Tropic.Lin.ofZero _ _ true q16 _ q53) _ q55 :); have q65 := (fun (q59 : Tropic.Good Mist.kit false false q11) => have q62 := (@Iff.mp (Tropic.Good Mist.kit true true q11)
                                                                (Tropic.Good Mist.kit true true q14) q61 (Tropic.Step.of_zero Mist.kit q11 true q59) :); have q63 := (Mist.Rule.bridge_nn r q2 true q40
                                                                (Mist.Rule.bridge_nn q2 q14 true q60 q62) :); (Mist.Rule.bridge_pn r q7 false q43 (@And.left _ _ (@Model.rho_basic _ w Q)) q63 :) :); have q76 := (fun
                                                                (q66 : Tropic.Good Mist.kit false false q8) => have q73 := (Tropic.Step.prod_sign _ _ _ q12 rfl _ _ q72 (Tropic.Step.of_zero _ _ true q66) :);
                                                                have q74 := (Mist.Rule.bridge_nn q2 q12 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q12) (@And.left _ _ (@Model.rho_add_rules _ w X Q))) q73 :);
                                                                (Mist.Rule.bridge_pn r q7 false q43 (@And.left _ _ (@Model.rho_basic _ w Q)) (Mist.Rule.bridge_nn r q2 true q40 q74) :) :); have q77 := (Tropic.Step.prod_nz Mist.kit q11 q8 q12
                                                                (@Eq.refl ℝ q12) q65 q76 :); have q78 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) q9) q13) false
                                                                (Mist.Rule.log_mul _ _ _ rfl q77) :); have q81 := (fun (q79 : Tropic.Good Mist.kit true true q2) => Mist.Rule.bridge_pn r q7 false q43 (@And.left _ _ (@Model.rho_basic _ w Q))
                                                                (Mist.Rule.bridge_nn r q2 true q40 q79) :); have q82 := (Mist.Rule.bridge_lr q2 q12 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q12) (@And.left _ _
                                                                (@Model.rho_add_rules _ w X Q))) q81 :); have q83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q26 q78) (Tropic.Pack.swap
                                                                (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Lin.ofGood _ _ true q16 true _ _ q34 q82) :); have q92 := (fun (q49 : ¬Tropic.Good Mist.kit false false
                                                                (Tropic.Op.sub Mist.kit q8 q3)) => have q57 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q3 q7 q49) :); have q58 := (Tropic.Lin.ofGood Mist.kit q18 true q16 true q17
                                                                (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.spot_intro Mist.kit q18 15 q17 27 rfl rfl) (Tropic.Step.of_zero Mist.kit q17 true q57) :); have q84 := (Tropic.Lin.plus _ _ _ _
                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))) q58 _ q83 :); have q86 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q3 q7 q49) :); have q90 := (fun
                                                                (q85 : Tropic.Good Mist.kit true true q7) => have q87 := (Tropic.Step.prod_sign _ _ q8 q12 rfl _ true q72 (Mist.Rule.bridge_nn q8 q7 true q86 q85) :);
                                                                have q88 := (Mist.Rule.bridge_nn q2 q12 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q12) (@And.left _ _ (@Model.rho_add_rules _ w X Q))) q87 :);
                                                                (Mist.Rule.bridge_pn r q7 false q43 (@And.left _ _ (@Model.rho_basic _ w Q)) (Mist.Rule.bridge_nn r q2 true q40 q88) :) :); (Tropic.Lin.finish Mist.kit q18 true q16 true
                                                                (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.spot_intro Mist.kit q18 13 q16 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))))
                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.spot (Nat.pow 27 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))))
                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                (Nat.pow 27 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap
                                                                (Tropic.Pack.spot (Nat.pow 27 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 10)))
                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                (Nat.pow 27 12)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))))) (Tropic.Pack.plus
                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))))))
                                                                (Tropic.Lin.plus _ _ _ _ _ q56 _ q84) 0 (@Tropic.checked _ q18 _ 27 rfl rfl) (Mist.Rule.bridge_s r q7 false q43 q90) :) :); have q93 := (Mist.Rule.bridge_eq _ _
                                                                (Classical.byContradiction q92) :); have q94 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q9 q4) true q93 :); have q95 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _
                                                                (@Tropic.spot_intro _ q18 5 _ 27 rfl rfl) q94 :); have q96 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q26 q78)
                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Lin.ofGood _ _ true q6 true _ _ q34 q82) :); have q97 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                (Tropic.Pack.spot (Nat.pow 27 5))) q95 _ q96 :); have q102 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q92) :); have q106 := (fun
                                                                (q101 : Tropic.Good Mist.kit true true q3) => have q103 := (Tropic.Step.prod_sign _ _ q8 q12 rfl _ true q72 (Mist.Rule.bridge_nn q8 q3 true q102 q101) :);
                                                                have q104 := (Mist.Rule.bridge_nn q2 q12 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q12) (@And.left _ _ (@Model.rho_add_rules _ w X Q))) q103 :);
                                                                (Mist.Rule.bridge_pn r q7 false q43 (@And.left _ _ (@Model.rho_basic _ w Q)) (Mist.Rule.bridge_nn r q2 true q40 q104) :) :);
                                                                (Tropic.Lin.finish Mist.kit q18 true q6 true (Tropic.Pack.spot (Nat.pow 27 3)) (@Tropic.spot_intro _ _ 3 _ 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                   (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4)))
                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 4)))
                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7))
                                                                   (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                   (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                   (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                   (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))
                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                   (Nat.pow 27 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))))) (Tropic.Lin.plus _ _ _ _ _ q48 _ q97) 0 (@Tropic.checked _ q18 _ 27 rfl rfl)
                                                                   (Mist.Rule.bridge_s r q3 false q100 q106) :)
                                                              exact Classical.byContradiction q108)
  have e := E.ell_schwarz w good hr hr1
    ((hg.translate Q (s' := {P | E.rho w P < r}) add).sub (E.T.ell_const (g Q))) (by simp)
    (B := B) (fun X h ↦ by (set_option backward.isDefEq.respectTransparency false in
                            rename_i qi1
                            let q2 := DFunLike.coe (World.v w) (g (X + Q) - g Q)
                            let q3 := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log B)
                            let q4 := DFunLike.coe (World.v w) (g (X + Q))
                            let q5 := DFunLike.coe (World.v w) (g Q)
                            let q6 : (Tropic.Basis Mist.kit) := { base := 13, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q3) fun h => Real.log B) (Tropic.fork Mist.kit 2 (fun h => Real.log q2)
                                                                    fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log B))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q4) fun h => Tropic.Op.sub Mist.kit
                              (Real.log q2) (Real.log q4)) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log B)) (Tropic.fork Mist.kit 7 (fun h => Real.log q5) fun h => Tropic.Op.sub Mist.kit (Real.log q5)
                              (Real.log q2)))) }
                            have q7 := Tropic.spot_intro Mist.kit q6 1 (Real.log B) 13 rfl rfl
                            have q8 := Tropic.spot_intro Mist.kit q6 2 (Real.log q2) 13 rfl rfl
                            have q9 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log B)
                            have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q6 0 q3 13 rfl rfl) _ _ q7 _ _ q8 q9
                            have q11 := Tropic.spot_intro Mist.kit q6 4 (Real.log q4) 13 rfl rfl
                            have q12 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log B)
                            have q13 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q6 3 _ 13 rfl rfl) _ _ q7 _ _ q11 q12
                            have q14 := Tropic.spot_intro Mist.kit q6 5 (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q4)) 13 rfl rfl
                            have q15 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q4)
                            have q16 := Tropic.Lin.rzPlus _ _ _ q13 _ (Tropic.Lin.radd _ _ _ _ q14 _ _ q11 _ _ q8 q15)
                            have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q10) _ q16
                            have q18 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 B)) (Tropic.Op.leSub Mist.kit q4 B) (b _ (add _ h))
                            have q25 := fun (q23 : ¬Tropic.Good Mist.kit true false B) => Mist.Rule.bridge_np q4 B true q18 q23 (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
                            have q27 := Tropic.spot_intro Mist.kit q6 7 (Real.log q5) 13 rfl rfl
                            have q28 := Tropic.Op.subRow Mist.kit (Real.log q5) (Real.log B)
                            have q29 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q6 6 _ 13 rfl rfl) _ _ q7 _ _ q27 q28
                            have q30 := Tropic.spot_intro Mist.kit q6 8 (Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q2)) 13 rfl rfl
                            have q31 := Tropic.Op.subRow Mist.kit (Real.log q5) (Real.log q2)
                            have q32 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q30 _ _ q8 _ _ q27 q31)
                            have q33 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q10) _ (Tropic.Lin.rzPlus _ _ _ q29 _ q32)
                            have q34 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 B)) (Tropic.Op.leSub Mist.kit q5 B) (b _ hq)
                            have q59 := fun (q1 : ¬q2 ≤ B) => have q22 := (fun (q20 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 B)) => have q21 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 B))
                              (Tropic.Op.leSub Mist.kit q2 B) q20 :); (q1 q21 :) :); have q36 := (Mist.Rule.bridge_pn q2 B false q22 (Classical.byContradiction q25) :); have q46 := (fun (q26 : ¬DFunLike.coe (World.v w) (g
                              (X + Q) - g Q) ≤ DFunLike.coe (World.v w) (g (X + Q))) => have q35 := (@Iff.mp _ (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q5 q2)) (Tropic.Op.eqSub Mist.kit q5 q2) (@Tropic.Op.orElim _ _
                              (@And.left _ _ (@Mist.Ultra.sub _ _ _ _ _ qi1)) q26) :); have q37 := (Mist.Rule.bridge_np q5 q2 false (Tropic.Step.of_zero _ _ false q35) q36 :); have q38 := (Tropic.Lin.ofGood _ _ true q3 true _ _
                              (@Tropic.spot_intro _ q6 6 _ 13 rfl rfl) (Mist.Rule.bridge_lr q5 B false q34 q37) :); have q39 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q2)) false
                              (Mist.Rule.bridge_eq _ _ q35) :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) q38 (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q30 q39) :);
                              have q41 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q33) _ q40 :); have q44 := (fun (q42 : Tropic.Good Mist.kit true true B) => Mist.Rule.bridge_np q5 q2 false
                              (Tropic.Step.of_zero _ _ false q35) q36 (Mist.Rule.bridge_nn q5 B true q34 q42) :); (Tropic.Lin.finish Mist.kit q6 true q3 true (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.spot_intro Mist.kit q6 0 q3 13 rfl rfl)
                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                              (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))))
                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))))))) (Tropic.Pack.plus
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.spot (Nat.pow 13 8)))) q41 0 (@Tropic.checked _ q6 _ 13 rfl rfl) (Mist.Rule.bridge_s q2 B false q22 q44) :) :); have q47 := (@Iff.mp _
                              (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q4)) (Tropic.Op.leSub Mist.kit q2 q4) (Classical.byContradiction q46) :); have q49 := (fun (q19 : Tropic.Good Mist.kit true true q4) =>
                              Mist.Rule.bridge_pn q2 B false q22 (Classical.byContradiction q25) (Mist.Rule.bridge_nn q2 q4 true q47 q19) :); have q50 := (Tropic.Lin.ofGood _ _ true q3 true _ _ (@Tropic.spot_intro _ q6 3 _ 13 rfl rfl)
                              (Mist.Rule.bridge_lr q4 B false q18 q49) :); have q51 := (Tropic.Lin.ofGood _ _ true q3 true _ _ q14 (Mist.Rule.bridge_lr q2 q4 false q47 q36) :); have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                              (Tropic.Pack.spot (Nat.pow 13 3))) q50 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q51 :); have q53 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q17) _ q52 :); have q57 := (fun
                              (q54 : Tropic.Good Mist.kit true true B) => have q55 := (Mist.Rule.bridge_nn q2 q4 true q47 (Mist.Rule.bridge_nn q4 B true q18 q54) :); (Mist.Rule.bridge_pn q2 B false q22
                              (Classical.byContradiction q25) q55 :) :); (Tropic.Lin.finish Mist.kit q6 true q3 true (Tropic.Pack.spot (Nat.pow 13 0)) (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap
                                                                            (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap
                                                                            (Tropic.Pack.spot (Nat.pow 13 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 13 5))))) q53 0 (@Tropic.checked _ q6 _ 13 rfl rfl) (Mist.Rule.bridge_s q2 B false q22 q57) :)
                            exact Classical.byContradiction q59)) (P := P-Q) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                  rename_i qi1
                                                                                  let q2 := Model.rho E.toModel w (P - Q)
                                                                                  let q3 := Model.rho E.toModel w P
                                                                                  let q4 := Real.log q3
                                                                                  let q5 := Real.log q2
                                                                                  let q6 := Tropic.Op.sub Mist.kit (Real.log r) q4
                                                                                  let q7 := Model.rho E.toModel w Q
                                                                                  let q8 := Tropic.Op.sup Mist.kit q3 q7
                                                                                  let q9 := Real.log q8
                                                                                  have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                  let q11 := World.loss w 2
                                                                                  let q12 := Tropic.Op.mul Mist.kit q11 q8
                                                                                  let q13 := Real.log q12
                                                                                  let q14 := Tropic.Step.one Mist.kit
                                                                                  let q15 := Real.log q7
                                                                                  let q16 := Tropic.Op.sub Mist.kit (Real.log r) q15
                                                                                  let q17 := Tropic.Op.sub Mist.kit q9 q15
                                                                                  let q18 : (Tropic.Basis Mist.kit) := { base := 27, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0
                                                                                                                           (fun h => Tropic.Op.sub Mist.kit (Real.log r) q5) fun h => q5) (Tropic.fork Mist.kit 2 (fun h => Real.log r) fun h =>
                                                                                                                           q6)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q4) fun h => Tropic.Op.sub Mist.kit q9 q4)
                                                                                                                           (Tropic.fork Mist.kit 6 (fun h => q9) fun h => Real.log q11))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9
                                                                                    (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit (Real.log q11) q9) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) q9) q13)
                                                                                    (Tropic.fork Mist.kit 10 (fun h => q13) fun h => Tropic.Op.sub Mist.kit q5 q13)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => Real.log q14)
                                                                                    fun h => q16) (Tropic.fork Mist.kit 14 (fun h => q15) fun h => q17))) }
                                                                                  have q19 := Tropic.spot_intro Mist.kit q18 2 (Real.log r) 27 rfl rfl
                                                                                  have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q18 3 q6 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 4 q4 27 rfl rfl) _ _ q19
                                                                                    (Tropic.Op.subRow Mist.kit (Real.log r) q4)
                                                                                  have q21 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q18 5 _ 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 4 q4 27 rfl rfl) _ _
                                                                                    (Tropic.spot_intro Mist.kit q18 6 q9 27 rfl rfl) (Tropic.Op.subRow Mist.kit q9 q4)
                                                                                  have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q20) _ q21
                                                                                  have q23 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q18 0 _ 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 1 q5 27 rfl rfl) _ _ q19
                                                                                    (Tropic.Op.subRow Mist.kit (Real.log r) q5)
                                                                                  have q24 := Tropic.spot_intro Mist.kit q18 7 (Real.log q11) 27 rfl rfl
                                                                                  have q25 := Tropic.Lin.radd _ _ _ _ q24 _ _ (Tropic.spot_intro Mist.kit q18 6 q9 27 rfl rfl) _ _ (@Tropic.spot_intro _ q18 8 _ 27 rfl rfl) rfl
                                                                                  have q26 := Tropic.spot_intro Mist.kit q18 9 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) q9) q13) 27 rfl rfl
                                                                                  have q27 := Tropic.spot_intro Mist.kit q18 8 (Tropic.Op.add Mist.kit (Real.log q11) q9) 27 rfl rfl
                                                                                  have q28 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) q9) q13
                                                                                  have q29 := Tropic.Lin.radd _ _ _ _ q26 _ _ (Tropic.spot_intro Mist.kit q18 10 q13 27 rfl rfl) _ _ q27 q28
                                                                                  have q30 := Tropic.Lin.rzPlus _ _ _ q25 _ (Tropic.Lin.rzNeg _ _ _ q29)
                                                                                  have q31 := Tropic.spot_intro Mist.kit q18 12 (Real.log q14) 27 rfl rfl
                                                                                  have q32 := Mist.Rule.eq_log _ q14 (@World.loss_ultra _ qi1 2)
                                                                                  have q33 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.req _ _ _ _ q24 _ _ q31 q32)
                                                                                  have q34 := Tropic.spot_intro Mist.kit q18 11 (Tropic.Op.sub Mist.kit q5 q13) 27 rfl rfl
                                                                                  have q35 := Tropic.Lin.radd _ _ _ _ q34 _ _ (Tropic.spot_intro Mist.kit q18 10 q13 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 1 q5 27 rfl rfl)
                                                                                    (Tropic.Op.subRow Mist.kit q5 q13)
                                                                                  have q36 := Tropic.Lin.rzPlus _ _ _ q30 _ (Tropic.Lin.rzPlus _ _ _ q35 _ q33)
                                                                                  have q37 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q23 _ q22) _ q36
                                                                                  have q43 := fun (q41 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit r q7)) => have q42 := (@Iff.mpr _ (Tropic.Good Mist.kit true true
                                                                                    (Tropic.Op.sub Mist.kit r q7)) (Tropic.Op.leSub Mist.kit r q7) q41 :); (Iff.mp (Tropic.Op.ltNot Mist.kit q7 r) hq q42 :)
                                                                                  have q44 := Mist.Rule.bridge_pn r q7 false q43 (@And.left _ _ (@Model.rho_basic _ w Q))
                                                                                  have q46 := Tropic.Step.of_zero Mist.kit (Real.log q14) true Real.log_one
                                                                                  have q50 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q18 15 q17 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 14 q15 27 rfl rfl) _ _
                                                                                    (Tropic.spot_intro Mist.kit q18 6 q9 27 rfl rfl) (Tropic.Op.subRow Mist.kit q9 q15)
                                                                                  have q51 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q18 13 q16 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 14 q15 27 rfl rfl) _ _ q19
                                                                                    (Tropic.Op.subRow Mist.kit (Real.log r) q15)
                                                                                  have q52 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q51) _ q50
                                                                                  have q53 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q23 _ q52) _ q36
                                                                                  have q60 := @Iff.mp (q2 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q14)) (Tropic.Op.leSub Mist.kit q2 q14) (@And.left _ _ (@And.right _ _
                                                                                    (@Model.rho_basic _ w _)))
                                                                                  have q61 := Mist.Rule.eq_sign _ q14 true (@World.loss_ultra _ qi1 2)
                                                                                  have q67 := Mist.Rule.eq_sign _ q14 false (@World.loss_ultra _ qi1 2)
                                                                                  have q69 := @Iff.mp (q7 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 q14)) (Tropic.Op.leSub Mist.kit q7 q14) (@And.left _ _ (@And.right _ _
                                                                                    (@Model.rho_basic _ w Q)))
                                                                                  have q71 := fun (q68 : ¬Tropic.Good Mist.kit true false q14) => Mist.Rule.bridge_np q7 q14 true q69 q68 (@And.left _ _ (@Model.rho_basic _ w Q))
                                                                                  have q72 := @Iff.mpr (Tropic.Good Mist.kit true false q11) (Tropic.Good Mist.kit true false q14) q67 (Classical.byContradiction q71)
                                                                                  have q100 := fun (q98 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit r q3)) => have q99 := (@Iff.mpr _ (Tropic.Good Mist.kit true true
                                                                                    (Tropic.Op.sub Mist.kit r q3)) (Tropic.Op.leSub Mist.kit r q3) q98 :); (Iff.mp (Tropic.Op.ltNot Mist.kit q3 r) hp q99 :)
                                                                                  have q108 := fun (q1 : ¬q2 < r) => have q39 := (fun (q38 : ¬Tropic.Op.le Mist.kit r q2) => q1 (Iff.mpr (Tropic.Op.ltNot Mist.kit q2 r) q38) :);
                                                                                    have q40 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit r q2)) (Tropic.Op.leSub Mist.kit r q2) (Classical.byContradiction q39) :);
                                                                                    have q45 := (Tropic.Lin.ofGood _ _ true q6 true _ _ (@Tropic.spot_intro _ q18 0 _ 27 rfl rfl) (Mist.Rule.bridge_lr r q2 false q40 q44) :);
                                                                                    have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) q45 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))
                                                                                    (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q31 q46) :); have q48 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q37) _ q47 :);
                                                                                    have q54 := (Tropic.Lin.ofGood _ _ true q16 true _ _ (@Tropic.spot_intro _ q18 0 _ 27 rfl rfl) (Mist.Rule.bridge_lr r q2 false q40 q44) :);
                                                                                    have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) q54 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))
                                                                                    (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q31 q46) :); have q56 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q53) _ q55 :); have q65 := (fun
                                                                                    (q59 : Tropic.Good Mist.kit false false q11) => have q62 := (@Iff.mp (Tropic.Good Mist.kit true true q11) (Tropic.Good Mist.kit true true q14) q61
                                                                                    (Tropic.Step.of_zero Mist.kit q11 true q59) :); have q63 := (Mist.Rule.bridge_nn r q2 true q40 (Mist.Rule.bridge_nn q2 q14 true q60 q62) :);
                                                                                    (Mist.Rule.bridge_pn r q7 false q43 (@And.left _ _ (@Model.rho_basic _ w Q)) q63 :) :); have q76 := (fun (q66 : Tropic.Good Mist.kit false false q8) =>
                                                                                    have q73 := (Tropic.Step.prod_sign _ _ _ q12 rfl _ _ q72 (Tropic.Step.of_zero _ _ true q66) :); have q74 := (Mist.Rule.bridge_nn q2 q12 true (@Iff.mp _ _
                                                                                    (@Tropic.Op.leSub _ q2 q12) (@And.left _ _ (@Model.rho_sub_rules _ w P Q))) q73 :); (Mist.Rule.bridge_pn r q7 false q43 (@And.left _ _
                                                                                    (@Model.rho_basic _ w Q)) (Mist.Rule.bridge_nn r q2 true q40 q74) :) :); have q77 := (Tropic.Step.prod_nz Mist.kit q11 q8 q12 (@Eq.refl ℝ q12) q65 q76 :);
                                                                                    have q78 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) q9) q13) false
                                                                                    (Mist.Rule.log_mul _ _ _ rfl q77) :); have q81 := (fun (q79 : Tropic.Good Mist.kit true true q2) => Mist.Rule.bridge_pn r q7 false q43 (@And.left _ _
                                                                                    (@Model.rho_basic _ w Q)) (Mist.Rule.bridge_nn r q2 true q40 q79) :); have q82 := (Mist.Rule.bridge_lr q2 q12 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q12)
                                                                                    (@And.left _ _ (@Model.rho_sub_rules _ w P Q))) q81 :); have q83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 9))
                                                                                    (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q26 q78) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Lin.ofGood _ _ true q16 true _ _ q34 q82) :);
                                                                                    have q92 := (fun (q49 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q8 q3)) => have q57 := (Mist.Rule.bridge_eq _ _
                                                                                    (Tropic.Op.maxComp Mist.kit q3 q7 q49) :); have q58 := (Tropic.Lin.ofGood Mist.kit q18 true q16 true q17 (Tropic.Pack.spot (Nat.pow 27 15))
                                                                                    (Tropic.spot_intro Mist.kit q18 15 q17 27 rfl rfl) (Tropic.Step.of_zero Mist.kit q17 true q57) :); have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                                    (Tropic.Pack.spot (Nat.pow 27 15))) q58 _ q83 :); have q86 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q3 q7 q49) :); have q90 := (fun
                                                                                    (q85 : Tropic.Good Mist.kit true true q7) => have q87 := (Tropic.Step.prod_sign _ _ q8 q12 rfl _ true q72 (Mist.Rule.bridge_nn q8 q7 true q86 q85) :);
                                                                                    have q88 := (Mist.Rule.bridge_nn q2 q12 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q12) (@And.left _ _ (@Model.rho_sub_rules _ w P Q))) q87 :);
                                                                                    (Mist.Rule.bridge_pn r q7 false q43 (@And.left _ _ (@Model.rho_basic _ w Q)) (Mist.Rule.bridge_nn r q2 true q40 q88) :) :);
                                                                                    (Tropic.Lin.finish Mist.kit q18 true q16 true (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.spot_intro Mist.kit q18 13 q16 27 rfl rfl) (Tropic.Pack.plus
                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot
                                                                                    (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                    (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus
                                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.spot (Nat.pow 27 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))))
                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 6)))
                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9))
                                                                                    (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                    (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.swap
                                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                    (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                    (Nat.pow 27 15))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))))))
                                                                                    (Tropic.Lin.plus _ _ _ _ _ q56 _ q84) 0 (@Tropic.checked _ q18 _ 27 rfl rfl) (Mist.Rule.bridge_s r q7 false q43 q90) :) :);
                                                                                    have q93 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q92) :); have q94 := (Tropic.Step.of_zero Mist.kit
                                                                                    (Tropic.Op.sub Mist.kit q9 q4) true q93 :); have q95 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ (@Tropic.spot_intro _ q18 5 _ 27 rfl rfl) q94 :);
                                                                                    have q96 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q26 q78) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                    (Nat.pow 27 11))) (Tropic.Lin.ofGood _ _ true q6 true _ _ q34 q82) :); have q97 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                    (Nat.pow 27 5))) q95 _ q96 :); have q102 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q92) :); have q106 := (fun
                                                                                    (q101 : Tropic.Good Mist.kit true true q3) => have q103 := (Tropic.Step.prod_sign _ _ q8 q12 rfl _ true q72 (Mist.Rule.bridge_nn q8 q3 true q102 q101) :);
                                                                                    have q104 := (Mist.Rule.bridge_nn q2 q12 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q12) (@And.left _ _ (@Model.rho_sub_rules _ w P Q))) q103 :);
                                                                                    (Mist.Rule.bridge_pn r q7 false q43 (@And.left _ _ (@Model.rho_basic _ w Q)) (Mist.Rule.bridge_nn r q2 true q40 q104) :) :);
                                                                                    (Tropic.Lin.finish Mist.kit q18 true q6 true (Tropic.Pack.spot (Nat.pow 27 3)) (@Tropic.spot_intro _ _ 3 _ 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1)))
                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                       (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                       (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))))) (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap
                                                                                       (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot
                                                                                       (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                       (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                       (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))
                                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))))) (Tropic.Lin.plus _ _ _ _ _ q48 _ q97) 0
                                                                                       (@Tropic.checked _ q18 _ 27 rfl rfl) (Mist.Rule.bridge_s r q3 false q100 q106) :)
                                                                                  exact Classical.byContradiction q108))
  simpa using e

end Geo
end OAI.NumberTheory.RankCircuits.EC
