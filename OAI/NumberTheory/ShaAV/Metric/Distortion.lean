-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.ShaAV.Metric.Forms
public import OAI.NumberTheory.ShaAV.Metric.Product
import OAI.NumberTheory.ShaAV.Metric.Poly

/-!
# Distortion for maps given by homogeneous coordinates

Suppose a map is given by a basepoint-free system. The factor of
distortion comparing naive metrics is bounded adelically and
locally constant in the nonarchimedean setting. Also the map on points is
Lipschitz for chordal distance.

The proof compares two points via aligned representatives and polynomial
estimates. The key input is the lower bound for the system.
-/

public section
noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness

namespace SAV

namespace PV

variable (X : PV)

set_option maxHeartbeats 4000000 in
lemma exists_unit_align (w : World) (x y : X) :
    ∃ a b : ℂ, w.sup (a • X.coord x) = 1 ∧ w.sup (b • X.coord y) ≤ 1 ∧
      w.sup (a • X.coord x - b • X.coord y) ≤ X.chord w x y := by
  obtain ⟨c, hc, he⟩ := X.exists_align w x y
  obtain ⟨i, hi⟩ := X.exists_peak w x
  let a := (X.coord x i)⁻¹
  have ha : w.v a * X.size w x = 1 := by unfold a; (set_option backward.isDefEq.respectTransparency false in
                                                    let q2 := DFunLike.coe (World.v w) (X.coord x i)⁻¹
                                                    let q3 := size X w x
                                                    let q4 := q2 * q3
                                                    let q5 := Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)
                                                    let q6 := Tropic.Op.mul Mist.kit q2 q3
                                                    let q7 := Real.log q6
                                                    let q8 := Tropic.Op.sub Mist.kit q5 q7
                                                    let q9 := Tropic.Step.one Mist.kit
                                                    let q10 := Tropic.Op.sub Mist.kit q7 (Real.log q9)
                                                    let q11 := DFunLike.coe (World.v w) (X.coord x i)
                                                    let q12 := Tropic.Op.inv Mist.kit q11
                                                    let q13 : (Tropic.Basis Mist.kit) := { base := 21, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log q3)
                                                                                             (Tropic.fork Mist.kit 2 (fun h => q5) (Tropic.fork Mist.kit 3 (fun h => q8) fun h => q7))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5
                                                      (fun h => q10) fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q11) (Tropic.fork Mist.kit 8 (fun h => Real.log q12) fun h => Tropic.Step.zero Mist.kit))) }
                                                    have q14 := Tropic.spot_intro Mist.kit q13 0 (Real.log q2) 21 rfl rfl
                                                    have q15 := Tropic.spot_intro Mist.kit q13 1 (Real.log q3) 21 rfl rfl
                                                    have q16 := Tropic.Lin.radd _ _ _ _ q14 _ _ q15 _ _ (Tropic.spot_intro Mist.kit q13 2 q5 21 rfl rfl) (@Eq.refl ℝ q5)
                                                    have q17 := Tropic.Lin.radd Mist.kit q13 q8 (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.spot_intro Mist.kit q13 3 q8 21 rfl rfl) q7 (Tropic.Pack.spot (Nat.pow 21 4))
                                                      (Tropic.spot_intro Mist.kit q13 4 q7 21 rfl rfl) q5 (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro Mist.kit q13 2 q5 21 rfl rfl) (Tropic.Op.subRow Mist.kit q5 q7)
                                                    have q18 := Tropic.spot_intro Mist.kit q13 6 (Real.log q9) 21 rfl rfl
                                                    have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q13 5 q10 21 rfl rfl) _ _ q18 _ _ (Tropic.spot_intro Mist.kit q13 4 q7 21 rfl rfl) (Tropic.Op.subRow Mist.kit q7
                                                      (Real.log q9))
                                                    have q20 := Tropic.Lin.rzPlus Mist.kit q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 21 2)))) q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))) q19
                                                    have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ q20
                                                    have q22 := Tropic.spot_intro Mist.kit q13 7 (Real.log q11) 21 rfl rfl
                                                    have q23 := Tropic.Lin.req _ _ _ _ q22 _ _ q15 (Mist.Rule.eq_log _ _ (Peak.eq hi))
                                                    have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q13 _ _ (@Tropic.spot_intro _ q13 8 _ 21 rfl rfl) _ _ q22 _ _ (@Tropic.spot_intro _ q13 9 _ 21 rfl rfl) (@Mist.Rule.log_inv q11)) _
                                                      (@Tropic.Lin.req _ q13 _ _ q14 _ _ (@Tropic.spot_intro _ q13 8 _ 21 rfl rfl) (@Mist.Rule.eq_log q2 q12 (@Mist.Abs.inv _ _ _ _)))
                                                    have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q23) _ q24
                                                    have q26 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q25)
                                                    have q27 := Tropic.spot_intro Mist.kit q13 9 (Tropic.Step.zero Mist.kit) 21 rfl rfl
                                                    have q28 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                                                    have q29 := Tropic.Lin.plus _ _ _ _ _ q26 (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q27 q28)
                                                    have q31 := Tropic.Step.inv_good Mist.kit q11 q12 rfl true true
                                                    have q32 := @Mist.Abs.inv ℂ Complex.instField (World.v w) (X.coord x i)
                                                    have q35 := @Iff.mp (1 ≤ q3) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q9 q3)) (Tropic.Op.leSub Mist.kit q9 q3) (one_le_size X w x)
                                                    have q37 := fun (q30 : Tropic.Good Mist.kit false false q2) => have q33 := (@Iff.mp (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q12)
                                                      (Mist.Rule.eq_sign _ _ true q32) (Tropic.Step.of_zero Mist.kit q2 true q30) :); have q34 := (@Iff.mp (Tropic.Good Mist.kit true true q11) (Tropic.Good Mist.kit true true q3)
                                                      (Mist.Rule.eq_sign _ _ true (Peak.eq hi)) (Iff.mp q31 q33) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q9 q3 true q35 q34) :)
                                                    have q40 := fun (q38 : Tropic.Good Mist.kit false false q3) => have q39 := (Mist.Rule.bridge_nn q9 q3 true q35 (Tropic.Step.of_zero Mist.kit q3 true q38) :); (Tropic.Step.pos_one _ q39 :)
                                                    have q41 := Tropic.Step.prod_nz Mist.kit q2 q3 q6 rfl q37 q40
                                                    have q42 := Tropic.Step.of_zero Mist.kit q8 true (Mist.Rule.log_mul _ _ _ rfl q41)
                                                    have q43 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro Mist.kit q13 3 q8 21 rfl rfl) q42
                                                    have q44 := Tropic.Step.of_zero Mist.kit (Real.log q9) true Real.log_one
                                                    have q45 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) q43 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))
                                                      (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q18 q44)
                                                    let q47 := Tropic.Op.sub Mist.kit q6 q9
                                                    have q50 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q13 _ (@Tropic.Lin.radd _ q13 _ _ (@Tropic.spot_intro _ q13 8 _ 21 rfl rfl) _ _ q22 _ _ q27 (@Mist.Rule.log_inv q11))) _
                                                      (@Tropic.Lin.rzNeg _ q13 _ (@Tropic.Lin.req _ q13 _ _ q14 _ _ (@Tropic.spot_intro _ q13 8 _ 21 rfl rfl) (@Mist.Rule.eq_log q2 q12 q32)))
                                                    have q51 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q13 _ q16 _ (@Tropic.Lin.rzPlus _ q13 _ (@Tropic.Lin.rzNeg _ q13 _ q17) _ (@Tropic.Lin.rzNeg _ q13 _ q19))) _
                                                      (Tropic.Lin.rzPlus _ _ _ q23 _ q50)
                                                    have q52 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                                                    have q53 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q51) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q27 q52)
                                                    have q54 := Tropic.Step.of_zero Mist.kit q8 false (Mist.Rule.log_mul _ _ _ rfl q41)
                                                    have q55 := Tropic.Lin.ofGood Mist.kit q13 true q10 false q8 (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.spot_intro Mist.kit q13 3 q8 21 rfl rfl) q54
                                                    have q56 := Tropic.Step.of_zero Mist.kit (Real.log q9) false Real.log_one
                                                    have q57 := Tropic.Lin.plus Mist.kit q13 true q10 (Tropic.Pack.spot (Nat.pow 21 3)) q55 (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q18 q56)
                                                    have q59 := fun (q49 : ¬Tropic.Good Mist.kit true true q10) => Tropic.Lin.finish Mist.kit q13 true q10 true (Tropic.Pack.spot (Nat.pow 21 5))
                                                      (Tropic.spot_intro Mist.kit q13 5 q10 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                      (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                      (Nat.pow 21 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8))
                                                      (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 21 8)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 6))))
                                                      (Tropic.Lin.plus _ _ _ _ _ q53 _ q57) 0 (@Tropic.checked _ q13 _ 21 rfl rfl) q49
                                                    have q61 := fun (q48 : ¬Tropic.Good Mist.kit true true q47) => Mist.Rule.bridge_s _ _ false q48 (Tropic.Step.pos_one Mist.kit) (Classical.byContradiction q59)
                                                    have q66 := Tropic.Step.inv_good Mist.kit q11 q12 rfl true false
                                                    have q67 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (X.coord x i)
                                                    have q68 := @Iff.mpr (Tropic.Good Mist.kit true false q2) (Tropic.Good Mist.kit true false q12) (Mist.Rule.eq_sign _ _ false q32) (Iff.mpr q66 (And.left q67))
                                                    have q69 := @Iff.mp (Tropic.Good Mist.kit true false q11) (Tropic.Good Mist.kit true false q3) (Mist.Rule.eq_sign _ _ false (Peak.eq hi)) (And.left q67)
                                                    have q70 := Tropic.Step.prod_sign _ _ _ q6 (@Eq.refl ℝ q6) _ _ q68 q69
                                                    have q72 := fun (q65 : Tropic.Good Mist.kit true true q6) => Tropic.Step.prod_nz Mist.kit q2 q3 q6 (@Eq.refl ℝ q6) q37 q40 (Tropic.Step.sign_zero _ _ q70 q65)
                                                    have q74 := fun (q1 : ¬q4 = 1) => have q64 := (fun (q46 : Tropic.Good Mist.kit true false q47) => have q62 := (Tropic.Step.sign_zero _ _ q46 (Classical.byContradiction q61) :);
                                                      have q63 := (@Iff.mpr (q4 = 1) (Tropic.Good Mist.kit false false q47) (Tropic.Op.eqSub Mist.kit q6 q9) q62 :); (q1 q63 :) :);
                                                      (Tropic.Lin.finish Mist.kit q13 true q10 false (Tropic.Pack.spot (Nat.pow 21 5)) (@Tropic.spot_intro _ _ 5 _ 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))))
                                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                         (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))))) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q45) 0 (@Tropic.checked _ q13 _ 21 rfl rfl) (Mist.Rule.bridge_sr q6 q9 false q64 q72) :)
                                                    exact Classical.byContradiction q74)
  refine ⟨a, a*c, ?_, ?_, ?_⟩
  · (set_option backward.isDefEq.respectTransparency false in
     let q2 := World.sup w (a • X.coord x)
     let q3 := Real.log q2
     let q4 := Tropic.Step.one Mist.kit
     let q5 := Tropic.Op.sub Mist.kit q3 (Real.log q4)
     let q6 := DFunLike.coe (World.v w) a
     let q7 := size X w x
     let q8 := Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)
     let q9 := Tropic.Op.mul Mist.kit q6 q7
     let q10 := Real.log q9
     let q11 := Tropic.Op.sub Mist.kit q8 q10
     let q12 := World.sup w (X.coord x)
     let q13 := Tropic.Op.mul Mist.kit q6 q12
     let q14 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q12)) (Real.log q13)
     let q15 : (Tropic.Basis Mist.kit) := { base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q5) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => q3)) (Tropic.fork Mist.kit 3
                                              (fun h => Real.log q6) (Tropic.fork Mist.kit 4 (fun h => Real.log q7) fun h => q8))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => q11) (Tropic.fork Mist.kit 7 (fun h => q10)
       fun h => Real.log q12)) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q6) (Real.log q12)) (Tropic.fork Mist.kit 10 (fun h => q14) fun h => Real.log q13))) }
     have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q15 6 q11 25 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q15 7 q10 25 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q15 5 q8 25 rfl rfl) (Tropic.Op.subRow Mist.kit q8 q10)
     have q17 := Tropic.spot_intro Mist.kit q15 1 (Real.log q4) 25 rfl rfl
     have q18 := Tropic.Lin.req _ _ _ _ (Tropic.spot_intro Mist.kit q15 7 q10 25 rfl rfl) _ _ q17 (Mist.Rule.eq_log _ q4 ha)
     have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ q18
     have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q15 0 q5 25 rfl rfl) _ _ q17 _ _ (Tropic.spot_intro Mist.kit q15 2 q3 25 rfl rfl) (Tropic.Op.subRow Mist.kit q3 (Real.log q4))
     have q21 := Tropic.spot_intro Mist.kit q15 3 (Real.log q6) 25 rfl rfl
     have q22 := Tropic.spot_intro Mist.kit q15 4 (Real.log q7) 25 rfl rfl
     have q23 := Tropic.Lin.radd _ _ _ _ q21 _ _ q22 _ _ (Tropic.spot_intro Mist.kit q15 5 q8 25 rfl rfl) rfl
     have q24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q20 _ q23) _ q19
     have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q15 _ (@Tropic.Lin.radd _ q15 _ _ q21 _ _ (@Tropic.spot_intro _ q15 8 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ q15 9 _ 25 rfl rfl) rfl)) _ (@Tropic.Lin.radd _ q15 q14 _
       (@Tropic.spot_intro _ q15 10 q14 25 rfl rfl) _ _ (@Tropic.spot_intro _ q15 11 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ q15 9 _ 25 rfl rfl) (@Tropic.Op.subRow _ _ _))
     have q26 := @World.sup_smul w _ (@Finite.of_fintype X.ι X.fin) a (X.coord x)
     have q27 := Tropic.Lin.req _ _ _ _ (Tropic.spot_intro Mist.kit q15 2 q3 25 rfl rfl) _ _ (@Tropic.spot_intro _ q15 11 _ 25 rfl rfl) (Mist.Rule.eq_log _ _ q26)
     have q28 := Tropic.spot_intro Mist.kit q15 8 (Real.log q12) 25 rfl rfl
     have q29 := Tropic.Lin.req _ _ _ _ q28 _ _ q22 (Mist.Rule.eq_log _ _ (sup_coord X w x))
     have q30 := Tropic.Lin.rzPlus _ _ _ q25 _ (Tropic.Lin.rzPlus _ _ _ q27 _ q29)
     have q31 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q30)
     let q34 := DFunLike.coe (World.v w) (X.coord x i)
     have q35 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q34 q7)) (Tropic.Op.leSub Mist.kit q34 q7) (@And.left _ _ (@le_size' X w x i))
     have q36 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (X.coord x i)
     have q38 := fun (q33 : ¬Tropic.Good Mist.kit true false q7) => Mist.Rule.bridge_np q34 q7 true q35 q33 (And.left q36)
     have q41 := fun (q32 : Tropic.Good Mist.kit false false q6) => have q39 := (Tropic.Step.prod_sign _ _ _ q9 rfl _ _ (Tropic.Step.of_zero Mist.kit q6 true q32) (Classical.byContradiction q38) :); have q40 := (@Iff.mp
       (Tropic.Good Mist.kit true true q9) (Tropic.Good Mist.kit true true q4) (Mist.Rule.eq_sign _ q4 true ha) q39 :); (Tropic.Step.pos_one _ q40 :)
     have q43 := @Mist.Abs.inv ℂ Complex.instField (World.v w) (X.coord x i)
     have q44 := Tropic.Step.inv_good Mist.kit q34 (Tropic.Op.inv Mist.kit q34) rfl true false
     have q45 := @Iff.mpr (Tropic.Good Mist.kit true false q6) (Tropic.Good Mist.kit true false (Tropic.Op.inv Mist.kit q34)) (Mist.Rule.eq_sign _ _ false q43) (Iff.mpr q44 (And.left q36))
     have q48 := fun (q42 : Tropic.Good Mist.kit false false q7) => have q46 := (Tropic.Step.prod_sign _ _ _ q9 (@Eq.refl ℝ q9) _ _ q45 (Tropic.Step.of_zero Mist.kit q7 true q42) :); have q47 := (@Iff.mp (Tropic.Good Mist.kit true true q9)
       (Tropic.Good Mist.kit true true q4) (Mist.Rule.eq_sign _ q4 true ha) q46 :); (Tropic.Step.pos_one _ q47 :)
     have q49 := Tropic.Step.prod_nz Mist.kit q6 q7 q9 rfl q41 q48
     have q50 := Tropic.Step.of_zero Mist.kit q11 false (Mist.Rule.log_mul _ _ _ rfl q49)
     have q51 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro Mist.kit q15 6 q11 25 rfl rfl) q50
     have q56 := fun (q52 : Tropic.Good Mist.kit false false q12) => have q53 := (@Iff.mp (Tropic.Good Mist.kit true true q12) (Tropic.Good Mist.kit true true q7) (Mist.Rule.eq_sign _ _ true (sup_coord X w x))
       (Tropic.Step.of_zero Mist.kit q12 true q52) :); have q54 := (Tropic.Step.prod_sign _ _ _ q9 (@Eq.refl ℝ q9) _ _ q45 q53 :); have q55 := (@Iff.mp (Tropic.Good Mist.kit true true q9) (Tropic.Good Mist.kit true true q4)
       (Mist.Rule.eq_sign _ q4 true ha) q54 :); (Tropic.Step.pos_one _ q55 :)
     have q57 := Tropic.Step.prod_nz Mist.kit q6 q12 q13 rfl q41 q56
     have q58 := Tropic.Step.of_zero Mist.kit q14 true (Mist.Rule.log_mul _ _ _ rfl q57)
     have q59 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro Mist.kit q15 10 q14 25 rfl rfl) q58
     have q60 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 6)) q51 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) q59
     let q62 := Tropic.Op.sub Mist.kit q2 q4
     have q65 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q15 _ _ q21 _ _ q28 _ _ (@Tropic.spot_intro _ q15 9 _ 25 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg _ q15 _ (@Tropic.Lin.radd _ q15 q14 _
       (Tropic.spot_intro Mist.kit q15 10 q14 25 rfl rfl) _ _ (@Tropic.spot_intro _ q15 11 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ q15 9 _ 25 rfl rfl) (@Tropic.Op.subRow _ _ _)))
     have q66 := Tropic.Lin.rzPlus _ _ _ q65 _ (@Tropic.Lin.rzPlus _ q15 _ (@Tropic.Lin.rzNeg _ q15 _ q27) _ (@Tropic.Lin.rzNeg _ q15 _ q29))
     have q67 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q15 _ (@Tropic.Lin.rzPlus _ q15 _ (@Tropic.Lin.rzNeg _ q15 _ q20) _ (@Tropic.Lin.rzNeg _ q15 _ q23)) _ (@Tropic.Lin.rzPlus _ q15 _ q16 _ (@Tropic.Lin.rzNeg _ q15 _ q18))) _ q66
     have q68 := Tropic.Step.of_zero Mist.kit q11 true (Mist.Rule.log_mul _ _ _ rfl q49)
     have q69 := Tropic.Lin.ofGood Mist.kit q15 true q5 true q11 (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.spot_intro Mist.kit q15 6 q11 25 rfl rfl) q68
     have q70 := Tropic.Step.of_zero Mist.kit q14 false (Mist.Rule.log_mul _ _ _ rfl q57)
     have q71 := Tropic.Lin.ofGood Mist.kit q15 true q5 false q14 (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.spot_intro Mist.kit q15 10 q14 25 rfl rfl) q70
     have q72 := Tropic.Lin.plus Mist.kit q15 true q5 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))) q69 (Tropic.Pack.spot (Nat.pow 25 10)) q71
     have q73 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q67) _ q72
     have q75 := fun (q64 : ¬Tropic.Good Mist.kit true true q5) => Tropic.Lin.finish Mist.kit q15 true q5 true (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.spot_intro Mist.kit q15 0 q5 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))) (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))))))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.spot (Nat.pow 25 10)))) q73 0 (@Tropic.checked _ q15 _ 25 rfl rfl) q64
     have q77 := fun (q63 : ¬Tropic.Good Mist.kit true true q62) => Mist.Rule.bridge_s _ _ false q63 (Tropic.Step.pos_one Mist.kit) (Classical.byContradiction q75)
     have q82 := @Iff.mpr (Tropic.Good Mist.kit true false q12) (Tropic.Good Mist.kit true false q7) (Mist.Rule.eq_sign _ _ false (sup_coord X w x)) (Classical.byContradiction q38)
     have q83 := Tropic.Step.prod_sign _ _ _ q13 (@Eq.refl ℝ q13) _ _ q45 q82
     have q86 := fun (q81 : Tropic.Good Mist.kit true true q2) => have q84 := (@Iff.mp (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q13) (Mist.Rule.eq_sign _ _ true q26) q81 :);
       (Tropic.Step.prod_nz Mist.kit q6 q12 q13 (@Eq.refl ℝ q13) q41 q56 (Tropic.Step.sign_zero _ _ q83 q84) :)
     have q88 := fun (q1 : ¬q2 = 1) => have q80 := (fun (q61 : Tropic.Good Mist.kit true false q62) => have q78 := (Tropic.Step.sign_zero _ _ q61 (Classical.byContradiction q77) :); have q79 := (@Iff.mpr (q2 = 1)
       (Tropic.Good Mist.kit false false q62) (Tropic.Op.eqSub Mist.kit q2 q4) q78 :); (q1 q79 :) :);
       (Tropic.Lin.finish Mist.kit q15 true q5 false (Tropic.Pack.spot (Nat.pow 25 0)) (@Tropic.spot_intro _ _ 0 _ 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 4)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 25 5))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot
          (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))) (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))))
          (Tropic.Lin.plus _ _ _ _ _ q31 _ q60) 0 (@Tropic.checked _ q15 _ 25 rfl rfl) (Mist.Rule.bridge_sr q2 q4 false q80 q86) :)
     exact Classical.byContradiction q88)
  · (set_option backward.isDefEq.respectTransparency false in
     let q2 := World.sup w ((a * c) • X.coord y)
     let q3 := Real.log q2
     let q4 := Tropic.Step.one Mist.kit
     let q5 := Tropic.Op.sub Mist.kit q3 (Real.log q4)
     let q6 := DFunLike.coe (World.v w) a
     let q7 := Real.log q6
     let q8 := size X w x
     let q9 := Real.log q8
     let q10 := Tropic.Op.add Mist.kit q7 q9
     let q11 := Tropic.Op.mul Mist.kit q6 q8
     let q12 := Tropic.Op.sub Mist.kit q10 (Real.log q11)
     let q13 := DFunLike.coe (World.v w) c
     let q14 := size X w y
     let q15 := Tropic.Op.add Mist.kit (Real.log q13) (Real.log q14)
     let q16 := Tropic.Op.mul Mist.kit q13 q14
     let q17 := Real.log q16
     let q18 := Tropic.Op.sub Mist.kit q15 q17
     let q19 := DFunLike.coe (World.v w) (a * c)
     let q20 := World.sup w (X.coord y)
     let q21 := Tropic.Op.mul Mist.kit q19 q20
     let q22 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q20)) (Real.log q21)
     let q23 := Tropic.Op.mul Mist.kit q6 q13
     let q24 := Real.log q23
     let q25 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q7 (Real.log q13)) q24
     let q26 : (Tropic.Basis Mist.kit) := { base := 45, env := Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q4) (Tropic.fork Mist.kit 2 (fun h => q3)
                                              (Tropic.fork Mist.kit 3 (fun h => q7) fun h => q9))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => q10) (Tropic.fork Mist.kit 6 (fun h => q12) fun h => Real.log q11))
                                              (Tropic.fork Mist.kit 8 (fun h => Real.log q13) (Tropic.fork Mist.kit 9 (fun h => Real.log q14) fun h => q15)))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11
       (fun h => q18) fun h => q17) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit q17 q9) (Tropic.fork Mist.kit 14 (fun h => Real.log q19) fun h => Real.log q20))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 16 (fun h =>
       Tropic.Op.add Mist.kit (Real.log q19) (Real.log q20)) (Tropic.fork Mist.kit 17 (fun h => q22) fun h => Real.log q21)) (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.add Mist.kit q7 (Real.log q13)) (Tropic.fork Mist.kit 20 (fun h =>
       q25) fun h => q24)))) }
     have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q26 3 q7 45 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q26 4 q9 45 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q26 5 q10 45 rfl rfl) (@Eq.refl ℝ q10)
     have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q26 6 q12 45 rfl rfl) _ _ (@Tropic.spot_intro _ q26 7 _ 45 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q26 5 q10 45 rfl rfl) (@Tropic.Op.subRow _ q10 _)
     have q29 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q27) _ q28
     have q30 := Tropic.spot_intro Mist.kit q26 1 (Real.log q4) 45 rfl rfl
     have q31 := Tropic.Lin.radd Mist.kit q26 q5 (Tropic.Pack.spot (Nat.pow 45 0)) (Tropic.spot_intro Mist.kit q26 0 q5 45 rfl rfl) (Real.log q4) (Tropic.Pack.spot (Nat.pow 45 1)) q30 q3 (Tropic.Pack.spot (Nat.pow 45 2))
       (Tropic.spot_intro Mist.kit q26 2 q3 45 rfl rfl) (Tropic.Op.subRow Mist.kit q3 (Real.log q4))
     have q32 := Tropic.Lin.rzNeg Mist.kit q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0)) (Tropic.Pack.spot (Nat.pow 45 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2)))) q31
     have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q26 _ (@Tropic.Lin.req _ q26 _ _ (@Tropic.spot_intro _ q26 7 _ 45 rfl rfl) _ _ q30 (@Mist.Rule.eq_log q11 q4 ha))) _ (@Tropic.Lin.rzNeg _ q26 _ (@Tropic.Lin.radd _ q26 _ _
       (@Tropic.spot_intro _ q26 8 _ 45 rfl rfl) _ _ (@Tropic.spot_intro _ q26 9 _ 45 rfl rfl) q15 _ (@Tropic.spot_intro _ q26 10 q15 45 rfl rfl) rfl))
     have q34 := Tropic.Lin.radd Mist.kit q26 q18 (Tropic.Pack.spot (Nat.pow 45 11)) (Tropic.spot_intro Mist.kit q26 11 q18 45 rfl rfl) q17 (Tropic.Pack.spot (Nat.pow 45 12)) (Tropic.spot_intro Mist.kit q26 12 q17 45 rfl rfl) q15
       (Tropic.Pack.spot (Nat.pow 45 10)) (Tropic.spot_intro Mist.kit q26 10 q15 45 rfl rfl) (Tropic.Op.subRow Mist.kit q15 q17)
     have q35 := Tropic.spot_intro Mist.kit q26 13 (Tropic.Op.sub Mist.kit q17 q9) 45 rfl rfl
     have q36 := Tropic.Lin.radd _ _ _ _ q35 _ _ (Tropic.spot_intro Mist.kit q26 4 q9 45 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q26 12 q17 45 rfl rfl) (Tropic.Op.subRow Mist.kit q17 q9)
     have q37 := Tropic.Lin.rzPlus _ _ _ q33 _ (Tropic.Lin.rzPlus _ _ _ q34 _ q36)
     have q38 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q32 _ q29) _ q37
     have q39 := @World.sup_smul w _ (@Finite.of_fintype X.ι X.fin) (a * c) (X.coord y)
     have q40 := Tropic.Lin.req _ _ _ _ (Tropic.spot_intro Mist.kit q26 2 q3 45 rfl rfl) _ _ (@Tropic.spot_intro _ q26 18 _ 45 rfl rfl) (Mist.Rule.eq_log _ _ q39)
     have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q26 _ (@Tropic.Lin.radd _ q26 q22 _ (@Tropic.spot_intro _ q26 17 q22 45 rfl rfl) _ _ (@Tropic.spot_intro _ q26 18 _ 45 rfl rfl) _ _ (@Tropic.spot_intro _ q26 16 _ 45 rfl rfl)
       (@Tropic.Op.subRow _ _ _))) _ (Tropic.Lin.rzNeg _ _ _ q40)
     have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q26 _ _ (@Tropic.spot_intro _ q26 14 _ 45 rfl rfl) _ _ (@Tropic.spot_intro _ q26 15 _ 45 rfl rfl) _ _ (@Tropic.spot_intro _ q26 16 _ 45 rfl rfl) rfl) _ q41
     have q43 := Tropic.spot_intro Mist.kit q26 8 (Real.log q13) 45 rfl rfl
     have q44 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q26 3 q7 45 rfl rfl) _ _ q43 _ _ (@Tropic.spot_intro _ q26 19 _ 45 rfl rfl) rfl
     have q45 := Tropic.spot_intro Mist.kit q26 19 (Tropic.Op.add Mist.kit q7 (Real.log q13)) 45 rfl rfl
     have q46 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q7 (Real.log q13)) q24
     have q47 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q26 20 q25 45 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q26 21 q24 45 rfl rfl) _ _ q45 q46
     have q48 := Tropic.Lin.rzPlus _ _ _ q44 _ (Tropic.Lin.rzNeg _ _ _ q47)
     have q49 := Tropic.spot_intro Mist.kit q26 14 (Real.log q19) 45 rfl rfl
     have q50 := @Mist.Abs.mul ℂ Complex.instField (World.v w) a c
     have q51 := Tropic.Lin.req Mist.kit q26 (Real.log q19) (Tropic.Pack.spot (Nat.pow 45 14)) q49 q24 (Tropic.Pack.spot (Nat.pow 45 21)) (Tropic.spot_intro Mist.kit q26 21 q24 45 rfl rfl) (Mist.Rule.eq_log _ _ q50)
     have q52 := Tropic.Lin.rzNeg Mist.kit q26 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21)))) q51
     have q53 := Tropic.spot_intro Mist.kit q26 15 (Real.log q20) 45 rfl rfl
     have q54 := Tropic.spot_intro Mist.kit q26 9 (Real.log q14) 45 rfl rfl
     have q55 := Tropic.Lin.req Mist.kit q26 (Real.log q20) (Tropic.Pack.spot (Nat.pow 45 15)) q53 (Real.log q14) (Tropic.Pack.spot (Nat.pow 45 9)) q54 (Mist.Rule.eq_log _ _ (sup_coord X w y))
     have q56 := Tropic.Lin.rzNeg Mist.kit q26 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 9)))) q55
     have q57 := Tropic.Lin.rzPlus _ _ _ q48 _ (Tropic.Lin.rzPlus _ _ _ q52 _ q56)
     have q58 := Tropic.Lin.rzPlus _ _ _ q38 _ (Tropic.Lin.rzPlus _ _ _ q42 _ q57)
     have q62 := @Mist.Abs.inv ℂ Complex.instField (World.v w) (X.coord x i)
     let q63 := DFunLike.coe (World.v w) (X.coord x i)
     have q64 := Tropic.Step.inv_good Mist.kit q63 (Tropic.Op.inv Mist.kit q63) rfl true false
     have q65 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (X.coord x i)
     have q66 := @Iff.mpr (Tropic.Good Mist.kit true false q6) (Tropic.Good Mist.kit true false (Tropic.Op.inv Mist.kit q63)) (Mist.Rule.eq_sign _ _ false q62) (Iff.mpr q64 (And.left q65))
     have q68 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q63 q8)) (Tropic.Op.leSub Mist.kit q63 q8) (@And.left _ _ (@le_size' X w x i))
     have q70 := fun (q67 : ¬Tropic.Good Mist.kit true false q8) => Mist.Rule.bridge_np q63 q8 true q68 q67 (And.left q65)
     have q71 := Tropic.Step.prod_sign _ _ _ q11 rfl _ _ q66 (Classical.byContradiction q70)
     have q72 := @Iff.mp (Tropic.Good Mist.kit true false q11) (Tropic.Good Mist.kit true false q4) (Mist.Rule.eq_sign _ q4 false ha) q71
     have q75 := @World.sup_nonneg w _ (@Finite.of_fintype X.ι X.fin) (X.coord y)
     have q87 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (a * c)
     have q92 := @Mist.Abs.basic ℂ Complex.instField (World.v w) c
     have q93 := @Iff.mp (Tropic.Good Mist.kit true false q20) (Tropic.Good Mist.kit true false q14) (Mist.Rule.eq_sign _ _ false (sup_coord X w y)) q75
     have q94 := Tropic.Step.prod_sign Mist.kit q13 q14 q16 (@Eq.refl ℝ q16) false false (And.left q92) q93
     have q131 := fun (q1 : ¬q2 ≤ 1) => have q61 := (fun (q60 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q4)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub _ q2 q4) q60) :); have q78 := (fun
       (q59 : Tropic.Good Mist.kit false false q6) => have q73 := (Tropic.Step.prod_sign _ _ q13 q23 rfl _ false (Tropic.Step.of_zero Mist.kit q6 true q59) (@And.left _ _ (@Mist.Abs.basic _ _ _ c)) :); have q74 := (@Iff.mpr
       (Tropic.Good Mist.kit true true q19) (Tropic.Good Mist.kit true true q23) (Mist.Rule.eq_sign _ _ true q50) q73 :); have q76 := (Tropic.Step.prod_sign Mist.kit q19 q20 q21 (@Eq.refl ℝ q21) true false q74 q75 :); have q77 := (@Iff.mpr
       (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q21) (Mist.Rule.eq_sign _ _ true q39) q76 :); (Mist.Rule.bridge_pn q2 q4 false q61 q72 q77 :) :); have q85 := (fun (q80 : Tropic.Good Mist.kit false false q13) =>
       have q81 := (Tropic.Step.prod_sign _ _ _ q23 rfl _ _ q66 (Tropic.Step.of_zero Mist.kit q13 true q80) :); have q82 := (@Iff.mpr (Tropic.Good Mist.kit true true q19) (Tropic.Good Mist.kit true true q23)
       (Mist.Rule.eq_sign _ _ true q50) q81 :); have q83 := (Tropic.Step.prod_sign Mist.kit q19 q20 q21 (@Eq.refl ℝ q21) true false q82 q75 :); have q84 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q21)
       (Mist.Rule.eq_sign _ _ true q39) q83 :); (Mist.Rule.bridge_pn q2 q4 false q61 q72 q84 :) :); have q91 := (fun (q86 : Tropic.Good Mist.kit false false q14) => have q88 := (@Iff.mpr (Tropic.Good Mist.kit true true q20)
       (Tropic.Good Mist.kit true true q14) (Mist.Rule.eq_sign _ _ true (sup_coord X w y)) (Tropic.Step.of_zero Mist.kit q14 true q86) :); have q89 := (Tropic.Step.prod_sign Mist.kit q19 q20 q21 (@Eq.refl ℝ q21) false true
       (And.left q87) q88 :); have q90 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q21) (Mist.Rule.eq_sign _ _ true q39) q89 :); (Mist.Rule.bridge_pn q2 q4 false q61 q72 q90 :) :); have q97 := (fun
       (q79 : Tropic.Good Mist.kit false false q8) => have q95 := (Mist.Rule.bridge_nn q16 q8 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q16 q8) hc) (Tropic.Step.of_zero Mist.kit q8 true q79) :); (Tropic.Step.prod_nz Mist.kit q13 q14 q16
       (@Eq.refl ℝ q16) q85 q91 (Tropic.Step.sign_zero _ _ q94 q95) :) :); have q98 := (Tropic.Step.prod_nz Mist.kit q6 q8 q11 rfl q78 q97 :); have q99 := (Tropic.Step.of_zero Mist.kit q12 true (Mist.Rule.log_mul _ _ _ rfl q98) :);
       have q100 := (Tropic.Lin.ofGood Mist.kit q26 true q5 true q12 (Tropic.Pack.spot (Nat.pow 45 6)) (Tropic.spot_intro Mist.kit q26 6 q12 45 rfl rfl) q99 :); have q101 := (Tropic.Step.prod_nz Mist.kit q13 q14 q16 rfl q85 q91 :);
       have q102 := (Tropic.Step.of_zero Mist.kit q18 true (Mist.Rule.log_mul _ _ _ rfl q101) :); have q103 := (Tropic.Lin.ofGood Mist.kit q26 true q5 true q18 (Tropic.Pack.spot (Nat.pow 45 11))
       (Tropic.spot_intro Mist.kit q26 11 q18 45 rfl rfl) q102 :); have q104 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6))) q100 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 11))) q103 :);
       have q105 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q58) _ q104 :); have q108 := (fun (q106 : Tropic.Good Mist.kit true true q16) => Tropic.Step.prod_nz Mist.kit q13 q14 q16 (@Eq.refl ℝ q16) q85 q91
       (Tropic.Step.sign_zero _ _ q94 q106) :); have q109 := (Mist.Rule.bridge_lr q16 q8 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q16 q8) hc) q108 :); have q113 := (fun (q110 : Tropic.Good Mist.kit false false q19) =>
       have q111 := (Tropic.Step.prod_sign Mist.kit q19 q20 q21 (@Eq.refl ℝ q21) true false (Tropic.Step.of_zero Mist.kit q19 true q110) q75 :); have q112 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q21)
       (Mist.Rule.eq_sign _ _ true q39) q111 :); (Mist.Rule.bridge_pn q2 q4 false q61 q72 q112 :) :); have q117 := (fun (q114 : Tropic.Good Mist.kit false false q20) => have q115 := (Tropic.Step.prod_sign Mist.kit q19 q20 q21
       (@Eq.refl ℝ q21) false true (And.left q87) (Tropic.Step.of_zero Mist.kit q20 true q114) :); have q116 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q21) (Mist.Rule.eq_sign _ _ true q39) q115 :);
       (Mist.Rule.bridge_pn q2 q4 false q61 q72 q116 :) :); have q118 := (Tropic.Step.prod_nz Mist.kit q19 q20 q21 rfl q113 q117 :); have q119 := (Tropic.Step.of_zero Mist.kit q22 false (Mist.Rule.log_mul _ _ _ rfl q118) :);
       have q120 := (Tropic.Lin.ofGood Mist.kit q26 true q5 false q22 (Tropic.Pack.spot (Nat.pow 45 17)) (Tropic.spot_intro Mist.kit q26 17 q22 45 rfl rfl) q119 :); have q121 := (Tropic.Step.prod_nz Mist.kit q6 q13 q23 rfl q78 q85 :);
       have q122 := (@Tropic.Step.of_zero.{0} Mist.kit q25 false (Mist.Rule.log_mul _ _ _ (@Eq.refl ℝ q23) q121) :); have q123 := (Tropic.Lin.ofGood Mist.kit q26 true q5 false q25 (Tropic.Pack.spot (Nat.pow 45 20))
       (Tropic.spot_intro Mist.kit q26 20 q25 45 rfl rfl) q122 :); have q124 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 17)) q120 (Tropic.Pack.spot (Nat.pow 45 20)) q123 :); have q125 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 13))) (Tropic.Lin.ofGood _ _ true q5 true _ _ q35 q109) _ q124 :); have q129 := (fun (q126 : Tropic.Good Mist.kit true true q4) => have q127 := (@Iff.mpr
       (Tropic.Good Mist.kit true true q11) (Tropic.Good Mist.kit true true q4) (Mist.Rule.eq_sign _ q4 true ha) q126 :); (Tropic.Step.prod_nz Mist.kit q6 q8 q11 (@Eq.refl ℝ q11) q78 q97 (Tropic.Step.sign_zero _ _ q71 q127) :) :);
       (Tropic.Lin.finish Mist.kit q26 true q5 true (Tropic.Pack.spot (Nat.pow 45 0)) (@Tropic.spot_intro _ _ 0 _ 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0)) (Tropic.Pack.spot (Nat.pow 45 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 3)) (Tropic.Pack.spot (Nat.pow 45 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 6)) (Tropic.Pack.spot
          (Nat.pow 45 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 7)) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 45 1))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 8)) (Tropic.Pack.spot (Nat.pow 45 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 10)))))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 11)) (Tropic.Pack.spot (Nat.pow 45 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14))
          (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 17)) (Tropic.Pack.spot
          (Nat.pow 45 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 16))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 18))))))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 3)) (Tropic.Pack.spot (Nat.pow 45 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 19)))) (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 20)) (Tropic.Pack.spot (Nat.pow 45 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 19)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 45 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 9))))))))) (Tropic.Pack.plus
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 13))) (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 45 17)) (Tropic.Pack.spot (Nat.pow 45 20))))) (Tropic.Lin.plus _ _ _ _ _ q105 _ q125) 0 (@Tropic.checked _ q26 _ 45 rfl rfl) (Mist.Rule.bridge_s q2 q4 false q61 q129) :)
     exact Classical.byContradiction q131)
  · rw [mul_smul, ← smul_sub]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := World.sup w (a • (X.coord x - c • X.coord y))
     let q3 := chord X w x y
     let q4 := Real.log q2
     let q5 := Real.log q3
     let q6 := Tropic.Op.sub Mist.kit q4 q5
     let q7 := DFunLike.coe (World.v w) a
     let q8 := Real.log q7
     let q9 := size X w x
     let q10 := Tropic.Op.add Mist.kit q8 (Real.log q9)
     let q11 := Tropic.Op.sub Mist.kit q10 (Real.log (Tropic.Op.mul Mist.kit q7 q9))
     let q12 := Tropic.Op.add Mist.kit q5 (Real.log q9)
     let q13 := Tropic.Op.mul Mist.kit q3 q9
     let q14 := Real.log q13
     let q15 := Tropic.Op.sub Mist.kit q12 q14
     let q16 := World.sup w (X.coord x - c • X.coord y)
     let q17 := Real.log q16
     let q18 := Tropic.Op.mul Mist.kit q7 q16
     let q19 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q8 q17) (Real.log q18)
     let q20 : (Tropic.Basis Mist.kit) := { base := 35, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q6) fun h => q5) (Tropic.fork Mist.kit 2 (fun h => q4) fun h => q8))
                                              (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q9) fun h => q10) (Tropic.fork Mist.kit 6 (fun h => q11) fun h => Real.log (Tropic.Op.mul Mist.kit q7 q9))))
                                              (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h => q12) (Tropic.fork Mist.kit 10 (fun h => q15) fun h => q14))
       (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit q17 q14) fun h => q17) (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.add Mist.kit q8 q17) (Tropic.fork Mist.kit 15 (fun h => q19) fun h =>
       Real.log q18)))) }
     have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q20 0 q6 35 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q20 1 q5 35 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q20 2 q4 35 rfl rfl) (Tropic.Op.subRow Mist.kit q4 q5)
     have q22 := Tropic.spot_intro Mist.kit q20 4 (Real.log q9) 35 rfl rfl
     have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q20 3 q8 35 rfl rfl) _ _ q22 _ _ (Tropic.spot_intro Mist.kit q20 5 q10 35 rfl rfl) (@Eq.refl ℝ q10)
     have q24 := Tropic.Lin.rzNeg Mist.kit q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5)))) q23
     have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q21) _ q24
     have q26 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q20 1 q5 35 rfl rfl) _ _ q22 _ _ (Tropic.spot_intro Mist.kit q20 9 q12 35 rfl rfl) rfl
     have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q20 _ (@Tropic.Lin.req _ q20 _ _ (@Tropic.spot_intro _ q20 7 _ 35 rfl rfl) _ _ (@Tropic.spot_intro _ q20 8 _ 35 rfl rfl) (@Mist.Rule.eq_log _ _ ha))) _ q26
     have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q20 q11 _ (@Tropic.spot_intro _ q20 6 q11 35 rfl rfl) _ _ (@Tropic.spot_intro _ q20 7 _ 35 rfl rfl) q10 _ (Tropic.spot_intro Mist.kit q20 5 q10 35 rfl rfl)
       (@Tropic.Op.subRow _ q10 _)) _ q27
     have q29 := Tropic.Lin.radd Mist.kit q20 q15 (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.spot_intro Mist.kit q20 10 q15 35 rfl rfl) q14 (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.spot_intro Mist.kit q20 11 q14 35 rfl rfl) q12
       (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.spot_intro Mist.kit q20 9 q12 35 rfl rfl) (Tropic.Op.subRow Mist.kit q12 q14)
     have q30 := Tropic.Lin.rzNeg Mist.kit q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9)))) q29
     have q31 := Tropic.spot_intro Mist.kit q20 12 (Tropic.Op.sub Mist.kit q17 q14) 35 rfl rfl
     have q32 := Tropic.Lin.radd _ _ _ _ q31 _ _ (Tropic.spot_intro Mist.kit q20 11 q14 35 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q20 13 q17 35 rfl rfl) (Tropic.Op.subRow Mist.kit q17 q14)
     have q33 := @World.sup_smul w _ (@Finite.of_fintype X.ι X.fin) a (X.coord x - c • X.coord y)
     have q34 := Tropic.Lin.req _ _ _ _ (Tropic.spot_intro Mist.kit q20 2 q4 35 rfl rfl) _ _ (@Tropic.spot_intro _ q20 16 _ 35 rfl rfl) (Mist.Rule.eq_log _ _ q33)
     have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q20 _ (@Tropic.Lin.radd _ q20 q19 _ (@Tropic.spot_intro _ q20 15 q19 35 rfl rfl) _ _ (@Tropic.spot_intro _ q20 16 _ 35 rfl rfl) _ _ (@Tropic.spot_intro _ q20 14 _ 35 rfl rfl)
       (@Tropic.Op.subRow _ _ _))) _ (Tropic.Lin.rzNeg _ _ _ q34)
     have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q20 q8 _ (Tropic.spot_intro Mist.kit q20 3 q8 35 rfl rfl) q17 _ (Tropic.spot_intro Mist.kit q20 13 q17 35 rfl rfl) _ _ (@Tropic.spot_intro _ q20 14 _ 35 rfl rfl) rfl) _ q35
     have q37 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q30 _ q32) _ q36
     have q38 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q25 _ q28) _ q37
     let q41 := Tropic.Op.sub Mist.kit q2 q3
     have q44 := @World.sup_nonneg w _ (@Finite.of_fintype X.ι X.fin) (X.coord x - c • X.coord y)
     have q50 := @Mist.Abs.inv ℂ Complex.instField (World.v w) (X.coord x i)
     let q51 := DFunLike.coe (World.v w) (X.coord x i)
     have q52 := Tropic.Step.inv_good Mist.kit q51 (Tropic.Op.inv Mist.kit q51) rfl true false
     have q53 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (X.coord x i)
     have q54 := @Iff.mpr (Tropic.Good Mist.kit true false q7) (Tropic.Good Mist.kit true false (Tropic.Op.inv Mist.kit q51)) (Mist.Rule.eq_sign _ _ false q50) (Iff.mpr q52 (And.left q53))
     have q64 := Tropic.spot_intro Mist.kit q20 8 (Real.log (Tropic.Step.one Mist.kit)) 35 rfl rfl
     have q65 := Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) true Real.log_one
     have q66 := Tropic.Lin.ofGood Mist.kit q20 true q6 true (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 35 8)) q64 q65
     have q71 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q51 q9)) (Tropic.Op.leSub Mist.kit q51 q9) (@And.left _ _ (@le_size' X w x i))
     have q73 := fun (q70 : ¬Tropic.Good Mist.kit true false q9) => Mist.Rule.bridge_np q51 q9 true q71 q70 (And.left q53)
     have q106 := fun (q1 : ¬q2 ≤ q3) => have q43 := (fun (q40 : Tropic.Good Mist.kit true true q41) => have q42 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q41) (Tropic.Op.leSub Mist.kit q2 q3) q40 :); (q1 q42 :) :); have q48 := (fun
       (q39 : Tropic.Good Mist.kit false false q7) => have q45 := (Tropic.Step.prod_sign Mist.kit q7 q16 q18 (@Eq.refl ℝ q18) true false (Tropic.Step.of_zero Mist.kit q7 true q39) q44 :); have q46 := (@Iff.mpr
       (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q18) (Mist.Rule.eq_sign _ _ true q33) q45 :); (Mist.Rule.bridge_pn q2 q3 false q43 (chord_nonneg X w x y) q46 :) :); have q60 := (fun
       (q49 : Tropic.Good Mist.kit false false q9) => have q55 := (Tropic.Step.prod_sign Mist.kit q3 q9 q13 (@Eq.refl ℝ q13) false true (chord_nonneg X w x y) (Tropic.Step.of_zero Mist.kit q9 true q49) :);
       have q56 := (Mist.Rule.bridge_nn q16 q13 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q16 q13) he) q55 :); have q57 := (Tropic.Step.prod_sign Mist.kit q7 q16 q18 (@Eq.refl ℝ q18) false true q54 q56 :); have q58 := (@Iff.mpr
       (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q18) (Mist.Rule.eq_sign _ _ true q33) q57 :); (Mist.Rule.bridge_pn q2 q3 false q43 (chord_nonneg X w x y) q58 :) :); have q61 := (Tropic.Step.prod_nz Mist.kit q7 q9
       (Tropic.Op.mul Mist.kit q7 q9) rfl q48 q60 :); have q62 := (Tropic.Step.of_zero Mist.kit q11 true (Mist.Rule.log_mul _ _ _ rfl q61) :); have q63 := (Tropic.Lin.ofGood Mist.kit q20 true q6 true q11 (Tropic.Pack.spot (Nat.pow 35 6))
       (Tropic.spot_intro Mist.kit q20 6 q11 35 rfl rfl) q62 :); have q67 := (Tropic.Lin.plus Mist.kit q20 true q6 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))) q63 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))) q66 :);
       have q68 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q38) _ q67 :); have q79 := (fun (q69 : Tropic.Good Mist.kit false false q3) => have q74 := (Tropic.Step.prod_sign _ _ _ q13 rfl _ _
       (Tropic.Step.of_zero Mist.kit q3 true q69) (Classical.byContradiction q73) :); have q75 := (Mist.Rule.bridge_nn q16 q13 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q16 q13) he) q74 :); have q76 := (Tropic.Step.prod_sign Mist.kit q7 q16 q18
       (@Eq.refl ℝ q18) false true q54 q75 :); have q77 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q18) (Mist.Rule.eq_sign _ _ true q33) q76 :); (Mist.Rule.bridge_pn q2 q3 false q43
       (chord_nonneg X w x y) q77 :) :); have q80 := (Tropic.Step.prod_nz Mist.kit q3 q9 q13 rfl q79 q60 :); have q81 := (Tropic.Step.of_zero Mist.kit q15 false (Mist.Rule.log_mul _ _ _ rfl q80) :);
       have q82 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro Mist.kit q20 10 q15 35 rfl rfl) q81 :); have q86 := (fun (q83 : Tropic.Good Mist.kit true true q16) => have q84 := (@Iff.mpr (Tropic.Good Mist.kit true true q2)
       (Tropic.Good Mist.kit true true q18) (Mist.Rule.eq_sign _ _ true q33) (Tropic.Step.prod_sign _ _ _ q18 rfl _ _ q54 q83) :); (Mist.Rule.bridge_pn q2 q3 false q43 (chord_nonneg X w x y) q84 :) :);
       have q87 := (Mist.Rule.bridge_lr q16 q13 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q16 q13) he) q86 :); have q92 := (fun (q88 : Tropic.Good Mist.kit false false q16) => have q89 := (Tropic.Step.prod_sign _ _ _ q18 rfl _ _ q54
       (Tropic.Step.of_zero Mist.kit q16 true q88) :); have q90 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q18) (Mist.Rule.eq_sign _ _ true q33) q89 :); (Mist.Rule.bridge_pn q2 q3 false q43
       (chord_nonneg X w x y) q90 :) :); have q93 := (Tropic.Step.prod_nz Mist.kit q7 q16 q18 rfl q48 q92 :); have q94 := (Tropic.Step.of_zero Mist.kit q19 false (Mist.Rule.log_mul _ _ _ rfl q93) :);
       have q95 := (Tropic.Lin.ofGood Mist.kit q20 true q6 false q19 (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.spot_intro Mist.kit q20 15 q19 35 rfl rfl) q94 :); have q96 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 35 12))) (Tropic.Lin.ofGood _ _ true q6 true _ _ q31 q87) (Tropic.Pack.spot (Nat.pow 35 15)) q95 :); have q97 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 10)) q82 _ q96 :); have q104 := (fun
       (q98 : Tropic.Good Mist.kit true true q3) => have q99 := (Tropic.Step.prod_sign _ _ _ q13 rfl _ _ q98 (Classical.byContradiction q73) :); have q100 := (Mist.Rule.bridge_nn q16 q13 true (@Iff.mp _ _
       (@Tropic.Op.leSub _ q16 q13) he) q99 :); have q101 := (Tropic.Step.prod_sign Mist.kit q7 q16 q18 (@Eq.refl ℝ q18) false true q54 q100 :); have q102 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q18)
       (Mist.Rule.eq_sign _ _ true q33) q101 :); (Mist.Rule.bridge_pn q2 q3 false q43 (chord_nonneg X w x y) q102 :) :);
       (Tropic.Lin.finish Mist.kit q20 true q6 true (Tropic.Pack.spot (Nat.pow 35 0)) (@Tropic.spot_intro _ _ 0 _ 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.Pack.spot
          (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))))
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot
          (Nat.pow 35 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 16)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16))))))))) (Tropic.Pack.plus (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12)))
          (Tropic.Pack.spot (Nat.pow 35 15))))) (Tropic.Lin.plus _ _ _ _ _ q68 _ q97) 0 (@Tropic.checked _ q20 _ 35 rfl rfl) (Mist.Rule.bridge_s q2 q3 false q43 q104) :)
     exact Classical.byContradiction q106)

end PV

lemma exists_coeff_slack {ι : Type*} (P : MvPolynomial ι ℂ)
    (ha : ∀ d, P.coeff d ∈ alg) :
    ∃ c : Slack, ∀ w d, w.v (P.coeff d) ≤ c w := by
  obtain ⟨c, hc⟩ := Slack.exists_majorant_v_finite
    (fun d : P.support => ha d)
  refine ⟨c, fun w d => ?_⟩
  rcases eq_or_ne (P.coeff d) 0 with he|he
  · rw [he, map_zero]; exact c.nonneg _
  · exact hc w ⟨d, MvPolynomial.mem_support_iff.mpr he⟩

lemma exists_polyLip {ι : Type*} [Finite ι] (P : MvPolynomial ι ℂ)
    (ha : ∀ d, P.coeff d ∈ alg) :
    ∃ c : Slack, ∀ w, ∀ x y, w.sup x ≤ 1 → w.sup y ≤ 1 →
      w.v (P.eval x - P.eval y) ≤ c w * w.sup (x-y) := by
  obtain ⟨c, hc⟩ := exists_coeff_slack P ha
  refine ⟨Slack.arch P.support.card * c * Slack.arch P.totalDegree,
    fun w x y hx hy => ?_⟩
  have h := w.v_eval_sub_le P le_rfl (w.sup_nonneg (x-y)) (hc w)
    (fun i => (w.le_sup x i).trans hx)
    (fun i => (w.le_sup y i).trans hy)
    (fun i => w.le_sup (x-y) i)
  rw [one_pow, mul_one] at h
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := DFunLike.coe (World.v w) (DFunLike.coe (MvPolynomial.eval x) P - DFunLike.coe (MvPolynomial.eval y) P)
   let q3 : ℝ := Nat.cast (Finset.card (MvPolynomial.support P))
   let q4 := Slack.arch q3
   let q5 := q4 * c
   let q6 := Slack.arch (Nat.cast (MvPolynomial.totalDegree P))
   let q7 := (q5 * q6).toFun w
   let q8 := World.sup w (x - y)
   let q10 := Tropic.Op.mul Mist.kit q7 q8
   let q13 := q5.toFun w
   let q14 := Tropic.Op.mul Mist.kit q13 (q6.toFun w)
   let q15 := Tropic.Step.one Mist.kit
   have q16 := @Iff.mp (1 ≤ q7) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q15 q7)) (Tropic.Op.leSub Mist.kit q15 q7) (@Slack.one_le _ w)
   have q17 := Mist.Rule.eq_sign _ _ true (Slack.mul_apply q5 q6 w)
   have q20 := fun (q12 : ¬Tropic.Good Mist.kit true false q14) => have q18 := (@Iff.mpr (Tropic.Good Mist.kit true true q7) (Tropic.Good Mist.kit true true q14) q17 (Tropic.Step.sign_cover _ _ q12) :);
     (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q15 q7 true q16 q18) :)
   have q21 := Mist.Rule.eq_sign _ _ false (Slack.mul_apply q5 q6 w)
   have q22 := @Iff.mpr (Tropic.Good Mist.kit true false q7) (Tropic.Good Mist.kit true false q14) q21 (Classical.byContradiction q20)
   have q23 := Tropic.Step.prod_sign _ _ q8 q10 rfl _ false q22 (@World.sup_nonneg w _ qi1 (x - y))
   let q24 := World.loss w q3
   have q26 := Mist.nnonneg (Finset.card (MvPolynomial.support P))
   let q30 := c.toFun w
   have q32 := fun (q29 : ¬Tropic.Good Mist.kit true false q30) => have q31 := (Mist.Rule.bridge_nn q15 q30 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q15 q30) (@Slack.one_le c w)) (Tropic.Step.sign_cover _ _ q29) :);
     (Tropic.Step.pos_one _ q31 :)
   let q33 := Tropic.Op.mul Mist.kit q24 q30
   let q36 := World.loss w (Nat.cast (MvPolynomial.totalDegree P))
   let q37 := Real.log q7
   let q38 := Real.log q8
   let q39 := Tropic.Op.add Mist.kit q37 q38
   let q40 := Real.log q10
   let q41 := Tropic.Op.sub Mist.kit q39 q40
   let q42 := Real.log q2
   let q43 := Tropic.Op.sub Mist.kit q42 q40
   let q44 := Real.log q24
   let q45 := Tropic.Op.add Mist.kit q44 (Real.log q30)
   let q46 := Real.log q33
   let q47 := Tropic.Op.sub Mist.kit q45 q46
   let q48 := Real.log q36
   let q49 := Tropic.Op.add Mist.kit q46 q48
   let q50 := Tropic.Op.mul Mist.kit q33 q36
   let q51 := Real.log q50
   let q52 := Tropic.Op.sub Mist.kit q49 q51
   let q53 := Tropic.Op.add Mist.kit q51 q38
   let q54 := Tropic.Op.mul Mist.kit q50 q8
   let q55 := Real.log q54
   let q56 := Tropic.Op.sub Mist.kit q53 q55
   let q57 := Real.log q13
   let q58 := Real.log (q6.toFun w)
   let q59 := Tropic.Op.add Mist.kit q57 q58
   let q60 := Tropic.Op.sub Mist.kit q59 (Real.log q14)
   let q61 := q4.toFun w
   let q62 := Tropic.Op.mul Mist.kit q61 q30
   let q63 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q61) (Real.log q30)) (Real.log q62)
   let q64 := Tropic.Op.sup Mist.kit q15 q36
   let q65 := Real.log q64
   let q66 := Tropic.Op.sup Mist.kit q15 q24
   let q67 := Real.log q66
   let q68 : (Tropic.Basis Mist.kit) := { base := 67, env := Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q37) fun h => q38) (Tropic.fork Mist.kit 2
                                            (fun h => q39) fun h => q41)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q40) fun h => q43) (Tropic.fork Mist.kit 6 (fun h => q42) fun h => q44))) (Tropic.fork Mist.kit 11
                                            (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => Real.log q30) fun h => q45) (Tropic.fork Mist.kit 10 (fun h => q47) fun h => q46)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12
                                            (fun h => q48) fun h => q49) (Tropic.fork Mist.kit 14 (fun h => q52) fun h => q51)))) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h =>
     q53) fun h => q56) (Tropic.fork Mist.kit 18 (fun h => q55) fun h => Tropic.Op.sub Mist.kit q42 q55)) (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => q57) fun h => q58) (Tropic.fork Mist.kit 22 (fun h => q59) fun h => q60)))
     (Tropic.fork Mist.kit 27 (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => Real.log q14) fun h => Real.log q61) (Tropic.fork Mist.kit 26 (fun h => Tropic.Op.add Mist.kit (Real.log q61) (Real.log q30)) fun h => q63))
     (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q62) fun h => Tropic.Op.sub Mist.kit q65 q48) (Tropic.fork Mist.kit 30 (fun h => q65) (Tropic.fork Mist.kit 31 (fun h => Tropic.Op.sub Mist.kit q67 q44) fun h =>
     q67))))) }
   have q69 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q68 0 q37 67 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q68 1 q38 67 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q68 2 q39 67 rfl rfl) (@Eq.refl ℝ q39)
   have q70 := Tropic.Lin.radd Mist.kit q68 q41 (Tropic.Pack.spot (Nat.pow 67 3)) (Tropic.spot_intro Mist.kit q68 3 q41 67 rfl rfl) q40 (Tropic.Pack.spot (Nat.pow 67 4)) (Tropic.spot_intro Mist.kit q68 4 q40 67 rfl rfl) q39
     (Tropic.Pack.spot (Nat.pow 67 2)) (Tropic.spot_intro Mist.kit q68 2 q39 67 rfl rfl) (Tropic.Op.subRow Mist.kit q39 q40)
   have q71 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q69) _ q70
   have q72 := Tropic.spot_intro Mist.kit q68 8 (Real.log q30) 67 rfl rfl
   have q73 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q68 7 q44 67 rfl rfl) _ _ q72 _ _ (Tropic.spot_intro Mist.kit q68 9 q45 67 rfl rfl) (@Eq.refl ℝ q45)
   have q74 := Tropic.Lin.radd Mist.kit q68 q47 (Tropic.Pack.spot (Nat.pow 67 10)) (Tropic.spot_intro Mist.kit q68 10 q47 67 rfl rfl) q46 (Tropic.Pack.spot (Nat.pow 67 11)) (Tropic.spot_intro Mist.kit q68 11 q46 67 rfl rfl) q45
     (Tropic.Pack.spot (Nat.pow 67 9)) (Tropic.spot_intro Mist.kit q68 9 q45 67 rfl rfl) (Tropic.Op.subRow Mist.kit q45 q46)
   have q75 := Tropic.Lin.rzNeg Mist.kit q68 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 10)) (Tropic.Pack.spot (Nat.pow 67 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 9)))) q74
   have q76 := Tropic.Lin.radd Mist.kit q68 q43 (Tropic.Pack.spot (Nat.pow 67 5)) (Tropic.spot_intro Mist.kit q68 5 q43 67 rfl rfl) q40 (Tropic.Pack.spot (Nat.pow 67 4)) (Tropic.spot_intro Mist.kit q68 4 q40 67 rfl rfl) q42
     (Tropic.Pack.spot (Nat.pow 67 6)) (Tropic.spot_intro Mist.kit q68 6 q42 67 rfl rfl) (Tropic.Op.subRow Mist.kit q42 q40)
   have q77 := Tropic.Lin.rzNeg Mist.kit q68 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 5)) (Tropic.Pack.spot (Nat.pow 67 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 6)))) q76
   have q78 := Tropic.Lin.rzPlus _ _ _ q77 _ (Tropic.Lin.rzPlus _ _ _ q73 _ q75)
   have q79 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q68 11 q46 67 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q68 12 q48 67 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q68 13 q49 67 rfl rfl) rfl
   have q80 := Tropic.Lin.radd Mist.kit q68 q52 (Tropic.Pack.spot (Nat.pow 67 14)) (Tropic.spot_intro Mist.kit q68 14 q52 67 rfl rfl) q51 (Tropic.Pack.spot (Nat.pow 67 15)) (Tropic.spot_intro Mist.kit q68 15 q51 67 rfl rfl) q49
     (Tropic.Pack.spot (Nat.pow 67 13)) (Tropic.spot_intro Mist.kit q68 13 q49 67 rfl rfl) (Tropic.Op.subRow Mist.kit q49 q51)
   have q81 := Tropic.Lin.rzNeg Mist.kit q68 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 14)) (Tropic.Pack.spot (Nat.pow 67 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 13)))) q80
   have q82 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q68 15 q51 67 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q68 1 q38 67 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q68 16 q53 67 rfl rfl) rfl
   have q83 := Tropic.Lin.radd Mist.kit q68 q56 (Tropic.Pack.spot (Nat.pow 67 17)) (Tropic.spot_intro Mist.kit q68 17 q56 67 rfl rfl) q55 (Tropic.Pack.spot (Nat.pow 67 18)) (Tropic.spot_intro Mist.kit q68 18 q55 67 rfl rfl) q53
     (Tropic.Pack.spot (Nat.pow 67 16)) (Tropic.spot_intro Mist.kit q68 16 q53 67 rfl rfl) (Tropic.Op.subRow Mist.kit q53 q55)
   have q84 := Tropic.Lin.rzNeg Mist.kit q68 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 17)) (Tropic.Pack.spot (Nat.pow 67 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 16)))) q83
   have q85 := Tropic.spot_intro Mist.kit q68 19 (Tropic.Op.sub Mist.kit q42 q55) 67 rfl rfl
   have q86 := Tropic.Lin.radd _ _ _ _ q85 _ _ (Tropic.spot_intro Mist.kit q68 18 q55 67 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q68 6 q42 67 rfl rfl) (Tropic.Op.subRow Mist.kit q42 q55)
   have q87 := Tropic.Lin.rzPlus _ _ _ q82 _ (Tropic.Lin.rzPlus _ _ _ q84 _ q86)
   have q88 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q79 _ q81) _ q87
   have q89 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q71 _ q78) _ q88
   have q90 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q68 20 q57 67 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q68 21 q58 67 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q68 22 q59 67 rfl rfl) (@Eq.refl ℝ q59)
   have q91 := Tropic.Lin.rzNeg Mist.kit q68 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 20)) (Tropic.Pack.spot (Nat.pow 67 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 22)))) q90
   have q92 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q68 23 q60 67 rfl rfl) _ _ (@Tropic.spot_intro _ q68 24 _ 67 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q68 22 q59 67 rfl rfl) (@Tropic.Op.subRow _ q59 _)
   have q93 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q68 _ (@Tropic.Lin.radd _ q68 _ _ (@Tropic.spot_intro _ q68 25 _ 67 rfl rfl) _ _ q72 _ _ (@Tropic.spot_intro _ q68 26 _ 67 rfl rfl) rfl)) _ (@Tropic.Lin.radd _ q68 q63 _
     (@Tropic.spot_intro _ q68 27 q63 67 rfl rfl) _ _ (@Tropic.spot_intro _ q68 28 _ 67 rfl rfl) _ _ (@Tropic.spot_intro _ q68 26 _ 67 rfl rfl) (@Tropic.Op.subRow _ _ _))
   have q94 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req _ q68 q37 _ (Tropic.spot_intro Mist.kit q68 0 q37 67 rfl rfl) _ _ (@Tropic.spot_intro _ q68 24 _ 67 rfl rfl) (@Mist.Rule.eq_log q7 q14 (Slack.mul_apply q5 q6 w))) _ q93
   have q95 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q91 _ q92) _ q94
   have q96 := Tropic.Lin.req _ _ _ _ (Tropic.spot_intro Mist.kit q68 20 q57 67 rfl rfl) _ _ (@Tropic.spot_intro _ q68 28 _ 67 rfl rfl) (Mist.Rule.eq_log _ _ (Slack.mul_apply q4 c w))
   have q97 := Tropic.spot_intro Mist.kit q68 29 (Tropic.Op.sub Mist.kit q65 q48) 67 rfl rfl
   have q98 := Tropic.Lin.radd _ _ _ _ q97 _ _ (Tropic.spot_intro Mist.kit q68 12 q48 67 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q68 30 q65 67 rfl rfl) (Tropic.Op.subRow Mist.kit q65 q48)
   have q99 := Tropic.Lin.rzPlus _ _ _ q96 _ (Tropic.Lin.rzNeg _ _ _ q98)
   have q100 := Tropic.Lin.req _ _ _ _ (Tropic.spot_intro Mist.kit q68 21 q58 67 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q68 30 q65 67 rfl rfl) (@Mist.Rule.eq_log _ q64 (@Slack.arch_apply _ w))
   have q101 := Tropic.spot_intro Mist.kit q68 31 (Tropic.Op.sub Mist.kit q67 q44) 67 rfl rfl
   have q102 := Tropic.Lin.radd _ _ _ _ q101 _ _ (Tropic.spot_intro Mist.kit q68 7 q44 67 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q68 32 q67 67 rfl rfl) (Tropic.Op.subRow Mist.kit q67 q44)
   have q103 := Tropic.Lin.req _ _ _ _ (@Tropic.spot_intro _ q68 25 _ 67 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q68 32 q67 67 rfl rfl) (Mist.Rule.eq_log _ q66 (Slack.arch_apply q3 w))
   have q104 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q102) _ q103
   have q105 := Tropic.Lin.rzPlus _ _ _ q99 _ (Tropic.Lin.rzPlus _ _ _ q100 _ q104)
   have q106 := Tropic.Lin.rzPlus _ _ _ q89 _ (Tropic.Lin.rzPlus _ _ _ q95 _ q105)
   have q109 := fun (q107 : Tropic.Good Mist.kit false false q7) => have q108 := (Mist.Rule.bridge_nn q15 q7 true q16 (Tropic.Step.of_zero Mist.kit q7 true q107) :); (Tropic.Step.pos_one _ q108 :)
   have q143 := fun (q140 : Tropic.Good Mist.kit false false q14) => have q141 := (@Iff.mpr (Tropic.Good Mist.kit true true q7) (Tropic.Good Mist.kit true true q14) q17 (Tropic.Step.of_zero _ _ true q140) :);
     (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q15 q7 true q16 q141) :)
   have q144 := Tropic.Step.of_zero Mist.kit q60 true (Mist.Rule.log_mul _ _ _ rfl q143)
   have q145 := Tropic.Lin.ofGood Mist.kit q68 true q43 true q60 (Tropic.Pack.spot (Nat.pow 67 23)) (Tropic.spot_intro Mist.kit q68 23 q60 67 rfl rfl) q144
   have q148 := @Iff.mp (1 ≤ q13) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q15 q13)) (Tropic.Op.leSub Mist.kit q15 q13) (Slack.one_le q5 w)
   have q149 := Mist.Rule.eq_sign _ _ true (Slack.mul_apply q4 c w)
   have q153 := fun (q147 : Tropic.Good Mist.kit false false q61) => have q150 := (Tropic.Step.prod_sign _ _ _ q62 rfl _ _ (Tropic.Step.of_zero Mist.kit q61 true q147) (Classical.byContradiction q32) :); have q151 := (@Iff.mpr
     (Tropic.Good Mist.kit true true q13) (Tropic.Good Mist.kit true true q62) q149 q150 :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q15 q13 true q148 q151) :)
   have q185 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q54)) (Tropic.Op.leSub Mist.kit q2 q54) h
   have q192 := fun (q190 : ¬Tropic.Good Mist.kit true false q15) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q190)
   have q198 := fun (q1 : ¬q2 ≤ q7 * q8) => have q11 := (fun (q9 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q10)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub _ q2 q10) q9) :); have q114 := (fun
     (q111 : ¬Tropic.Good Mist.kit true false q50) => have q112 := (Tropic.Step.prod_sign _ _ _ _ rfl true false (Tropic.Step.sign_cover _ _ q111) (@World.sup_nonneg w _ qi1 (x - y)) :); have q113 := (Mist.Rule.bridge_nn q2 q54 true
     (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q54) h) q112 :); (Mist.Rule.bridge_pn q2 q10 false q11 q23 q113 :) :); have q117 := (fun (q110 : Tropic.Good Mist.kit false false q8) => have q115 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _
     (Classical.byContradiction q114) (Tropic.Step.of_zero Mist.kit q8 true q110) :); have q116 := (Mist.Rule.bridge_nn q2 q54 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q54) h) q115 :); (Mist.Rule.bridge_pn q2 q10 false q11 q23 q116 :) :);
     have q118 := (Tropic.Step.prod_nz Mist.kit q7 q8 q10 rfl q109 q117 :); have q119 := (Tropic.Step.of_zero Mist.kit q41 true (Mist.Rule.log_mul _ _ _ rfl q118) :); have q120 := (Tropic.Lin.ofGood _ _ _ q43 _ _ _
     (Tropic.spot_intro Mist.kit q68 3 q41 67 rfl rfl) q119 :); have q121 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q43 _ q106) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 3))) q120 :); have q126 := (fun
     (q122 : Tropic.Good Mist.kit false false q33) => have q123 := (Tropic.Step.prod_left _ _ _ _ (@Eq.refl ℝ q50) q122 :); have q124 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false (Tropic.Step.of_zero _ _ true q123)
     (@World.sup_nonneg w _ qi1 (x - y)) :); have q125 := (Mist.Rule.bridge_nn q2 q54 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q54) h) q124 :); (Mist.Rule.bridge_pn q2 q10 false q11 q23 q125 :) :);
     have q127 := (Tropic.Step.of_zero Mist.kit q47 false (Mist.Rule.log_mul _ _ _ rfl q126) :); have q128 := (Tropic.Lin.ofGood _ _ _ q43 _ _ _ (Tropic.spot_intro Mist.kit q68 10 q47 67 rfl rfl) q127 :); have q132 := (fun
     (q129 : Tropic.Good Mist.kit false false q50) => have q130 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false (Tropic.Step.of_zero _ _ true q129) (@World.sup_nonneg w _ qi1 (x - y)) :); have q131 := (Mist.Rule.bridge_nn q2 q54 true
     (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q54) h) q130 :); (Mist.Rule.bridge_pn q2 q10 false q11 q23 q131 :) :); have q133 := (Tropic.Step.of_zero Mist.kit q52 false (Mist.Rule.log_mul _ _ _ rfl q132) :);
     have q134 := (Tropic.Lin.ofGood _ _ _ q43 _ _ _ (Tropic.spot_intro Mist.kit q68 14 q52 67 rfl rfl) q133 :); have q135 := (Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz _ _ _ _ rfl q132 q117) :);
     have q136 := (Tropic.Lin.ofGood Mist.kit q68 true q43 false q56 (Tropic.Pack.spot (Nat.pow 67 17)) (Tropic.spot_intro Mist.kit q68 17 q56 67 rfl rfl) (Tropic.Step.of_zero Mist.kit q56 false q135) :);
     have q137 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 67 14)) q134 (Tropic.Pack.spot (Nat.pow 67 17)) q136 :); have q138 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 67 10)) q128 _ q137 :);
     have q139 := (Mist.Rule.bridge_lr q2 q54 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q54) h) (Mist.Rule.bridge_pn q2 q10 false q11 q23) :); have q146 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 19)))
     (Tropic.Lin.ofGood _ _ true q43 true _ _ q85 q139) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 23))) q145 :); have q159 := (fun (q154 : Tropic.Good Mist.kit false false q30) =>
     have q155 := (Tropic.Step.prod_right Mist.kit q24 q30 q33 rfl q154 :); have q156 := (Tropic.Step.prod_left _ _ _ _ (@Eq.refl ℝ q50) q155 :); have q157 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false (Tropic.Step.of_zero _ _ true q156)
     (@World.sup_nonneg w _ qi1 (x - y)) :); have q158 := (Mist.Rule.bridge_nn q2 q54 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q54) h) q157 :); (Mist.Rule.bridge_pn q2 q10 false q11 q23 q158 :) :);
     have q160 := (Tropic.Step.prod_nz Mist.kit q61 q30 q62 rfl q153 q159 :); have q161 := (Tropic.Step.of_zero Mist.kit q63 true (Mist.Rule.log_mul _ _ _ rfl q160) :); have q162 := (Tropic.Lin.ofGood Mist.kit q68 true q43 true q63
     (Tropic.Pack.spot (Nat.pow 67 27)) (Tropic.spot_intro Mist.kit q68 27 q63 67 rfl rfl) q161 :); have q180 := (fun (q178 : Tropic.Good Mist.kit true true q10) => Tropic.Step.prod_nz Mist.kit q7 q8 q10 (@Eq.refl ℝ q10) q109 q117
     (Tropic.Step.sign_zero _ _ q23 q178) :); have q182 := (fun (q35 : ¬Tropic.Good Mist.kit true true q36) => have q166 := (fun (q165 : ¬Tropic.Good Mist.kit true false q36) => q35 (Tropic.Step.sign_cover _ _ q165) :); have q170 := (fun
     (q163 : Tropic.Good Mist.kit true true q24) => have q164 := (Tropic.Step.prod_sign _ _ _ q33 rfl _ _ q163 (Classical.byContradiction q32) :); have q167 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ q164
     (Classical.byContradiction q166) :); have q168 := (Tropic.Step.prod_sign _ _ _ _ rfl true false q167 (@World.sup_nonneg w _ qi1 (x - y)) :); have q169 := (Mist.Rule.bridge_nn q2 q54 true (@Iff.mp _ _
     (@Tropic.Op.leSub _ q2 q54) h) q168 :); (Mist.Rule.bridge_pn q2 q10 false q11 q23 q169 :) :); have q171 := (Mist.Rule.bridge_l q66 q24 false (Tropic.Op.maxY Mist.kit q15 q24) q170 :);
     have q172 := (Tropic.Lin.ofGood _ _ true q43 false _ _ q101 q171 :); have q173 := (Mist.Rule.bridge_l q64 q36 false (Tropic.Op.maxY Mist.kit q15 q36) q35 :); have q174 := (Tropic.Lin.ofGood Mist.kit q68 true q43 false
     (Tropic.Op.sub Mist.kit q65 q48) (Tropic.Pack.spot (Nat.pow 67 29)) q97 q173 :); have q175 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 67 29)) q174 (Tropic.Pack.spot (Nat.pow 67 31)) q172 :);
     have q176 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 27))) q162 _ q175 :); have q177 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q121 _ q138) _ (Tropic.Lin.plus _ _ _ _ _ q146 _ q176) :);
     (Tropic.Lin.finish Mist.kit q68 true q43 true (Tropic.Pack.spot (Nat.pow 67 5)) (@Tropic.spot_intro _ _ 5 _ 67 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 0)) (Tropic.Pack.spot (Nat.pow 67 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 67 3)) (Tropic.Pack.spot (Nat.pow 67 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 5))
     (Tropic.Pack.spot (Nat.pow 67 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 7)) (Tropic.Pack.spot (Nat.pow 67 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 67 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 10)) (Tropic.Pack.spot (Nat.pow 67 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 9))))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 11)) (Tropic.Pack.spot (Nat.pow 67 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 13)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 14)) (Tropic.Pack.spot (Nat.pow 67 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 13)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 15))
     (Tropic.Pack.spot (Nat.pow 67 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 17)) (Tropic.Pack.spot (Nat.pow 67 18)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 19)) (Tropic.Pack.spot (Nat.pow 67 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 6))))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 20)) (Tropic.Pack.spot (Nat.pow 67 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 22)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 23)) (Tropic.Pack.spot (Nat.pow 67 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 22))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 24)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 25)) (Tropic.Pack.spot (Nat.pow 67 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 67 26))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 27)) (Tropic.Pack.spot (Nat.pow 67 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 26))))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 28)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 29)) (Tropic.Pack.spot (Nat.pow 67 12)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 30)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 21)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 30)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 31)) (Tropic.Pack.spot (Nat.pow 67 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 32))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 25)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 67 32))))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 10)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 14)) (Tropic.Pack.spot
     (Nat.pow 67 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 23)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 67 27))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 29)) (Tropic.Pack.spot (Nat.pow 67 31)))))) q177 0 (@Tropic.checked _ q68 _ 67 rfl rfl) (Mist.Rule.bridge_s q2 q10 false q11 q180) :) :); have q187 := (fun
     (q25 : q24 = q3 ∧ ¬Mist.Ultra (World.v w)) => have q27 := (@Iff.mp _ (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q24 q3)) (Tropic.Op.eqSub Mist.kit q24 q3) (@And.left _ _ q25) :);
     have q28 := (Mist.Rule.bridge_nn q24 q3 false (Tropic.Step.of_zero _ _ false q27) q26 :); have q34 := (Tropic.Step.prod_sign Mist.kit q24 q30 q33 (@Eq.refl ℝ q33) false false q28 (Classical.byContradiction q32) :);
     have q183 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q34 (Classical.byContradiction q182) :); have q184 := (Tropic.Step.prod_sign _ _ _ _ rfl true false q183 (@World.sup_nonneg w _ qi1 (x - y)) :);
     (Mist.Rule.bridge_pn q2 q10 false q11 q23 (Mist.Rule.bridge_nn q2 q54 true q185 q184) :) :); have q188 := (Tropic.Op.orElim _ _ (World.loss_cases w q3) q187 :); have q189 := (@Iff.mp (q24 = 1) (Tropic.Good Mist.kit false false
     (Tropic.Op.sub Mist.kit q24 q15)) (Tropic.Op.eqSub Mist.kit q24 q15) (And.left q188) :); have q193 := (Mist.Rule.bridge_nn q24 q15 false (Tropic.Step.of_zero _ _ false q189) (Classical.byContradiction q192) :);
     have q194 := (Tropic.Step.prod_sign Mist.kit q24 q30 q33 (@Eq.refl ℝ q33) false false q193 (Classical.byContradiction q32) :); have q195 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q194 (Classical.byContradiction q182) :);
     have q196 := (Tropic.Step.prod_sign _ _ _ _ rfl true false q195 (@World.sup_nonneg w _ qi1 (x - y)) :); (Mist.Rule.bridge_pn q2 q10 false q11 q23 (Mist.Rule.bridge_nn q2 q54 true q185 q196) :)
   exact Classical.byContradiction q198)

namespace PV

variable (X Y : PV) (d : ℕ) (f : X → Y) (a : X → ℂ)
  (P : Y.ι → MvPolynomial X.ι ℂ)

/-- Metric distortion bounds. -/
structure Distortion (w : World) (C : ℝ) : Prop where
  upper (x : X) : w.v (a x) * Y.size w (f x) / X.size w x ^ d ≤ C
  lower (x : X) : C⁻¹ ≤ w.v (a x) * Y.size w (f x) / X.size w x ^ d
  chord (x y : X) : Y.chord w (f x) (f y) ≤ C * X.chord w x y
  const [Mist.Ultra w.v] (x y : X) : X.chord w x y < C⁻¹ →
    w.v (a x) * Y.size w (f x) / X.size w x ^ d =
      w.v (a y) * Y.size w (f y) / X.size w y ^ d

variable (hX : X.Defined alg)
  (ha : ∀ x, a x ≠ 0)
  (hom : ∀ i, (P i).IsHomogeneous d)
  (ev : ∀ x i, (P i).eval (X.coord x) = a x * Y.coord (f x) i)
  (halg : ∀ i m, (P i).coeff m ∈ alg)

include hX ha hom ev halg in
private lemma ratio_bounds :
    ∃ c : Slack, ∀ w x, w.v (a x) * Y.size w (f x) / X.size w x ^ d ∈
      Set.Icc (c w)⁻¹ (c w) := by
  let F i := X.ev (P i)
  have hF i : F i ∈ X.forms d := X.ev_mem (hom i)
  have hFa i g (hg : Fixes g alg) : X.gal g (F i) = F i := by
    have : (P i).map g.toRingHom = P i :=
      MvPolynomial.ext _ _ fun m => (MvPolynomial.coeff_map ..).trans (hg _ (halg i m))
    unfold F
    rw [(hX hg).gal_ev, this]
  obtain ⟨c, hc⟩ := X.form_sup_upper hX F hF hFa
  obtain ⟨c', hc'⟩ := X.form_sup_lower hX F hF hFa fun x =>
    ⟨Y.lead (f x), by simpa [F, X.ev_apply, ev] using ha x⟩
  refine ⟨c ⊔ c', fun w x => ?_⟩
  specialize hc w x
  specialize hc' w x
  have he : (fun i => F i x) = a x • Y.coord (f x) :=
    funext fun i => (X.ev_apply _ _).trans (ev x i)
  rw [he] at hc hc'
  rw [Set.mem_Icc]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := (c ⊔ c').toFun w
   let q3 := DFunLike.coe (World.v w) (a x)
   let q4 := size Y w (f x)
   let q5 := size X w x ^ d
   let q6 := q3 * q4 / q5
   let q7 : ℝ := Tropic.Op.inv Mist.kit q2
   let q8 := Real.log q7
   let q9 := Real.log q2
   let q10 : ℝ := Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)
   let q11 : ℝ := Tropic.Op.mul Mist.kit q3 q4
   let q12 := Real.log q11
   let q13 : ℝ := Tropic.Op.sub Mist.kit q10 q12
   let q14 : ℝ := Tropic.Op.inv Mist.kit q5
   let q15 := Real.log q5
   let q16 : ℝ := Tropic.Op.add Mist.kit q12 (Real.log q14)
   let q17 : ℝ := Tropic.Op.div Mist.kit q11 q5
   let q18 := Real.log q17
   let q19 : ℝ := Tropic.Op.sub Mist.kit q16 q18
   let q20 : ℝ := Tropic.Op.sub Mist.kit q8 q18
   let q21 := c'.toFun w
   let q22 := Real.log q21
   let q23 := Y.coord (f x)
   let q24 := World.sup w (a x • q23)
   let q25 := Real.log q24
   let q26 : ℝ := Tropic.Op.mul Mist.kit q21 q24
   let q27 := Real.log q26
   let q28 := c.toFun w
   let q29 : ℝ := Tropic.Op.sup Mist.kit q28 q21
   let q30 := Real.log q29
   let q31 := World.sup w q23
   let q32 : ℝ := Tropic.Op.mul Mist.kit q3 q31
   let q33 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q31)) (Real.log q32)
   let q34 : ℝ := Tropic.Op.sub Mist.kit q18 q9
   let q35 := Real.log q28
   let q36 : ℝ := Tropic.Op.mul Mist.kit q28 q5
   let q37 := Real.log q36
   let q38 : (Tropic.Basis Mist.kit) := { base := 53, env := Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q8) fun h => q9) (Tropic.fork Mist.kit 2
                                            (fun h => Tropic.Step.zero Mist.kit) fun h => Real.log q3)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q4) fun h => q10) (Tropic.fork Mist.kit 6 (fun h => q13) fun h =>
                                            q12))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => Real.log q14) fun h => q15) (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q19))
                                            (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q18) fun h => q20) (Tropic.fork Mist.kit 14 (fun h => q22) fun h => q25)))) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19
     (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit q22 q25) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q22 q25) q27) (Tropic.fork Mist.kit 18 (fun h => q27) fun h =>
     Tropic.Op.sub Mist.kit q15 q27)) (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit q30 q22) fun h => q30) (Tropic.fork Mist.kit 22 (fun h => Real.log q31) fun h => Tropic.Op.add Mist.kit (Real.log q3)
     (Real.log q31)))) (Tropic.fork Mist.kit 27 (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q33) fun h => Real.log q32) (Tropic.fork Mist.kit 26 (fun h => q34) fun h => q35)) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28
     (fun h => Tropic.Op.add Mist.kit q35 q15) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q35 q15) q37) (Tropic.fork Mist.kit 30 (fun h => q37) (Tropic.fork Mist.kit 31 (fun h => Tropic.Op.sub Mist.kit q25 q37) fun h =>
     Tropic.Op.sub Mist.kit q30 q35))))) }
   have q39 := Tropic.spot_intro Mist.kit q38 2 (Tropic.Step.zero Mist.kit) 53 rfl rfl
   have q40 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q38 0 q8 53 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q38 1 q9 53 rfl rfl) _ _ q39 (Mist.Rule.log_inv q2)
   have q41 := Tropic.spot_intro Mist.kit q38 3 (Real.log q3) 53 rfl rfl
   have q42 := Tropic.spot_intro Mist.kit q38 4 (Real.log q4) 53 rfl rfl
   have q43 := Tropic.Lin.radd _ _ _ _ q41 _ _ q42 _ _ (Tropic.spot_intro Mist.kit q38 5 q10 53 rfl rfl) rfl
   have q44 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q40) _ (Tropic.Lin.rzNeg _ _ _ q43)
   have q45 := Tropic.Lin.radd Mist.kit q38 q13 (Tropic.Pack.spot (Nat.pow 53 6)) (Tropic.spot_intro Mist.kit q38 6 q13 53 rfl rfl) q12 (Tropic.Pack.spot (Nat.pow 53 7)) (Tropic.spot_intro Mist.kit q38 7 q12 53 rfl rfl) q10
     (Tropic.Pack.spot (Nat.pow 53 5)) (Tropic.spot_intro Mist.kit q38 5 q10 53 rfl rfl) (Tropic.Op.subRow Mist.kit q10 q12)
   have q46 := Tropic.spot_intro Mist.kit q38 8 (Real.log q14) 53 rfl rfl
   have q47 := Tropic.Lin.radd _ _ _ _ q46 _ _ (Tropic.spot_intro Mist.kit q38 9 q15 53 rfl rfl) _ _ q39 (Mist.Rule.log_inv q5)
   have q48 := Tropic.Lin.rzPlus Mist.kit q38 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 6)) (Tropic.Pack.spot (Nat.pow 53 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 5)))) q45 (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 8)) (Tropic.Pack.spot (Nat.pow 53 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 2)))) q47
   have q49 := Tropic.Lin.radd Mist.kit q38 q19 (Tropic.Pack.spot (Nat.pow 53 11)) (Tropic.spot_intro Mist.kit q38 11 q19 53 rfl rfl) q18 (Tropic.Pack.spot (Nat.pow 53 12)) (Tropic.spot_intro Mist.kit q38 12 q18 53 rfl rfl) q16
     (Tropic.Pack.spot (Nat.pow 53 10)) (Tropic.spot_intro Mist.kit q38 10 q16 53 rfl rfl) (Tropic.Op.subRow Mist.kit q16 q18)
   have q50 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q38 7 q12 53 rfl rfl) _ _ q46 _ _ (Tropic.spot_intro Mist.kit q38 10 q16 53 rfl rfl) rfl
   have q51 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q50) _ q49
   have q52 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q38 13 q20 53 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q38 12 q18 53 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q38 0 q8 53 rfl rfl) (Tropic.Op.subRow Mist.kit q8 q18)
   have q53 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q38 14 q22 53 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q38 15 q25 53 rfl rfl) _ _ (@Tropic.spot_intro _ q38 16 _ 53 rfl rfl) rfl
   have q54 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q52) _ q53
   have q55 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q44 _ q48) _ (Tropic.Lin.rzPlus _ _ _ q51 _ q54)
   have q56 := Tropic.spot_intro Mist.kit q38 17 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q22 q25) q27) 53 rfl rfl
   have q57 := Tropic.spot_intro Mist.kit q38 16 (Tropic.Op.add Mist.kit q22 q25) 53 rfl rfl
   have q58 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q22 q25) q27
   have q59 := Tropic.Lin.radd _ _ _ _ q56 _ _ (Tropic.spot_intro Mist.kit q38 18 q27 53 rfl rfl) _ _ q57 q58
   have q60 := Tropic.spot_intro Mist.kit q38 19 (Tropic.Op.sub Mist.kit q15 q27) 53 rfl rfl
   have q61 := Tropic.Lin.radd _ _ _ _ q60 _ _ (Tropic.spot_intro Mist.kit q38 18 q27 53 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q38 9 q15 53 rfl rfl) (Tropic.Op.subRow Mist.kit q15 q27)
   have q62 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q59) _ q61
   have q63 := Tropic.Lin.req _ _ _ _ (Tropic.spot_intro Mist.kit q38 1 q9 53 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q38 21 q30 53 rfl rfl) (Mist.Rule.eq_log _ _ (Slack.sup_apply c c' w))
   have q64 := Tropic.spot_intro Mist.kit q38 20 (Tropic.Op.sub Mist.kit q30 q22) 53 rfl rfl
   have q65 := Tropic.Lin.radd _ _ _ _ q64 _ _ (Tropic.spot_intro Mist.kit q38 14 q22 53 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q38 21 q30 53 rfl rfl) (Tropic.Op.subRow Mist.kit q30 q22)
   have q66 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q65) _ q63
   have q67 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q38 _ _ q41 _ _ (@Tropic.spot_intro _ q38 22 _ 53 rfl rfl) _ _ (@Tropic.spot_intro _ q38 23 _ 53 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg _ q38 _ (@Tropic.Lin.radd _ q38 q33 _
     (@Tropic.spot_intro _ q38 24 q33 53 rfl rfl) _ _ (@Tropic.spot_intro _ q38 25 _ 53 rfl rfl) _ _ (@Tropic.spot_intro _ q38 23 _ 53 rfl rfl) (@Tropic.Op.subRow _ _ _)))
   have q68 := @World.sup_smul w _ (@Finite.of_fintype Y.ι Y.fin) (a x) q23
   have q69 := Tropic.Lin.req _ _ _ _ (Tropic.spot_intro Mist.kit q38 15 q25 53 rfl rfl) _ _ (@Tropic.spot_intro _ q38 25 _ 53 rfl rfl) (Mist.Rule.eq_log _ _ q68)
   have q70 := Tropic.spot_intro Mist.kit q38 22 (Real.log q31) 53 rfl rfl
   have q71 := Tropic.Lin.req _ _ _ _ q70 _ _ q42 (Mist.Rule.eq_log _ _ (sup_coord Y w (f x)))
   have q72 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q69) _ (Tropic.Lin.rzNeg _ _ _ q71)
   have q73 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q62 _ q66) _ (Tropic.Lin.rzPlus _ _ _ q67 _ q72)
   have q74 := Tropic.Lin.ofZero _ _ true q20 _ (Tropic.Lin.rzPlus _ _ _ q55 _ q73)
   have q76 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q5
   have q77 := @IsStrictOrderedRing.toPosMulStrictMono _ _ _ Real.instIsStrictOrderedRing
   have q78 := @pow_pos _ _ _ _ q77 Real.instZeroLEOneClass (size_pos X w x) d
   have q80 := @World.sup_nonneg w _ (@Finite.of_fintype Y.ι Y.fin) (a x • q23)
   have q82 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 q26)) (Tropic.Op.leSub Mist.kit q5 q26) hc'
   let q83 := size X w x ^ d
   have q85 := fun (q79 : ¬Tropic.Good Mist.kit true false q21) => have q81 := (Tropic.Step.prod_sign Mist.kit q21 q24 q26 rfl true false (Tropic.Step.sign_cover _ _ q79) q80 :);
     (@Iff.mp (0 < q83) (¬Tropic.Good Mist.kit true true q5) q76 q78 (Mist.Rule.bridge_nn q5 q26 true q82 q81) :)
   have q86 := @World.sup_nonneg w _ (@Finite.of_fintype Y.ι Y.fin) q23
   have q91 := fun (q75 : Tropic.Good Mist.kit false false q3) => have q87 := (Tropic.Step.prod_sign Mist.kit q3 q31 q32 (@Eq.refl ℝ q32) true false (Tropic.Step.of_zero Mist.kit q3 true q75) q86 :); have q88 := (@Iff.mpr
     (Tropic.Good Mist.kit true true q24) (Tropic.Good Mist.kit true true q32) (Mist.Rule.eq_sign _ _ true q68) q87 :); have q89 := (Tropic.Step.prod_sign _ _ _ q26 (@Eq.refl ℝ q26) _ _ (Classical.byContradiction q85) q88 :);
     (@Iff.mp (0 < q83) (¬Tropic.Good Mist.kit true true q5) q76 q78 (Mist.Rule.bridge_nn q5 q26 true q82 q89) :)
   have q93 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (a x)
   have q99 := fun (q92 : Tropic.Good Mist.kit false false q4) => have q94 := (@Iff.mpr (Tropic.Good Mist.kit true true q31) (Tropic.Good Mist.kit true true q4) (Mist.Rule.eq_sign _ _ true (sup_coord Y w (f x)))
     (Tropic.Step.of_zero Mist.kit q4 true q92) :); have q95 := (Tropic.Step.prod_sign Mist.kit q3 q31 q32 (@Eq.refl ℝ q32) false true (And.left q93) q94 :); have q96 := (@Iff.mpr (Tropic.Good Mist.kit true true q24)
     (Tropic.Good Mist.kit true true q32) (Mist.Rule.eq_sign _ _ true q68) q95 :); have q97 := (Tropic.Step.prod_sign _ _ _ q26 rfl _ _ (Classical.byContradiction q85) q96 :);
     (@Iff.mp (0 < q83) (¬Tropic.Good Mist.kit true true q5) q76 q78 (Mist.Rule.bridge_nn q5 q26 true q82 q97) :)
   have q100 := Tropic.Step.prod_nz Mist.kit q3 q4 q11 rfl q91 q99
   have q101 := Tropic.Step.of_zero Mist.kit q13 true (Mist.Rule.log_mul _ _ _ rfl q100)
   have q102 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro Mist.kit q38 6 q13 53 rfl rfl) q101
   have q104 := Tropic.Step.inv_good Mist.kit q5 q14 rfl true true
   have q107 := fun (q103 : Tropic.Good Mist.kit false false q14) => have q105 := (Iff.mp q104 (Tropic.Step.of_zero Mist.kit q14 true q103) :); (@Iff.mp (0 < q83) (¬Tropic.Good Mist.kit true true q5) q76 q78 q105 :)
   have q108 := Tropic.Step.prod_nz Mist.kit q11 q14 q17 (Tropic.Op.divRow Mist.kit q11 q5) q100 q107
   have q109 := Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q11 q5) q108
   have q110 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro Mist.kit q38 11 q19 53 rfl rfl) (Tropic.Step.of_zero Mist.kit q19 true q109)
   have q111 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 6))) q102 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 11))) q110
   have q115 := fun (q112 : Tropic.Good Mist.kit false false q21) => have q113 := (Tropic.Step.prod_sign Mist.kit q21 q24 q26 (@Eq.refl ℝ q26) true false (Tropic.Step.of_zero Mist.kit q21 true q112) q80 :);
     (@Iff.mp (0 < q83) (¬Tropic.Good Mist.kit true true q5) q76 q78 (Mist.Rule.bridge_nn q5 q26 true q82 q113) :)
   have q119 := fun (q116 : Tropic.Good Mist.kit false false q24) => have q117 := (Tropic.Step.prod_sign _ _ _ q26 rfl _ _ (Classical.byContradiction q85) (Tropic.Step.of_zero Mist.kit q24 true q116) :);
     (@Iff.mp (0 < q83) (¬Tropic.Good Mist.kit true true q5) q76 q78 (Mist.Rule.bridge_nn q5 q26 true q82 q117) :)
   have q120 := Tropic.Step.prod_nz Mist.kit q21 q24 q26 rfl q115 q119
   have q121 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q22 q25) q27) false (Mist.Rule.log_mul _ _ _ rfl q120)
   have q122 := Mist.Rule.bridge_lr q5 q26 false q82 (@Iff.mp _ _ q76 q78)
   have q123 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 53 17)) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q56 q121) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 19))) (Tropic.Lin.ofGood _ _ true q20 true _ _ q60 q122)
   have q127 := fun (q124 : Tropic.Good Mist.kit true true q21) => have q125 := (Tropic.Step.prod_sign Mist.kit q21 q24 q26 (@Eq.refl ℝ q26) true false q124 q80 :);
     (@Iff.mp (0 < q83) (¬Tropic.Good Mist.kit true true q5) q76 q78 (Mist.Rule.bridge_nn q5 q26 true q82 q125) :)
   have q128 := Mist.Rule.bridge_l q29 q21 false (Tropic.Op.maxY Mist.kit q28 q21) q127
   have q129 := Tropic.Lin.ofGood _ _ true q20 false _ _ q64 q128
   have q135 := fun (q130 : Tropic.Good Mist.kit false false q31) => have q131 := (Tropic.Step.prod_sign Mist.kit q3 q31 q32 (@Eq.refl ℝ q32) false true (And.left q93) (Tropic.Step.of_zero Mist.kit q31 true q130) :); have q132 := (@Iff.mpr
     (Tropic.Good Mist.kit true true q24) (Tropic.Good Mist.kit true true q32) (Mist.Rule.eq_sign _ _ true q68) q131 :); have q133 := (Tropic.Step.prod_sign _ _ _ q26 (@Eq.refl ℝ q26) _ _ (Classical.byContradiction q85) q132 :);
     (@Iff.mp (0 < q83) (¬Tropic.Good Mist.kit true true q5) q76 q78 (Mist.Rule.bridge_nn q5 q26 true q82 q133) :)
   have q136 := Tropic.Step.prod_nz Mist.kit q3 q31 q32 rfl q91 q135
   have q137 := Tropic.Step.of_zero Mist.kit q33 false (Mist.Rule.log_mul _ _ _ rfl q136)
   have q138 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro Mist.kit q38 24 q33 53 rfl rfl) q137
   have q139 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 53 20)) q129 (Tropic.Pack.spot (Nat.pow 53 24)) q138
   have q140 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q74 _ q111) _ (Tropic.Lin.plus _ _ _ _ _ q123 _ q139)
   let q142 : ℝ := Tropic.Op.sub Mist.kit q7 q17
   let q144 : ℝ := Tropic.Op.sub Mist.kit q17 q2
   have q147 := fun (q145 : Tropic.Good Mist.kit true true q2) => Mist.Rule.bridge_np q29 q21 false (Tropic.Op.maxY Mist.kit q28 q21) q127 (@Iff.mp _ _ (@Mist.Rule.eq_sign q2 q29 _ (Slack.sup_apply c c' w)) q145)
   have q149 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q38 26 q34 53 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q38 1 q9 53 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q38 12 q18 53 rfl rfl) (Tropic.Op.subRow Mist.kit q18 q9)
   have q150 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q38 27 q35 53 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q38 9 q15 53 rfl rfl) _ _ (@Tropic.spot_intro _ q38 28 _ 53 rfl rfl) rfl
   have q151 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q149) _ q150
   have q152 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q38 _ q50 _ (@Tropic.Lin.rzNeg _ q38 _ q49)) _ q151
   have q153 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q38 _ q43 _ (@Tropic.Lin.rzPlus _ q38 _ (@Tropic.Lin.rzNeg _ q38 _ q45) _ (@Tropic.Lin.rzNeg _ q38 _ q47))) _ q152
   have q154 := Tropic.spot_intro Mist.kit q38 29 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q35 q15) q37) 53 rfl rfl
   have q155 := Tropic.spot_intro Mist.kit q38 28 (Tropic.Op.add Mist.kit q35 q15) 53 rfl rfl
   have q156 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q35 q15) q37
   have q157 := Tropic.Lin.radd _ _ _ _ q154 _ _ (Tropic.spot_intro Mist.kit q38 30 q37 53 rfl rfl) _ _ q155 q156
   have q158 := Tropic.spot_intro Mist.kit q38 31 (Tropic.Op.sub Mist.kit q25 q37) 53 rfl rfl
   have q159 := Tropic.Lin.radd _ _ _ _ q158 _ _ (Tropic.spot_intro Mist.kit q38 30 q37 53 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q38 15 q25 53 rfl rfl) (Tropic.Op.subRow Mist.kit q25 q37)
   have q160 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q157) _ q159
   have q161 := Tropic.spot_intro Mist.kit q38 32 (Tropic.Op.sub Mist.kit q30 q35) 53 rfl rfl
   have q162 := Tropic.Lin.radd _ _ _ _ q161 _ _ (Tropic.spot_intro Mist.kit q38 27 q35 53 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q38 21 q30 53 rfl rfl) (Tropic.Op.subRow Mist.kit q30 q35)
   have q163 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q162) _ q63
   have q164 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q38 _ (@Tropic.Lin.radd _ q38 _ _ q41 _ _ q70 _ _ (@Tropic.spot_intro _ q38 23 _ 53 rfl rfl) rfl)) _ (@Tropic.Lin.radd _ q38 q33 _
     (Tropic.spot_intro Mist.kit q38 24 q33 53 rfl rfl) _ _ (@Tropic.spot_intro _ q38 25 _ 53 rfl rfl) _ _ (@Tropic.spot_intro _ q38 23 _ 53 rfl rfl) (@Tropic.Op.subRow _ _ _))
   have q165 := Tropic.Lin.rzPlus _ _ _ q164 _ (@Tropic.Lin.rzPlus _ q38 _ q69 _ q71)
   have q166 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q160 _ q163) _ q165
   have q167 := Tropic.Lin.ofZero _ _ true q34 _ (Tropic.Lin.rzPlus _ _ _ q153 _ q166)
   have q168 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
   have q169 := Tropic.Lin.plus _ _ _ _ _ q167 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 2))) (Tropic.Lin.ofGood _ _ _ q34 _ _ _ q39 q168)
   have q170 := Tropic.Step.of_zero Mist.kit q13 false (Mist.Rule.log_mul _ _ _ rfl q100)
   have q171 := Tropic.Lin.ofGood Mist.kit q38 true q34 false q13 (Tropic.Pack.spot (Nat.pow 53 6)) (Tropic.spot_intro Mist.kit q38 6 q13 53 rfl rfl) q170
   have q172 := Tropic.Lin.ofGood Mist.kit q38 true q34 false q19 (Tropic.Pack.spot (Nat.pow 53 11)) (Tropic.spot_intro Mist.kit q38 11 q19 53 rfl rfl) (Tropic.Step.of_zero Mist.kit q19 false q109)
   have q173 := Tropic.Lin.plus Mist.kit q38 true q34 (Tropic.Pack.spot (Nat.pow 53 6)) q171 (Tropic.Pack.spot (Nat.pow 53 11)) q172
   have q175 := Tropic.Step.inv_good Mist.kit q5 q14 rfl true false
   have q178 := fun (q176 : ¬Tropic.Good Mist.kit true false q14) => @Iff.mp (0 < q83) (¬Tropic.Good Mist.kit true true q5) q76 q78 (Iff.mp q104 (Tropic.Step.sign_cover _ _ q176))
   have q180 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q24 q36)) (Tropic.Op.leSub Mist.kit q24 q36) hc
   have q183 := fun (q174 : Tropic.Good Mist.kit false false q28) => have q179 := (Tropic.Step.prod_sign _ _ _ q36 rfl _ _ (Tropic.Step.of_zero Mist.kit q28 true q174) (Iff.mp q175 (Classical.byContradiction q178)) :);
     have q181 := (Tropic.Step.prod_sign Mist.kit q21 q24 q26 (@Eq.refl ℝ q26) false true (Classical.byContradiction q85) (Mist.Rule.bridge_nn q24 q36 true q180 q179) :);
     (@Iff.mp (0 < q83) (¬Tropic.Good Mist.kit true true q5) q76 q78 (Mist.Rule.bridge_nn q5 q26 true q82 q181) :)
   have q185 := Tropic.Step.inv_good Mist.kit q5 q14 rfl false false
   have q188 := fun (q184 : Tropic.Good Mist.kit false false q5) => have q186 := (Tropic.Step.of_zero Mist.kit q14 true (Iff.mpr q185 q184) :); (@Iff.mp (0 < q83) (¬Tropic.Good Mist.kit true true q5) q76 q78 (Iff.mp q104 q186) :)
   have q189 := Tropic.Step.prod_nz Mist.kit q28 q5 q36 rfl q183 q188
   have q190 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q35 q15) q37) false (Mist.Rule.log_mul _ _ _ rfl q189)
   have q194 := fun (q191 : Tropic.Good Mist.kit true true q24) => have q192 := (Tropic.Step.prod_sign _ _ _ q26 rfl _ _ (Classical.byContradiction q85) q191 :);
     (@Iff.mp (0 < q83) (¬Tropic.Good Mist.kit true true q5) q76 q78 (Mist.Rule.bridge_nn q5 q26 true q82 q192) :)
   have q195 := Tropic.Lin.ofGood _ _ true q34 true _ _ q158 (Mist.Rule.bridge_lr q24 q36 false q180 q194)
   have q196 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 53 29)) (Tropic.Lin.ofGood _ _ _ q34 _ _ _ q154 q190) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 31))) q195
   have q201 := fun (q197 : Tropic.Good Mist.kit true true q28) => have q198 := (Tropic.Step.prod_sign _ _ _ q36 rfl _ _ q197 (Iff.mp q175 (Classical.byContradiction q178)) :); have q199 := (Tropic.Step.prod_sign Mist.kit q21 q24 q26
     (@Eq.refl ℝ q26) false true (Classical.byContradiction q85) (Mist.Rule.bridge_nn q24 q36 true q180 q198) :); (@Iff.mp (0 < q83) (¬Tropic.Good Mist.kit true true q5) q76 q78 (Mist.Rule.bridge_nn q5 q26 true q82 q199) :)
   have q202 := Mist.Rule.bridge_l q29 q28 false (Tropic.Op.maxX Mist.kit q28 q21) q201
   have q203 := Tropic.Lin.ofGood _ _ true q34 false _ _ q161 q202
   have q204 := Tropic.Step.of_zero Mist.kit q33 true (Mist.Rule.log_mul _ _ _ rfl q136)
   have q205 := Tropic.Lin.ofGood Mist.kit q38 true q34 true q33 (Tropic.Pack.spot (Nat.pow 53 24)) (Tropic.spot_intro Mist.kit q38 24 q33 53 rfl rfl) q204
   have q206 := Tropic.Lin.plus Mist.kit q38 true q34 (Tropic.Pack.spot (Nat.pow 53 32)) q203 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 24))) q205
   have q207 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q169 _ q173) _ (Tropic.Lin.plus _ _ _ _ _ q196 _ q206)
   have q209 := fun (q148 : ¬Tropic.Good Mist.kit true true q34) => Tropic.Lin.finish Mist.kit q38 true q34 true (Tropic.Pack.spot (Nat.pow 53 26)) (Tropic.spot_intro Mist.kit q38 26 q34 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 3)) (Tropic.Pack.spot (Nat.pow 53 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 5))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 6)) (Tropic.Pack.spot (Nat.pow 53 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 5))))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 8)) (Tropic.Pack.spot (Nat.pow 53 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 53 7)) (Tropic.Pack.spot (Nat.pow 53 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 11)) (Tropic.Pack.spot (Nat.pow 53 12)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 10)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 26)) (Tropic.Pack.spot (Nat.pow 53 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 53 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 27)) (Tropic.Pack.spot (Nat.pow 53 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 28))))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 29)) (Tropic.Pack.spot (Nat.pow 53 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 28))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 53 31)) (Tropic.Pack.spot (Nat.pow 53 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 32))
     (Tropic.Pack.spot (Nat.pow 53 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 21))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 21)))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 3)) (Tropic.Pack.spot (Nat.pow 53 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 23))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 53 24)) (Tropic.Pack.spot (Nat.pow 53 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 23))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 15)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 53 25)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 22)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 4)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 6))
     (Tropic.Pack.spot (Nat.pow 53 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 29)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 31)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 32)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 53 24)))))) q207 0 (@Tropic.checked _ q38 _ 53 rfl rfl) q148
   have q211 := fun (q143 : ¬Tropic.Good Mist.kit true true q144) => Mist.Rule.bridge_s _ _ false q143 q147 (Classical.byContradiction q209)
   have q212 := @Iff.mpr _ (Tropic.Good Mist.kit true true q144) (Tropic.Op.leSub Mist.kit q17 q2) (Classical.byContradiction q211)
   have q216 := Mist.Rule.eq_sign _ _ false (sup_coord Y w (f x))
   have q217 := @Iff.mp (Tropic.Good Mist.kit true false q31) (Tropic.Good Mist.kit true false q4) q216 q86
   have q218 := Tropic.Step.prod_sign Mist.kit q3 q4 q11 (@Eq.refl ℝ q11) false false (And.left q93) q217
   have q219 := Tropic.Step.prod_sign _ _ _ q17 (Tropic.Op.divRow Mist.kit q11 q5) false _ q218 (Classical.byContradiction q178)
   have q221 := fun (q215 : Tropic.Good Mist.kit true true q17) => Tropic.Step.prod_nz Mist.kit q11 q14 q17 (Tropic.Op.divRow Mist.kit q11 q5) q100 q107 (Tropic.Step.sign_zero _ _ q219 q215)
   have q223 := fun (q1 : ¬(q2⁻¹ ≤ q6 ∧ q6 ≤ q2)) => have q214 := (fun (q141 : Tropic.Good Mist.kit true true q142) => have q213 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q142) (Tropic.Op.leSub Mist.kit q7 q17) q141 :); (q1
     (And.intro q213 q212) :) :); (Tropic.Lin.finish Mist.kit q38 true q20 true (Tropic.Pack.spot (Nat.pow 53 13)) (@Tropic.spot_intro _ _ 13 _ 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 0)) (Tropic.Pack.spot (Nat.pow 53 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 53 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 3)) (Tropic.Pack.spot (Nat.pow 53 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 5))))))
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 6)) (Tropic.Pack.spot (Nat.pow 53 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 5)))) (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 8)) (Tropic.Pack.spot (Nat.pow 53 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 7)) (Tropic.Pack.spot (Nat.pow 53 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 10))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.spot (Nat.pow 53 11)) (Tropic.Pack.spot (Nat.pow 53 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.spot (Nat.pow 53 13)) (Tropic.Pack.spot (Nat.pow 53 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 14))
                                     (Tropic.Pack.spot (Nat.pow 53 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 16))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.spot (Nat.pow 53 17)) (Tropic.Pack.spot (Nat.pow 53 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 19))
                                     (Tropic.Pack.spot (Nat.pow 53 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 20))
                                     (Tropic.Pack.spot (Nat.pow 53 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 21))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 21))))))
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 3)) (Tropic.Pack.spot (Nat.pow 53 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 23))))
                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 24)) (Tropic.Pack.spot (Nat.pow 53 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 23)))))) (Tropic.Pack.plus
                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 25))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 22))
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 4))))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 11))))) (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 19)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 20)) (Tropic.Pack.spot
                                     (Nat.pow 53 24))))) q140 0 (@Tropic.checked _ q38 _ 53 rfl rfl) (Mist.Rule.bridge_s q7 q17 false q214 q221) :)
   exact Classical.byContradiction q223)

include hom ev halg

set_option maxHeartbeats 4000000 in
private lemma after_align :
    ∃ c : Slack, ∀ w x y, ∃ r s : ℂ,
      w.sup (r • Y.coord (f x)) = w.v (a x) * Y.size w (f x) / X.size w x ^ d ∧
      w.sup (s • Y.coord (f y)) ≤ w.v (a y) * Y.size w (f y) / X.size w y ^ d ∧
      w.sup (r • Y.coord (f x) - s • Y.coord (f y)) ≤ c w * X.chord w x y := by
  choose c hc using fun i => exists_polyLip (P i) (halg i)
  obtain ⟨c', hc'⟩ := Slack.uniform c
  refine ⟨c', fun w x y => ?_⟩
  obtain ⟨r, s, hr, hs, he⟩ := X.exists_unit_align w x y
  refine ⟨r^d * a x, s^d * a y, ?_, ?_, ?_⟩
  · rw [w.sup_smul, map_mul, map_pow]
    have hr' : w.v r ^ d * X.size w x ^ d = 1 := by
      rw [← mul_pow, show w.v r * X.size w x = 1 by (set_option backward.isDefEq.respectTransparency false in
                                                     let q2 := DFunLike.coe (World.v w) r
                                                     let q3 := size X w x
                                                     let q4 := Real.log q2
                                                     let q5 := Tropic.Op.add Mist.kit q4 (Real.log q3)
                                                     let q6 := Tropic.Op.mul Mist.kit q2 q3
                                                     let q7 := Real.log q6
                                                     let q8 := Tropic.Op.sub Mist.kit q5 q7
                                                     let q9 := Tropic.Step.one Mist.kit
                                                     let q10 := Tropic.Op.sub Mist.kit q7 (Real.log q9)
                                                     let q11 := World.sup w (r • X.coord x)
                                                     let q12 := World.sup w (X.coord x)
                                                     let q13 := Tropic.Op.mul Mist.kit q2 q12
                                                     let q14 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q4 (Real.log q12)) (Real.log q13)
                                                     let q15 : (Tropic.Basis Mist.kit) := { base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q4) (Tropic.fork Mist.kit 1 (fun h =>
                                                                                              Real.log q3) fun h => q5)) (Tropic.fork Mist.kit 3 (fun h => q8) (Tropic.fork Mist.kit 4 (fun h => q7) fun h => q10))) (Tropic.fork Mist.kit 8
                                                       (Tropic.fork Mist.kit 6 (fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q11) fun h => Real.log q12)) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit q4
                                                       (Real.log q12)) (Tropic.fork Mist.kit 10 (fun h => q14) fun h => Real.log q13))) }
                                                     have q16 := Tropic.spot_intro Mist.kit q15 1 (Real.log q3) 25 rfl rfl
                                                     have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q15 0 q4 25 rfl rfl) _ _ q16 _ _ (Tropic.spot_intro Mist.kit q15 2 q5 25 rfl rfl) (@Eq.refl ℝ q5)
                                                     have q18 := Tropic.Lin.radd Mist.kit q15 q8 (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.spot_intro Mist.kit q15 3 q8 25 rfl rfl) q7 (Tropic.Pack.spot (Nat.pow 25 4))
                                                       (Tropic.spot_intro Mist.kit q15 4 q7 25 rfl rfl) q5 (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro Mist.kit q15 2 q5 25 rfl rfl) (Tropic.Op.subRow Mist.kit q5 q7)
                                                     have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ q18
                                                     have q20 := Tropic.spot_intro Mist.kit q15 6 (Real.log q9) 25 rfl rfl
                                                     have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q15 5 q10 25 rfl rfl) _ _ q20 _ _ (Tropic.spot_intro Mist.kit q15 4 q7 25 rfl rfl) (Tropic.Op.subRow Mist.kit q7
                                                       (Real.log q9))
                                                     have q22 := Tropic.spot_intro Mist.kit q15 7 (Real.log q11) 25 rfl rfl
                                                     have q23 := Tropic.Lin.req _ _ _ _ q22 _ _ q20 (Mist.Rule.eq_log _ q9 hr)
                                                     have q24 := Tropic.Lin.rzPlus _ _ _ q19 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q23)
                                                     have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q15 q4 _ (Tropic.spot_intro Mist.kit q15 0 q4 25 rfl rfl) _ _ (@Tropic.spot_intro _ q15 8 _ 25 rfl rfl) _ _
                                                       (@Tropic.spot_intro _ q15 9 _ 25 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg _ q15 _ (@Tropic.Lin.radd _ q15 q14 _ (@Tropic.spot_intro _ q15 10 q14 25 rfl rfl) _ _
                                                       (@Tropic.spot_intro _ q15 11 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ q15 9 _ 25 rfl rfl) (@Tropic.Op.subRow _ _ _)))
                                                     have q26 := @World.sup_smul w _ (@Finite.of_fintype X.ι X.fin) r (X.coord x)
                                                     have q27 := Tropic.Lin.req _ _ _ _ q22 _ _ (@Tropic.spot_intro _ q15 11 _ 25 rfl rfl) (Mist.Rule.eq_log _ _ q26)
                                                     have q28 := Tropic.spot_intro Mist.kit q15 8 (Real.log q12) 25 rfl rfl
                                                     have q29 := Tropic.Lin.req _ _ _ _ q28 _ _ q16 (Mist.Rule.eq_log _ _ (sup_coord X w x))
                                                     have q30 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q27) _ (Tropic.Lin.rzNeg _ _ _ q29)
                                                     have q31 := Tropic.Lin.rzPlus _ _ _ q24 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q30)
                                                     have q33 := @World.sup_nonneg w _ (@Finite.of_fintype X.ι X.fin) (X.coord x)
                                                     have q37 := fun (q32 : Tropic.Good Mist.kit false false q2) => have q34 := (Tropic.Step.prod_sign Mist.kit q2 q12 q13 (@Eq.refl ℝ q13) true false
                                                       (Tropic.Step.of_zero Mist.kit q2 true q32) q33 :); have q35 := (@Iff.mpr (Tropic.Good Mist.kit true true q11) (Tropic.Good Mist.kit true true q13)
                                                       (Mist.Rule.eq_sign _ _ true q26) q34 :); have q36 := (@Iff.mp (Tropic.Good Mist.kit true true q11) (Tropic.Good Mist.kit true true q9) (Mist.Rule.eq_sign _ q9 true hr) q35 :);
                                                       (Tropic.Step.pos_one _ q36 :)
                                                     have q39 := @Mist.Abs.basic ℂ Complex.instField (World.v w) r
                                                     have q44 := fun (q38 : Tropic.Good Mist.kit false false q3) => have q40 := (@Iff.mpr (Tropic.Good Mist.kit true true q12) (Tropic.Good Mist.kit true true q3) (Mist.Rule.eq_sign _ _ true
                                                       (sup_coord X w x)) (Tropic.Step.of_zero Mist.kit q3 true q38) :); have q41 := (Tropic.Step.prod_sign Mist.kit q2 q12 q13 (@Eq.refl ℝ q13) false true (And.left q39) q40 :);
                                                       have q42 := (@Iff.mpr (Tropic.Good Mist.kit true true q11) (Tropic.Good Mist.kit true true q13) (Mist.Rule.eq_sign _ _ true q26) q41 :); have q43 := (@Iff.mp
                                                       (Tropic.Good Mist.kit true true q11) (Tropic.Good Mist.kit true true q9) (Mist.Rule.eq_sign _ q9 true hr) q42 :); (Tropic.Step.pos_one _ q43 :)
                                                     have q45 := Tropic.Step.prod_nz Mist.kit q2 q3 q6 rfl q37 q44
                                                     have q46 := Tropic.Step.of_zero Mist.kit q8 true (Mist.Rule.log_mul _ _ _ rfl q45)
                                                     have q47 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro Mist.kit q15 3 q8 25 rfl rfl) q46
                                                     have q52 := fun (q48 : Tropic.Good Mist.kit false false q12) => have q49 := (Tropic.Step.prod_sign Mist.kit q2 q12 q13 (@Eq.refl ℝ q13) false true (And.left q39)
                                                       (Tropic.Step.of_zero Mist.kit q12 true q48) :); have q50 := (@Iff.mpr (Tropic.Good Mist.kit true true q11) (Tropic.Good Mist.kit true true q13) (Mist.Rule.eq_sign _ _ true q26) q49 :);
                                                       have q51 := (@Iff.mp (Tropic.Good Mist.kit true true q11) (Tropic.Good Mist.kit true true q9) (Mist.Rule.eq_sign _ q9 true hr) q50 :); (Tropic.Step.pos_one _ q51 :)
                                                     have q53 := Tropic.Step.prod_nz Mist.kit q2 q12 q13 rfl q37 q52
                                                     have q54 := Tropic.Step.of_zero Mist.kit q14 false (Mist.Rule.log_mul _ _ _ rfl q53)
                                                     have q55 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro Mist.kit q15 10 q14 25 rfl rfl) q54
                                                     have q56 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) q47 (Tropic.Pack.spot (Nat.pow 25 10)) q55
                                                     have q57 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q31) _ q56
                                                     let q59 := Tropic.Op.sub Mist.kit q6 q9
                                                     have q62 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q15 _ (@Tropic.Lin.radd _ q15 q4 _ (Tropic.spot_intro Mist.kit q15 0 q4 25 rfl rfl) _ _ q28 _ _
                                                       (@Tropic.spot_intro _ q15 9 _ 25 rfl rfl) rfl)) _ (@Tropic.Lin.radd _ q15 q14 _ (Tropic.spot_intro Mist.kit q15 10 q14 25 rfl rfl) _ _ (@Tropic.spot_intro _ q15 11 _ 25 rfl rfl) _ _
                                                       (@Tropic.spot_intro _ q15 9 _ 25 rfl rfl) (@Tropic.Op.subRow _ _ _))
                                                     have q63 := Tropic.Lin.rzPlus _ _ _ q62 _ (@Tropic.Lin.rzPlus _ q15 _ q27 _ q29)
                                                     have q64 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q15 _ (@Tropic.Lin.rzPlus _ q15 _ q17 _ (@Tropic.Lin.rzNeg _ q15 _ q18)) _ (@Tropic.Lin.rzPlus _ q15 _
                                                       (@Tropic.Lin.rzNeg _ q15 _ q21) _ (@Tropic.Lin.rzNeg _ q15 _ q23))) _ q63
                                                     have q65 := Tropic.Step.of_zero Mist.kit q8 false (Mist.Rule.log_mul _ _ _ rfl q45)
                                                     have q66 := Tropic.Lin.ofGood Mist.kit q15 true q10 false q8 (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.spot_intro Mist.kit q15 3 q8 25 rfl rfl) q65
                                                     have q67 := Tropic.Step.of_zero Mist.kit q14 true (Mist.Rule.log_mul _ _ _ rfl q53)
                                                     have q68 := Tropic.Lin.ofGood Mist.kit q15 true q10 true q14 (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.spot_intro Mist.kit q15 10 q14 25 rfl rfl) q67
                                                     have q69 := Tropic.Lin.plus Mist.kit q15 true q10 (Tropic.Pack.spot (Nat.pow 25 3)) q66 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) q68
                                                     have q70 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q64) _ q69
                                                     have q72 := fun (q61 : ¬Tropic.Good Mist.kit true true q10) => Tropic.Lin.finish Mist.kit q15 true q10 true (Tropic.Pack.spot (Nat.pow 25 5))
                                                       (Tropic.spot_intro Mist.kit q15 5 q10 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                       (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                       (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
                                                       (Nat.pow 25 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                       (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10))
                                                       (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 25 11)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                       (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))))) q70 0 (@Tropic.checked _ q15 _ 25 rfl rfl) q61
                                                     have q74 := fun (q60 : ¬Tropic.Good Mist.kit true true q59) => Mist.Rule.bridge_s _ _ false q60 (Tropic.Step.pos_one Mist.kit) (Classical.byContradiction q72)
                                                     have q79 := @Iff.mp (Tropic.Good Mist.kit true false q12) (Tropic.Good Mist.kit true false q3) (Mist.Rule.eq_sign _ _ false (sup_coord X w x)) q33
                                                     have q80 := Tropic.Step.prod_sign Mist.kit q2 q3 q6 (@Eq.refl ℝ q6) false false (And.left q39) q79
                                                     have q82 := fun (q78 : Tropic.Good Mist.kit true true q6) => Tropic.Step.prod_nz Mist.kit q2 q3 q6 (@Eq.refl ℝ q6) q37 q44 (Tropic.Step.sign_zero _ _ q80 q78)
                                                     have q84 := fun (q1 : ¬q2 * q3 = 1) => have q77 := (fun (q58 : Tropic.Good Mist.kit true false q59) => have q75 := (Tropic.Step.sign_zero _ _ q58 (Classical.byContradiction q74) :);
                                                       have q76 := (@Iff.mpr (q2 * q3 = 1) (Tropic.Good Mist.kit false false q59) (Tropic.Op.eqSub Mist.kit q6 q9) q75 :); (q1 q76 :) :);
                                                       (Tropic.Lin.finish Mist.kit q15 true q10 false (Tropic.Pack.spot (Nat.pow 25 5)) (@Tropic.spot_intro _ _ 5 _ 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                          (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))))
                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))
                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                          (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                          (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                          (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.swap
                                                          (Tropic.Pack.spot (Nat.pow 25 1)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.spot (Nat.pow 25 10)))) q57 0
                                                          (@Tropic.checked _ q15 _ 25 rfl rfl) (Mist.Rule.bridge_sr q6 q9 false q77 q82) :)
                                                     exact Classical.byContradiction q84), one_pow]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := DFunLike.coe (World.v w) r ^ d
     let q3 := DFunLike.coe (World.v w) (a x)
     let q4 := World.sup w (Y.coord (f x))
     let q5 := size Y w (f x)
     let q6 := size X w x ^ d
     let q7 := Real.log q3
     let q8 : ℝ := Tropic.Op.add Mist.kit (Real.log q2) q7
     let q9 : ℝ := Tropic.Op.mul Mist.kit q2 q3
     let q10 := Real.log q9
     let q11 : ℝ := Tropic.Op.sub Mist.kit q8 q10
     let q12 : ℝ := Tropic.Op.add Mist.kit q10 (Real.log q4)
     let q13 : ℝ := Tropic.Op.mul Mist.kit q9 q4
     let q14 := Real.log q13
     let q15 : ℝ := Tropic.Op.sub Mist.kit q12 q14
     let q16 : ℝ := Tropic.Op.add Mist.kit q7 (Real.log q5)
     let q17 : ℝ := Tropic.Op.mul Mist.kit q3 q5
     let q18 := Real.log q17
     let q19 : ℝ := Tropic.Op.sub Mist.kit q16 q18
     let q20 : ℝ := Tropic.Op.inv Mist.kit q6
     let q21 : ℝ := Tropic.Op.add Mist.kit q18 (Real.log q20)
     let q22 : ℝ := Tropic.Op.div Mist.kit q17 q6
     let q23 := Real.log q22
     let q24 : ℝ := Tropic.Op.sub Mist.kit q21 q23
     let q25 : ℝ := Tropic.Op.sub Mist.kit q14 q23
     let q26 : ℝ := Tropic.Op.mul Mist.kit q2 q6
     let q27 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) (Real.log q26)
     let q28 : ℝ := Tropic.Step.one Mist.kit
     let q29 : (Tropic.Basis Mist.kit) := { base := 49, env := Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) (Tropic.fork Mist.kit 1 (fun h => q7) fun h => q8))
                                              (Tropic.fork Mist.kit 3 (fun h => q11) (Tropic.fork Mist.kit 4 (fun h => q10) fun h => Real.log q4))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => q12) (Tropic.fork Mist.kit 7
                                              (fun h => q15) fun h => q14)) (Tropic.fork Mist.kit 9 (fun h => Real.log q5) (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q19)))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 14
       (Tropic.fork Mist.kit 12 (fun h => q18) (Tropic.fork Mist.kit 13 (fun h => Real.log q20) fun h => Real.log q6)) (Tropic.fork Mist.kit 15 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 16 (fun h => q21) fun h => q24)))
       (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 18 (fun h => q23) (Tropic.fork Mist.kit 19 (fun h => q25) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6))) (Tropic.fork Mist.kit 21 (fun h => q27) (Tropic.fork Mist.kit 22
       (fun h => Real.log q26) fun h => Real.log q28)))) }
     have q30 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q29 3 q11 49 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q29 4 q10 49 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q29 2 q8 49 rfl rfl) (Tropic.Op.subRow Mist.kit q8 q10)
     have q31 := Tropic.spot_intro Mist.kit q29 5 (Real.log q4) 49 rfl rfl
     have q32 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q29 4 q10 49 rfl rfl) _ _ q31 _ _ (Tropic.spot_intro Mist.kit q29 6 q12 49 rfl rfl) rfl
     have q33 := Tropic.Lin.rzPlus _ _ _ q30 _ (Tropic.Lin.rzNeg _ _ _ q32)
     have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 49 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 49 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 49 rfl rfl) rfl)) _ q33
     have q35 := Tropic.Lin.radd Mist.kit q29 q19 (Tropic.Pack.spot (Nat.pow 49 11)) (Tropic.spot_intro Mist.kit q29 11 q19 49 rfl rfl) q18 (Tropic.Pack.spot (Nat.pow 49 12)) (Tropic.spot_intro Mist.kit q29 12 q18 49 rfl rfl) q16
       (Tropic.Pack.spot (Nat.pow 49 10)) (Tropic.spot_intro Mist.kit q29 10 q16 49 rfl rfl) (Tropic.Op.subRow Mist.kit q16 q18)
     have q36 := Tropic.Lin.rzNeg Mist.kit q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 11)) (Tropic.Pack.spot (Nat.pow 49 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 10)))) q35
     have q37 := Tropic.spot_intro Mist.kit q29 13 (Real.log q20) 49 rfl rfl
     have q38 := Tropic.spot_intro Mist.kit q29 14 (Real.log q6) 49 rfl rfl
     have q39 := Tropic.spot_intro Mist.kit q29 15 (Tropic.Step.zero Mist.kit) 49 rfl rfl
     have q40 := Tropic.Lin.radd _ _ _ _ q37 _ _ q38 _ _ q39 (Mist.Rule.log_inv q6)
     have q41 := Tropic.Lin.rzPlus _ _ _ q36 _ (Tropic.Lin.rzNeg _ _ _ q40)
     have q42 := Tropic.Lin.radd Mist.kit q29 q15 (Tropic.Pack.spot (Nat.pow 49 7)) (Tropic.spot_intro Mist.kit q29 7 q15 49 rfl rfl) q14 (Tropic.Pack.spot (Nat.pow 49 8)) (Tropic.spot_intro Mist.kit q29 8 q14 49 rfl rfl) q12
       (Tropic.Pack.spot (Nat.pow 49 6)) (Tropic.spot_intro Mist.kit q29 6 q12 49 rfl rfl) (Tropic.Op.subRow Mist.kit q12 q14)
     have q43 := Tropic.spot_intro Mist.kit q29 9 (Real.log q5) 49 rfl rfl
     have q44 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q29 1 q7 49 rfl rfl) _ _ q43 _ _ (Tropic.spot_intro Mist.kit q29 10 q16 49 rfl rfl) rfl
     have q45 := Tropic.Lin.rzPlus Mist.kit q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 7)) (Tropic.Pack.spot (Nat.pow 49 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 6)))) q42 (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 1)) (Tropic.Pack.spot (Nat.pow 49 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 10)))) q44
     have q46 := Tropic.Lin.rzPlus _ _ _ q34 _ (Tropic.Lin.rzPlus _ _ _ q45 _ q41)
     have q47 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q29 12 q18 49 rfl rfl) _ _ q37 _ _ (Tropic.spot_intro Mist.kit q29 16 q21 49 rfl rfl) rfl
     have q48 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q29 19 q25 49 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q29 18 q23 49 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q29 8 q14 49 rfl rfl) (Tropic.Op.subRow Mist.kit q14 q23)
     have q49 := Tropic.Lin.radd Mist.kit q29 q24 (Tropic.Pack.spot (Nat.pow 49 17)) (Tropic.spot_intro Mist.kit q29 17 q24 49 rfl rfl) q23 (Tropic.Pack.spot (Nat.pow 49 18)) (Tropic.spot_intro Mist.kit q29 18 q23 49 rfl rfl) q21
       (Tropic.Pack.spot (Nat.pow 49 16)) (Tropic.spot_intro Mist.kit q29 16 q21 49 rfl rfl) (Tropic.Op.subRow Mist.kit q21 q23)
     have q50 := Tropic.Lin.rzNeg Mist.kit q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 17)) (Tropic.Pack.spot (Nat.pow 49 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 16)))) q49
     have q51 := Tropic.Lin.rzPlus _ _ _ q47 _ (Tropic.Lin.rzPlus _ _ _ q50 _ q48)
     have q52 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q29 _ _ (@Tropic.spot_intro _ q29 0 _ 49 rfl rfl) _ _ q38 _ _ (@Tropic.spot_intro _ q29 20 _ 49 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg _ q29 _ (@Tropic.Lin.radd _ q29 q27 _
       (@Tropic.spot_intro _ q29 21 q27 49 rfl rfl) _ _ (@Tropic.spot_intro _ q29 22 _ 49 rfl rfl) _ _ (@Tropic.spot_intro _ q29 20 _ 49 rfl rfl) (@Tropic.Op.subRow _ _ _)))
     have q53 := Tropic.Lin.req _ _ _ _ q31 _ _ q43 (Mist.Rule.eq_log _ _ (sup_coord Y w (f x)))
     have q54 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req _ q29 _ _ (@Tropic.spot_intro _ q29 22 _ 49 rfl rfl) _ _ (@Tropic.spot_intro _ q29 23 _ 49 rfl rfl) (@Mist.Rule.eq_log q26 q28 hr')) _ q53
     have q55 := Tropic.Lin.rzPlus _ _ _ q51 _ (Tropic.Lin.rzPlus _ _ _ q52 _ q54)
     have q56 := Tropic.Lin.ofZero _ _ true q25 _ (Tropic.Lin.rzPlus _ _ _ q46 _ q55)
     have q57 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
     have q58 := Tropic.Lin.plus _ _ _ _ _ q56 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 15))) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q39 q57)
     have q60 := Tropic.Step.inv_good Mist.kit q6 q20 rfl true false
     have q62 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q6
     have q63 := @IsStrictOrderedRing.toPosMulStrictMono _ _ _ Real.instIsStrictOrderedRing
     have q64 := @pow_pos _ _ _ _ q63 Real.instZeroLEOneClass (size_pos X w x) d
     have q65 := Tropic.Step.inv_good Mist.kit q6 q20 rfl true true
     have q67 := fun (q61 : ¬Tropic.Good Mist.kit true false q20) => @Iff.mp (0 < size X w x ^ d :) (¬Tropic.Good Mist.kit true true q6) q62 q64 (Iff.mp q65 (Tropic.Step.sign_cover _ _ q61))
     have q70 := fun (q59 : Tropic.Good Mist.kit false false q2) => have q68 := (Tropic.Step.prod_sign _ _ _ q26 rfl _ _ (Tropic.Step.of_zero Mist.kit q2 true q59) (Iff.mp q60 (Classical.byContradiction q67)) :); have q69 := (@Iff.mp
       (Tropic.Good Mist.kit true true q26) (Tropic.Good Mist.kit true true q28) (Mist.Rule.eq_sign _ q28 true hr') q68 :); (Tropic.Step.pos_one _ q69 :)
     let q73 : ℝ := Tropic.Op.sub Mist.kit q13 q22
     have q75 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q29 _ (@Tropic.Lin.radd _ q29 _ _ (@Tropic.spot_intro _ q29 0 _ 49 rfl rfl) q7 _ (Tropic.spot_intro Mist.kit q29 1 q7 49 rfl rfl) q8 _
       (Tropic.spot_intro Mist.kit q29 2 q8 49 rfl rfl) rfl) _ (@Tropic.Lin.rzPlus _ q29 _ (@Tropic.Lin.rzNeg _ q29 _ q30) _ q32)) _ (@Tropic.Lin.rzPlus _ q29 _ (@Tropic.Lin.rzPlus _ q29 _ (@Tropic.Lin.rzNeg _ q29 _ q42) _
       (@Tropic.Lin.rzNeg _ q29 _ q44)) _ (@Tropic.Lin.rzPlus _ q29 _ q35 _ q40))
     have q76 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q29 _ (@Tropic.Lin.radd _ q29 _ _ (@Tropic.spot_intro _ q29 0 _ 49 rfl rfl) _ _ q38 _ _ (@Tropic.spot_intro _ q29 20 _ 49 rfl rfl) rfl)) _ (@Tropic.Lin.radd _ q29 q27 _
       (@Tropic.spot_intro _ q29 21 q27 49 rfl rfl) _ _ (@Tropic.spot_intro _ q29 22 _ 49 rfl rfl) _ _ (@Tropic.spot_intro _ q29 20 _ 49 rfl rfl) (@Tropic.Op.subRow _ _ _))
     have q77 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q29 _ (@Tropic.Lin.req _ q29 _ _ (@Tropic.spot_intro _ q29 22 _ 49 rfl rfl) _ _ (@Tropic.spot_intro _ q29 23 _ 49 rfl rfl) (@Mist.Rule.eq_log q26 q28 hr'))) _
       (@Tropic.Lin.rzNeg _ q29 _ q53)
     have q78 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q29 _ (@Tropic.Lin.rzNeg _ q29 _ q47) _ (@Tropic.Lin.rzPlus _ q29 _ q49 _ (@Tropic.Lin.rzNeg _ q29 _ q48))) _ (Tropic.Lin.rzPlus _ _ _ q76 _ q77)
     have q79 := Tropic.Lin.ofZero _ _ true q25 _ (Tropic.Lin.rzPlus _ _ _ q75 _ q78)
     have q80 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
     have q81 := Tropic.Lin.plus _ _ _ _ _ q79 (Tropic.Pack.spot (Nat.pow 49 15)) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q39 q80)
     have q83 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (a x)
     have q84 := Mist.Rule.eq_sign _ _ false (sup_coord Y w (f x))
     have q85 := @World.sup_nonneg w _ (@Finite.of_fintype Y.ι Y.fin) (Y.coord (f x))
     have q86 := @Iff.mp (Tropic.Good Mist.kit true false q4) (Tropic.Good Mist.kit true false q5) q84 q85
     have q87 := Tropic.Step.prod_sign Mist.kit q3 q5 q17 (@Eq.refl ℝ q17) false false (And.left q83) q86
     have q88 := Tropic.Step.prod_sign _ _ _ q22 (Tropic.Op.divRow Mist.kit q17 q6) false _ q87 (Classical.byContradiction q67)
     have q89 := And.right (Mist.powFacts (DFunLike.coe (World.v w) r) d)
     have q90 := @Mist.Abs.basic ℂ Complex.instField (World.v w) r
     have q91 := Tropic.Op.impApp _ _ (And.left q89) (And.left q90)
     have q99 := @Iff.mp (1 ≤ q5) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q28 q5)) (Tropic.Op.leSub Mist.kit q28 q5) (one_le_size Y w (f x))
     have q102 := fun (q98 : Tropic.Good Mist.kit false false q4) => have q100 := (@Iff.mp (Tropic.Good Mist.kit true true q4) (Tropic.Good Mist.kit true true q5) (Mist.Rule.eq_sign _ _ true (sup_coord Y w (f x)))
       (Tropic.Step.of_zero Mist.kit q4 true q98) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q28 q5 true q99 q100) :)
     have q109 := fun (q107 : Tropic.Good Mist.kit false false q5) => have q108 := (Mist.Rule.bridge_nn q28 q5 true q99 (Tropic.Step.of_zero Mist.kit q5 true q107) :); (Tropic.Step.pos_one _ q108 :)
     have q116 := fun (q113 : Tropic.Good Mist.kit false false q20) => have q114 := (Iff.mp q65 (Tropic.Step.of_zero Mist.kit q20 true q113) :); (@Iff.mp (0 < size X w x ^ d :) (¬Tropic.Good Mist.kit true true q6) q62 q64 q114 :)
     have q122 := Tropic.Step.inv_good Mist.kit q6 q20 rfl false false
     have q125 := fun (q121 : Tropic.Good Mist.kit false false q6) => have q123 := (Tropic.Step.of_zero Mist.kit q20 true (Iff.mpr q122 q121) :);
       (@Iff.mp (0 < size X w x ^ d :) (¬Tropic.Good Mist.kit true true q6) q62 q64 (Iff.mp q65 q123) :)
     have q126 := Tropic.Step.prod_nz Mist.kit q2 q6 q26 rfl q70 q125
     have q127 := Tropic.Step.of_zero Mist.kit q27 true (Mist.Rule.log_mul _ _ _ rfl q126)
     have q128 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro Mist.kit q29 21 q27 49 rfl rfl) q127
     have q129 := Tropic.spot_intro Mist.kit q29 23 (Real.log q28) 49 rfl rfl
     have q130 := Tropic.Step.of_zero Mist.kit (Real.log q28) true Real.log_one
     have q131 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 21))) q128 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 23))) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q129 q130)
     have q137 := fun (q74 : ¬Tropic.Good Mist.kit true true q73) => have q94 := (fun (q82 : Tropic.Good Mist.kit false false q3) => have q92 := (Tropic.Step.prod_sign Mist.kit q2 q3 q9 (@Eq.refl ℝ q9) false true q91
       (Tropic.Step.of_zero Mist.kit q3 true q82) :); have q93 := (Tropic.Step.prod_sign _ _ _ _ rfl true false q92 q85 :); (Mist.Rule.bridge_pn q13 q22 false q74 q88 q93 :) :);
       have q95 := (Tropic.Step.prod_nz Mist.kit q2 q3 q9 rfl q70 q94 :); have q96 := (Tropic.Step.of_zero Mist.kit q11 false (Mist.Rule.log_mul _ _ _ rfl q95) :); have q97 := (Tropic.Lin.ofGood _ _ _ q25 _ _ _
       (Tropic.spot_intro Mist.kit q29 3 q11 49 rfl rfl) q96 :); have q103 := (Tropic.Step.prod_nz Mist.kit q9 q4 q13 (@Eq.refl ℝ q13) q95 q102 :); have q104 := (Tropic.Step.of_zero Mist.kit q15 false (Mist.Rule.log_mul _ _ _ rfl q103) :);
       have q105 := (Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro Mist.kit q29 7 q15 49 rfl rfl) q104 :); have q106 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 49 3)) q97 (Tropic.Pack.spot (Nat.pow 49 7)) q105 :);
       have q110 := (Tropic.Step.prod_nz Mist.kit q3 q5 q17 rfl q94 q109 :); have q111 := (Tropic.Step.of_zero Mist.kit q19 true (Mist.Rule.log_mul _ _ _ rfl q110) :); have q112 := (Tropic.Lin.ofGood _ _ _ q25 _ _ _
       (Tropic.spot_intro Mist.kit q29 11 q19 49 rfl rfl) q111 :); have q117 := (Tropic.Step.prod_nz Mist.kit q17 q20 q22 (Tropic.Op.divRow Mist.kit q17 q6) q110 q116 :); have q118 := (Mist.Rule.log_mul _ _ _
       (Tropic.Op.divRow Mist.kit q17 q6) q117 :); have q119 := (Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro Mist.kit q29 17 q24 49 rfl rfl) (Tropic.Step.of_zero Mist.kit q24 true q118) :); have q120 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 11))) q112 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 17))) q119 :); have q132 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q81 _ q106) _
       (Tropic.Lin.plus _ _ _ _ _ q120 _ q131) :); have q135 := (fun (q133 : Tropic.Good Mist.kit true true q22) => Tropic.Step.prod_nz Mist.kit q17 q20 q22 (Tropic.Op.divRow Mist.kit q17 q6) q110 q116
       (Tropic.Step.sign_zero _ _ q88 q133) :); (Tropic.Lin.finish Mist.kit q29 true q25 true (Tropic.Pack.spot (Nat.pow 49 19)) (Tropic.spot_intro Mist.kit q29 19 q25 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 0)) (Tropic.Pack.spot (Nat.pow 49 1))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 49 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 3)) (Tropic.Pack.spot (Nat.pow 49 4)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 4)) (Tropic.Pack.spot (Nat.pow 49 5))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 49 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 7)) (Tropic.Pack.spot
                                                   (Nat.pow 49 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 1)) (Tropic.Pack.spot
                                                   (Nat.pow 49 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 11)) (Tropic.Pack.spot
                                                   (Nat.pow 49 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 13)) (Tropic.Pack.spot (Nat.pow 49 14)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 15))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 12))
                                                   (Tropic.Pack.spot (Nat.pow 49 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 17))
                                                   (Tropic.Pack.spot (Nat.pow 49 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 16)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 19))
                                                   (Tropic.Pack.spot (Nat.pow 49 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 49 0)) (Tropic.Pack.spot (Nat.pow 49 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 49 21)) (Tropic.Pack.spot (Nat.pow 49 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 20))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 49 22)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 23))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 49 9))))))))) (Tropic.Pack.spot (Nat.pow 49 15))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 3)) (Tropic.Pack.spot (Nat.pow 49 7)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 17)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 21)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 23)))))) q132 0 (@Tropic.checked _ q29 _ 49 rfl rfl) (Mist.Rule.bridge_s q13 q22 false q74 q135) :)
     have q143 := Tropic.Step.prod_sign Mist.kit q2 q3 q9 rfl false false q91 (And.left q83)
     have q144 := Tropic.Step.prod_sign _ _ _ _ rfl false false q143 q85
     have q160 := Tropic.Step.of_zero Mist.kit q27 false (Mist.Rule.log_mul _ _ _ rfl q126)
     have q161 := Tropic.Lin.ofGood Mist.kit q29 true q25 false q27 (Tropic.Pack.spot (Nat.pow 49 21)) (Tropic.spot_intro Mist.kit q29 21 q27 49 rfl rfl) q160
     have q162 := Tropic.Step.of_zero Mist.kit (Real.log q28) false Real.log_one
     have q163 := Tropic.Lin.plus Mist.kit q29 true q25 (Tropic.Pack.spot (Nat.pow 49 21)) q161 (Tropic.Pack.spot (Nat.pow 49 23)) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q129 q162)
     have q169 := fun (q1 : ¬q2 * q3 * q4 = q3 * q5 / q6) => have q140 := (fun (q72 : Tropic.Good Mist.kit true false q73) => have q138 := (Tropic.Step.sign_zero _ _ q72 (Classical.byContradiction q137) :); have q139 := (@Iff.mpr _
       (Tropic.Good Mist.kit false false q73) (Tropic.Op.eqSub Mist.kit q13 q22) q138 :); (q1 q139 :) :); have q145 := (fun (q71 : Tropic.Good Mist.kit false false q3) => have q141 := (Tropic.Step.prod_sign _ _ _ q17 rfl _ _
       (Tropic.Step.of_zero Mist.kit q3 true q71) q86 :); have q142 := (Tropic.Step.prod_sign _ _ _ q22 (Tropic.Op.divRow Mist.kit q17 q6) true _ q141 (Classical.byContradiction q67) :);
       (Mist.Rule.bridge_pn q13 q22 true q140 q142 q144 :) :); have q146 := (Tropic.Step.prod_nz Mist.kit q2 q3 q9 rfl q70 q145 :); have q147 := (Tropic.Step.of_zero Mist.kit q11 true (Mist.Rule.log_mul _ _ _ rfl q146) :);
       have q148 := (Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro Mist.kit q29 3 q11 49 rfl rfl) q147 :); have q149 := (Tropic.Step.prod_nz Mist.kit q9 q4 q13 (@Eq.refl ℝ q13) q146 q102 :);
       have q150 := (Tropic.Step.of_zero Mist.kit q15 true (Mist.Rule.log_mul _ _ _ rfl q149) :); have q151 := (Tropic.Lin.ofGood Mist.kit q29 true q25 true q15 (Tropic.Pack.spot (Nat.pow 49 7))
       (Tropic.spot_intro Mist.kit q29 7 q15 49 rfl rfl) q150 :); have q152 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 3))) q148 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 7))) q151 :);
       have q153 := (Tropic.Step.prod_nz Mist.kit q3 q5 q17 rfl q145 q109 :); have q154 := (Tropic.Step.of_zero Mist.kit q19 false (Mist.Rule.log_mul _ _ _ rfl q153) :); have q155 := (Tropic.Lin.ofGood Mist.kit q29 true q25 false q19
       (Tropic.Pack.spot (Nat.pow 49 11)) (Tropic.spot_intro Mist.kit q29 11 q19 49 rfl rfl) q154 :); have q156 := (Tropic.Step.prod_nz Mist.kit q17 q20 q22 (Tropic.Op.divRow Mist.kit q17 q6) q153 q116 :);
       have q157 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q17 q6) q156 :); have q158 := (Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro Mist.kit q29 17 q24 49 rfl rfl) (Tropic.Step.of_zero Mist.kit q24 false q157) :);
       have q159 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 49 11)) q155 (Tropic.Pack.spot (Nat.pow 49 17)) q158 :); have q164 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q58 _ q152) _
       (Tropic.Lin.plus _ _ _ _ _ q159 _ q163) :); have q167 := (fun (q165 : Tropic.Good Mist.kit true true q13) => Tropic.Step.prod_nz Mist.kit q9 q4 q13 (@Eq.refl ℝ q13) q146 q102 (Tropic.Step.sign_zero _ _ q144 q165) :);
       (Tropic.Lin.finish Mist.kit q29 true q25 false (Tropic.Pack.spot (Nat.pow 49 19)) (@Tropic.spot_intro _ _ 19 _ 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 0)) (Tropic.Pack.spot (Nat.pow 49 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 3)) (Tropic.Pack.spot (Nat.pow 49 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 4))
          (Tropic.Pack.spot (Nat.pow 49 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 7)) (Tropic.Pack.spot
          (Nat.pow 49 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 1)) (Tropic.Pack.spot (Nat.pow 49 9))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 49 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 11)) (Tropic.Pack.spot (Nat.pow 49 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 10)))))
          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 13)) (Tropic.Pack.spot (Nat.pow 49 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 15)))))))) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 12)) (Tropic.Pack.spot (Nat.pow 49 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 17)) (Tropic.Pack.spot (Nat.pow 49 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 19))
          (Tropic.Pack.spot (Nat.pow 49 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 0)) (Tropic.Pack.spot
          (Nat.pow 49 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 20)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 21)) (Tropic.Pack.spot (Nat.pow 49 22))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 49 20)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 22)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 23)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 5))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 9)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 3))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 49 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 11)) (Tropic.Pack.spot (Nat.pow 49 17))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 21)) (Tropic.Pack.spot (Nat.pow 49 23))))) q164 0
          (@Tropic.checked _ q29 _ 49 rfl rfl) (Mist.Rule.bridge_sr q13 q22 false q140 q167) :)
     exact Classical.byContradiction q169)
  · rw [w.sup_smul, map_mul, map_pow]
    have hs' : w.v s ^ d * X.size w y ^ d ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (by (set_option backward.isDefEq.respectTransparency false in
                             have q7 := fun (q1 : ¬0 ≤ DFunLike.coe (World.v w) s * size X w y) => have q4 := (fun (q2 : Tropic.Good Mist.kit true false (size X w y)) => have q3 := (Tropic.Step.prod_sign _ (DFunLike.coe (World.v w) s) _
                               (Tropic.Op.mul Mist.kit (DFunLike.coe (World.v w) s) (size X w y)) rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ s)) q2 :); (q1 q3 :) :); have q5 := (Mist.Rule.bridge_np (Tropic.Step.one Mist.kit)
                               (size X w y) true (@Iff.mp _ _ (@Tropic.Op.leSub _ _ _) (@one_le_size X w y)) q4 :); have q6 := (Tropic.Step.sign_cover Mist.kit (Tropic.Step.one Mist.kit) q5 :); (Tropic.Step.pos_one _ q6 :)
                             exact Classical.byContradiction q7)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                       let q2 := DFunLike.coe (World.v w) s
                                                                       let q3 := size X w y
                                                                       let q4 := Real.log q2
                                                                       let q5 := Tropic.Op.add Mist.kit q4 (Real.log q3)
                                                                       let q6 := Tropic.Op.mul Mist.kit q2 q3
                                                                       let q7 := Real.log q6
                                                                       let q8 := Tropic.Op.sub Mist.kit q5 q7
                                                                       let q9 := Tropic.Step.one Mist.kit
                                                                       let q10 := Tropic.Op.sub Mist.kit q7 (Real.log q9)
                                                                       let q11 := World.sup w (s • X.coord y)
                                                                       let q12 := Real.log q11
                                                                       let q13 := World.sup w (X.coord y)
                                                                       let q14 := Tropic.Op.mul Mist.kit q2 q13
                                                                       let q15 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q4 (Real.log q13)) (Real.log q14)
                                                                       let q16 : (Tropic.Basis Mist.kit) := { base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q4) (Tropic.fork Mist.kit 1
                                                                                                                (fun h => Real.log q3) fun h => q5)) (Tropic.fork Mist.kit 3 (fun h => q8) (Tropic.fork Mist.kit 4 (fun h => q7) fun h => q10)))
                                                                                                                (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h =>
                                                                         Tropic.Op.sub Mist.kit q12 (Real.log q9)) fun h => q12)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Real.log q13) fun h => Tropic.Op.add Mist.kit q4
                                                                         (Real.log q13)) (Tropic.fork Mist.kit 11 (fun h => q15) fun h => Real.log q14))) }
                                                                       have q17 := Tropic.spot_intro Mist.kit q16 1 (Real.log q3) 27 rfl rfl
                                                                       have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q16 0 q4 27 rfl rfl) _ _ q17 _ _ (Tropic.spot_intro Mist.kit q16 2 q5 27 rfl rfl) (@Eq.refl ℝ q5)
                                                                       have q19 := Tropic.Lin.radd Mist.kit q16 q8 (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.spot_intro Mist.kit q16 3 q8 27 rfl rfl) q7 (Tropic.Pack.spot (Nat.pow 27 4))
                                                                         (Tropic.spot_intro Mist.kit q16 4 q7 27 rfl rfl) q5 (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.spot_intro Mist.kit q16 2 q5 27 rfl rfl)
                                                                         (Tropic.Op.subRow Mist.kit q5 q7)
                                                                       have q20 := Tropic.Lin.rzNeg Mist.kit q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 27 2)))) q19
                                                                       have q21 := Tropic.spot_intro Mist.kit q16 6 (Real.log q9) 27 rfl rfl
                                                                       have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q16 5 q10 27 rfl rfl) _ _ q21 _ _ (Tropic.spot_intro Mist.kit q16 4 q7 27 rfl rfl)
                                                                         (Tropic.Op.subRow Mist.kit q7 (Real.log q9))
                                                                       have q23 := Tropic.Lin.rzNeg Mist.kit q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 27 4)))) q22
                                                                       have q24 := Tropic.spot_intro Mist.kit q16 7 (Tropic.Op.sub Mist.kit q12 (Real.log q9)) 27 rfl rfl
                                                                       have q25 := Tropic.Lin.radd _ _ _ _ q24 _ _ q21 _ _ (Tropic.spot_intro Mist.kit q16 8 q12 27 rfl rfl) (Tropic.Op.subRow Mist.kit q12 (Real.log q9))
                                                                       have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q18 _ q20) _ (Tropic.Lin.rzPlus _ _ _ q23 _ q25)
                                                                       have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q16 _ (@Tropic.Lin.radd _ q16 q4 _ (Tropic.spot_intro Mist.kit q16 0 q4 27 rfl rfl) _ _
                                                                         (@Tropic.spot_intro _ q16 9 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ q16 10 _ 27 rfl rfl) rfl)) _ (@Tropic.Lin.radd _ q16 q15 _
                                                                         (@Tropic.spot_intro _ q16 11 q15 27 rfl rfl) _ _ (@Tropic.spot_intro _ q16 12 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ q16 10 _ 27 rfl rfl) (@Tropic.Op.subRow _ _ _))
                                                                       have q28 := @World.sup_smul w _ (@Finite.of_fintype X.ι X.fin) s (X.coord y)
                                                                       have q29 := Tropic.Lin.req _ _ _ _ (Tropic.spot_intro Mist.kit q16 8 q12 27 rfl rfl) _ _ (@Tropic.spot_intro _ q16 12 _ 27 rfl rfl) (Mist.Rule.eq_log _ _ q28)
                                                                       have q30 := Tropic.spot_intro Mist.kit q16 9 (Real.log q13) 27 rfl rfl
                                                                       have q31 := Tropic.Lin.req _ _ _ _ q30 _ _ q17 (Mist.Rule.eq_log _ _ (sup_coord X w y))
                                                                       have q32 := Tropic.Lin.rzPlus _ _ _ q27 _ (Tropic.Lin.rzPlus _ _ _ q29 _ q31)
                                                                       have q33 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q26 _ q32)
                                                                       have q38 := @World.sup_nonneg w _ (@Finite.of_fintype X.ι X.fin) (s • X.coord y)
                                                                       have q40 := fun (q37 : ¬Tropic.Good Mist.kit true false q9) => Mist.Rule.bridge_np q11 q9 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q11 q9) hs) q37 q38
                                                                       have q41 := @World.sup_nonneg w _ (@Finite.of_fintype X.ι X.fin) (X.coord y)
                                                                       have q42 := @Iff.mp (Tropic.Good Mist.kit true false q13) (Tropic.Good Mist.kit true false q3) (Mist.Rule.eq_sign _ _ false (sup_coord X w y)) q41
                                                                       have q56 := @Mist.Abs.basic ℂ Complex.instField (World.v w) s
                                                                       have q61 := @Iff.mp (Tropic.Good Mist.kit true false q11) (Tropic.Good Mist.kit true false q14) (Mist.Rule.eq_sign _ _ false q28) q38
                                                                       have q76 := fun (q1 : ¬q2 * q3 ≤ 1) => have q36 := (fun (q35 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q9)) => q1 (@Iff.mpr _ _
                                                                         (@Tropic.Op.leSub _ q6 q9) q35) :); have q45 := (fun (q34 : Tropic.Good Mist.kit false false q2) => have q43 := (Tropic.Step.prod_sign _ _ _ q6 (@Eq.refl ℝ q6) _ _
                                                                         (Tropic.Step.of_zero Mist.kit q2 true q34) q42 :); (Mist.Rule.bridge_pn q6 q9 false q36 (Classical.byContradiction q40) q43 :) :); have q49 := (fun
                                                                         (q46 : Tropic.Good Mist.kit false false q3) => have q47 := (Tropic.Step.prod_sign _ q2 _ q6 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ s))
                                                                         (Tropic.Step.of_zero Mist.kit q3 true q46) :); (Mist.Rule.bridge_pn q6 q9 false q36 (Classical.byContradiction q40) q47 :) :);
                                                                         have q50 := (Tropic.Step.prod_nz Mist.kit q2 q3 q6 rfl q45 q49 :); have q51 := (Tropic.Step.of_zero Mist.kit q8 false (Mist.Rule.log_mul _ _ _ rfl q50) :);
                                                                         have q52 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro Mist.kit q16 3 q8 27 rfl rfl) q51 :); have q53 := (Tropic.Lin.plus _ _ _ _ _ q33 (Tropic.Pack.spot
                                                                         (Nat.pow 27 3)) q52 :); have q60 := (fun (q55 : Tropic.Good Mist.kit false false q13) => have q57 := (@Iff.mp (Tropic.Good Mist.kit true true q13)
                                                                         (Tropic.Good Mist.kit true true q3) (Mist.Rule.eq_sign _ _ true (sup_coord X w y)) (Tropic.Step.of_zero Mist.kit q13 true q55) :);
                                                                         have q58 := (Tropic.Step.prod_sign Mist.kit q2 q3 q6 (@Eq.refl ℝ q6) false true (And.left q56) q57 :); (Mist.Rule.bridge_pn q6 q9 false q36
                                                                         (Classical.byContradiction q40) q58 :) :); have q64 := (fun (q54 : Tropic.Good Mist.kit true true q11) => have q62 := (@Iff.mp (Tropic.Good Mist.kit true true q11)
                                                                         (Tropic.Good Mist.kit true true q14) (Mist.Rule.eq_sign _ _ true q28) q54 :); (Tropic.Step.prod_nz Mist.kit q2 q13 q14 (@Eq.refl ℝ q14) q45 q60
                                                                         (Tropic.Step.sign_zero _ _ q61 q62) :) :); have q65 := (Mist.Rule.bridge_lr q11 q9 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q11 q9) hs) q64 :);
                                                                         have q66 := (Tropic.Step.prod_nz Mist.kit q2 q13 q14 rfl q45 q60 :); have q67 := (@Tropic.Step.of_zero.{0} Mist.kit q15 true (Mist.Rule.log_mul _ _ _
                                                                         (@Eq.refl ℝ q14) q66) :); have q68 := (Tropic.Lin.ofGood Mist.kit q16 true q10 true q15 (Tropic.Pack.spot (Nat.pow 27 11))
                                                                         (Tropic.spot_intro Mist.kit q16 11 q15 27 rfl rfl) q67 :); have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))
                                                                         (Tropic.Lin.ofGood _ _ true q10 true _ _ q24 q65) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) q68 :); have q74 := (fun
                                                                         (q70 : Tropic.Good Mist.kit true true q9) => have q71 := (Mist.Rule.bridge_nn q11 q9 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q11 q9) hs) q70 :); have q72 := (@Iff.mp
                                                                         (Tropic.Good Mist.kit true true q11) (Tropic.Good Mist.kit true true q14) (Mist.Rule.eq_sign _ _ true q28) q71 :); (Tropic.Step.prod_nz Mist.kit q2 q13 q14
                                                                         (@Eq.refl ℝ q14) q45 q60 (Tropic.Step.sign_zero _ _ q61 q72) :) :);
                                                                         (Tropic.Lin.finish Mist.kit q16 true q10 true (Tropic.Pack.spot (Nat.pow 27 5)) (@Tropic.spot_intro _ _ 5 _ 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1)))
                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot
                                                                            (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                            (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                            (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10)))))
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10)))))
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                            (Nat.pow 27 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))))))) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))))) (Tropic.Lin.plus _ _ _ _ _ q53 _ q69) 0 (@Tropic.checked _ q16 _ 27 rfl rfl)
                                                                            (Mist.Rule.bridge_s q6 q9 false q36 q74) :)
                                                                       exact Classical.byContradiction q76))
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := DFunLike.coe (World.v w) s ^ d
     let q3 := DFunLike.coe (World.v w) (a y)
     let q4 := World.sup w (Y.coord (f y))
     let q5 := size Y w (f y)
     let q6 := size X w y ^ d
     let q7 := Real.log q3
     let q8 : ℝ := Tropic.Op.add Mist.kit (Real.log q2) q7
     let q9 : ℝ := Tropic.Op.mul Mist.kit q2 q3
     let q10 := Real.log q9
     let q11 : ℝ := Tropic.Op.sub Mist.kit q8 q10
     let q12 : ℝ := Tropic.Op.add Mist.kit q10 (Real.log q4)
     let q13 : ℝ := Tropic.Op.mul Mist.kit q9 q4
     let q14 := Real.log q13
     let q15 : ℝ := Tropic.Op.sub Mist.kit q12 q14
     let q16 : ℝ := Tropic.Op.add Mist.kit q7 (Real.log q5)
     let q17 : ℝ := Tropic.Op.mul Mist.kit q3 q5
     let q18 := Real.log q17
     let q19 : ℝ := Tropic.Op.sub Mist.kit q16 q18
     let q20 : ℝ := Tropic.Op.inv Mist.kit q6
     let q21 : ℝ := Tropic.Op.add Mist.kit q18 (Real.log q20)
     let q22 : ℝ := Tropic.Op.div Mist.kit q17 q6
     let q23 := Real.log q22
     let q24 : ℝ := Tropic.Op.sub Mist.kit q21 q23
     let q25 : ℝ := Tropic.Op.sub Mist.kit q14 q23
     let q26 : ℝ := Tropic.Op.mul Mist.kit q2 q6
     let q27 := Real.log q26
     let q28 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q27
     let q29 : ℝ := Tropic.Step.one Mist.kit
     let q30 : (Tropic.Basis Mist.kit) := { base := 51, env := Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) (Tropic.fork Mist.kit 1 (fun h => q7) fun h => q8))
                                              (Tropic.fork Mist.kit 3 (fun h => q11) (Tropic.fork Mist.kit 4 (fun h => q10) fun h => Real.log q4))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => q12) (Tropic.fork Mist.kit 7
                                              (fun h => q15) fun h => q14)) (Tropic.fork Mist.kit 9 (fun h => Real.log q5) (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q19)))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 14
       (Tropic.fork Mist.kit 12 (fun h => q18) (Tropic.fork Mist.kit 13 (fun h => Real.log q20) fun h => Real.log q6)) (Tropic.fork Mist.kit 15 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 16 (fun h => q21) fun h => q24)))
       (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 18 (fun h => q23) (Tropic.fork Mist.kit 19 (fun h => q25) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6))) (Tropic.fork Mist.kit 22 (Tropic.fork Mist.kit 21 (fun h => q28)
       fun h => q27) (Tropic.fork Mist.kit 23 (fun h => Tropic.Op.sub Mist.kit q27 (Real.log q29)) fun h => Real.log q29)))) }
     have q31 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q30 3 q11 51 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q30 4 q10 51 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q30 2 q8 51 rfl rfl) (Tropic.Op.subRow Mist.kit q8 q10)
     have q32 := Tropic.spot_intro Mist.kit q30 5 (Real.log q4) 51 rfl rfl
     have q33 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q30 4 q10 51 rfl rfl) _ _ q32 _ _ (Tropic.spot_intro Mist.kit q30 6 q12 51 rfl rfl) rfl
     have q34 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q31) _ q33
     have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 51 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 51 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 51 rfl rfl) rfl) _ q34
     have q36 := Tropic.Lin.radd Mist.kit q30 q15 (Tropic.Pack.spot (Nat.pow 51 7)) (Tropic.spot_intro Mist.kit q30 7 q15 51 rfl rfl) q14 (Tropic.Pack.spot (Nat.pow 51 8)) (Tropic.spot_intro Mist.kit q30 8 q14 51 rfl rfl) q12
       (Tropic.Pack.spot (Nat.pow 51 6)) (Tropic.spot_intro Mist.kit q30 6 q12 51 rfl rfl) (Tropic.Op.subRow Mist.kit q12 q14)
     have q37 := Tropic.Lin.rzNeg Mist.kit q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 7)) (Tropic.Pack.spot (Nat.pow 51 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 6)))) q36
     have q38 := Tropic.spot_intro Mist.kit q30 9 (Real.log q5) 51 rfl rfl
     have q39 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q30 1 q7 51 rfl rfl) _ _ q38 _ _ (Tropic.spot_intro Mist.kit q30 10 q16 51 rfl rfl) (@Eq.refl ℝ q16)
     have q40 := Tropic.Lin.rzNeg Mist.kit q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 1)) (Tropic.Pack.spot (Nat.pow 51 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 10)))) q39
     have q41 := Tropic.Lin.radd Mist.kit q30 q19 (Tropic.Pack.spot (Nat.pow 51 11)) (Tropic.spot_intro Mist.kit q30 11 q19 51 rfl rfl) q18 (Tropic.Pack.spot (Nat.pow 51 12)) (Tropic.spot_intro Mist.kit q30 12 q18 51 rfl rfl) q16
       (Tropic.Pack.spot (Nat.pow 51 10)) (Tropic.spot_intro Mist.kit q30 10 q16 51 rfl rfl) (Tropic.Op.subRow Mist.kit q16 q18)
     have q42 := Tropic.spot_intro Mist.kit q30 13 (Real.log q20) 51 rfl rfl
     have q43 := Tropic.spot_intro Mist.kit q30 14 (Real.log q6) 51 rfl rfl
     have q44 := Tropic.spot_intro Mist.kit q30 15 (Tropic.Step.zero Mist.kit) 51 rfl rfl
     have q45 := Tropic.Lin.radd Mist.kit q30 (Real.log q20) (Tropic.Pack.spot (Nat.pow 51 13)) q42 (Real.log q6) (Tropic.Pack.spot (Nat.pow 51 14)) q43 (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 51 15)) q44
       (Mist.Rule.log_inv q6)
     have q46 := Tropic.Lin.rzPlus Mist.kit q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 11)) (Tropic.Pack.spot (Nat.pow 51 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 10)))) q41 (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 13)) (Tropic.Pack.spot (Nat.pow 51 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 15)))) q45
     have q47 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q37 _ q40) _ q46
     have q48 := Tropic.Lin.radd Mist.kit q30 q24 (Tropic.Pack.spot (Nat.pow 51 17)) (Tropic.spot_intro Mist.kit q30 17 q24 51 rfl rfl) q23 (Tropic.Pack.spot (Nat.pow 51 18)) (Tropic.spot_intro Mist.kit q30 18 q23 51 rfl rfl) q21
       (Tropic.Pack.spot (Nat.pow 51 16)) (Tropic.spot_intro Mist.kit q30 16 q21 51 rfl rfl) (Tropic.Op.subRow Mist.kit q21 q23)
     have q49 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q30 19 q25 51 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q30 18 q23 51 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q30 8 q14 51 rfl rfl) (Tropic.Op.subRow Mist.kit q14 q23)
     have q50 := Tropic.Lin.rzNeg Mist.kit q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 19)) (Tropic.Pack.spot (Nat.pow 51 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 8)))) q49
     have q51 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q30 _ (@Tropic.Lin.radd _ q30 q18 _ (Tropic.spot_intro Mist.kit q30 12 q18 51 rfl rfl) _ _ q42 q21 _ (@Tropic.spot_intro _ q30 16 q21 51 rfl rfl) rfl)) _
       (Tropic.Lin.rzPlus _ _ _ q48 _ q50)
     have q52 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q30 _ _ (@Tropic.spot_intro _ q30 0 _ 51 rfl rfl) _ _ q43 _ _ (@Tropic.spot_intro _ q30 20 _ 51 rfl rfl) rfl)
     have q53 := Tropic.spot_intro Mist.kit q30 20 (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) 51 rfl rfl
     have q54 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q27
     have q55 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q30 21 q28 51 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q30 22 q27 51 rfl rfl) _ _ q53 q54
     have q56 := Tropic.Lin.req _ _ _ _ q32 _ _ q38 (Mist.Rule.eq_log _ _ (sup_coord Y w (f y)))
     have q57 := Tropic.spot_intro Mist.kit q30 24 (Real.log q29) 51 rfl rfl
     have q58 := Tropic.spot_intro Mist.kit q30 23 (Tropic.Op.sub Mist.kit q27 (Real.log q29)) 51 rfl rfl
     have q59 := Tropic.Lin.radd _ _ _ _ q58 _ _ q57 _ _ (Tropic.spot_intro Mist.kit q30 22 q27 51 rfl rfl) (Tropic.Op.subRow Mist.kit q27 (Real.log q29))
     have q60 := Tropic.Lin.rzPlus _ _ _ q59 _ (Tropic.Lin.rzNeg _ _ _ q56)
     have q61 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q52 _ q55) _ q60
     have q62 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q35 _ q47) _ (Tropic.Lin.rzPlus _ _ _ q51 _ q61)
     have q63 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
     have q64 := Tropic.Lin.plus Mist.kit q30 true q25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 0)) (Tropic.Pack.spot (Nat.pow 51 1))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 51 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 3)) (Tropic.Pack.spot (Nat.pow 51 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2)))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 4)) (Tropic.Pack.spot (Nat.pow 51 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 7)) (Tropic.Pack.spot (Nat.pow 51 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 1))
       (Tropic.Pack.spot (Nat.pow 51 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 11)) (Tropic.Pack.spot (Nat.pow 51 12)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 13)) (Tropic.Pack.spot (Nat.pow 51 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 15)))))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 12)) (Tropic.Pack.spot (Nat.pow 51 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 16)))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 17)) (Tropic.Pack.spot (Nat.pow 51 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 16)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 51 19)) (Tropic.Pack.spot (Nat.pow 51 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 51 0)) (Tropic.Pack.spot (Nat.pow 51 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 21)) (Tropic.Pack.spot (Nat.pow 51 22)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 23)) (Tropic.Pack.spot (Nat.pow 51 24))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 51 22)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 9))))))))) (Tropic.Lin.ofZero _ _ true q25 _ q62) (Tropic.Pack.spot (Nat.pow 51 15))
       (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q44 q63)
     let q67 : ℝ := Tropic.Op.sub Mist.kit q13 q22
     have q70 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (a y)
     have q71 := Mist.Rule.eq_sign _ _ false (sup_coord Y w (f y))
     have q72 := @World.sup_nonneg w _ (@Finite.of_fintype Y.ι Y.fin) (Y.coord (f y))
     have q73 := @Iff.mp (Tropic.Good Mist.kit true false q4) (Tropic.Good Mist.kit true false q5) q71 q72
     have q74 := Tropic.Step.prod_sign Mist.kit q3 q5 q17 (@Eq.refl ℝ q17) false false (And.left q70) q73
     have q76 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q6
     have q77 := @IsStrictOrderedRing.toPosMulStrictMono _ _ _ Real.instIsStrictOrderedRing
     have q78 := @pow_pos _ _ _ _ q77 Real.instZeroLEOneClass (size_pos X w y) d
     have q79 := Tropic.Step.inv_good Mist.kit q6 q20 rfl true true
     have q81 := fun (q75 : ¬Tropic.Good Mist.kit true false q20) => @Iff.mp (0 < size X w y ^ d :) (¬Tropic.Good Mist.kit true true q6) q76 q78 (Iff.mp q79 (Tropic.Step.sign_cover _ _ q75))
     have q82 := Tropic.Step.prod_sign _ _ _ q22 (Tropic.Op.divRow Mist.kit q17 q6) false _ q74 (Classical.byContradiction q81)
     have q87 := And.right (Mist.powFacts (DFunLike.coe (World.v w) s) d)
     have q88 := @Mist.Abs.basic ℂ Complex.instField (World.v w) s
     have q89 := Tropic.Op.impApp _ _ (And.left q87) (And.left q88)
     have q97 := Tropic.Step.prod_sign Mist.kit q2 q3 q9 rfl false false q89 (And.left q70)
     have q114 := fun (q111 : Tropic.Good Mist.kit false false q20) => have q112 := (Iff.mp q79 (Tropic.Step.of_zero Mist.kit q20 true q111) :); (@Iff.mp (0 < size X w y ^ d :) (¬Tropic.Good Mist.kit true true q6) q76 q78 q112 :)
     have q120 := Tropic.Step.inv_good Mist.kit q6 q20 rfl false false
     have q123 := fun (q119 : Tropic.Good Mist.kit false false q6) => have q121 := (Tropic.Step.of_zero Mist.kit q20 true (Iff.mpr q120 q119) :);
       (@Iff.mp (0 < size X w y ^ d :) (¬Tropic.Good Mist.kit true true q6) q76 q78 (Iff.mp q79 q121) :)
     have q127 := Tropic.Step.of_zero Mist.kit (Real.log q29) true Real.log_one
     have q129 := Tropic.Step.inv_good Mist.kit q6 q20 rfl true false
     have q130 := Tropic.Step.prod_sign Mist.kit q2 q6 q26 (@Eq.refl ℝ q26) false false q89 (Iff.mp q129 (Classical.byContradiction q81))
     have q133 := @Iff.mp (q2 * q6 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q26 q29)) (Tropic.Op.leSub Mist.kit q26 q29) hs'
     have q142 := fun (q1 : ¬q2 * q3 * q4 ≤ q3 * q5 / q6) => have q69 := (fun (q66 : Tropic.Good Mist.kit true true q67) => have q68 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q67) (Tropic.Op.leSub Mist.kit q13 q22) q66 :);
       (q1 q68 :) :); have q85 := (fun (q65 : Tropic.Good Mist.kit false false q2) => have q83 := (Tropic.Step.prod_sign Mist.kit q2 q3 q9 (@Eq.refl ℝ q9) true false (Tropic.Step.of_zero Mist.kit q2 true q65) (And.left q70) :);
       have q84 := (Tropic.Step.prod_sign _ _ _ _ rfl true false q83 q72 :); (Mist.Rule.bridge_pn q13 q22 false q69 q82 q84 :) :); have q92 := (fun (q86 : Tropic.Good Mist.kit false false q3) =>
       have q90 := (Tropic.Step.prod_sign Mist.kit q2 q3 q9 (@Eq.refl ℝ q9) false true q89 (Tropic.Step.of_zero Mist.kit q3 true q86) :); have q91 := (Tropic.Step.prod_sign _ _ _ _ rfl true false q90 q72 :);
       (Mist.Rule.bridge_pn q13 q22 false q69 q82 q91 :) :); have q93 := (Tropic.Step.prod_nz Mist.kit q2 q3 q9 rfl q85 q92 :); have q94 := (Tropic.Step.of_zero Mist.kit q11 false (Mist.Rule.log_mul _ _ _ rfl q93) :);
       have q95 := (Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro Mist.kit q30 3 q11 51 rfl rfl) q94 :); have q99 := (fun (q96 : Tropic.Good Mist.kit false false q4) => have q98 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q97
       (Tropic.Step.of_zero Mist.kit q4 true q96) :); (Mist.Rule.bridge_pn q13 q22 false q69 q82 q98 :) :); have q100 := (Tropic.Step.prod_nz Mist.kit q9 q4 q13 (@Eq.refl ℝ q13) q93 q99 :);
       have q101 := (Tropic.Step.of_zero Mist.kit q15 false (Mist.Rule.log_mul _ _ _ rfl q100) :); have q102 := (Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro Mist.kit q30 7 q15 51 rfl rfl) q101 :);
       have q103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 51 3)) q95 (Tropic.Pack.spot (Nat.pow 51 7)) q102 :); have q107 := (fun (q104 : Tropic.Good Mist.kit false false q5) => have q105 := (@Iff.mpr
       (Tropic.Good Mist.kit true true q4) (Tropic.Good Mist.kit true true q5) (Mist.Rule.eq_sign _ _ true (sup_coord Y w (f y))) (Tropic.Step.of_zero Mist.kit q5 true q104) :); have q106 := (Tropic.Step.prod_sign _ _ _ _
       (@Eq.refl ℝ q13) false _ q97 q105 :); (Mist.Rule.bridge_pn q13 q22 false q69 q82 q106 :) :); have q108 := (Tropic.Step.prod_nz Mist.kit q3 q5 q17 rfl q92 q107 :); have q109 := (Tropic.Step.of_zero Mist.kit q19 true
       (Mist.Rule.log_mul _ _ _ rfl q108) :); have q110 := (Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro Mist.kit q30 11 q19 51 rfl rfl) q109 :); have q115 := (Tropic.Step.prod_nz Mist.kit q17 q20 q22
       (Tropic.Op.divRow Mist.kit q17 q6) q108 q114 :); have q116 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q17 q6) q115 :); have q117 := (Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro Mist.kit q30 17 q24 51 rfl rfl)
       (Tropic.Step.of_zero Mist.kit q24 true q116) :); have q118 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 11))) q110 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 17))) q117 :);
       have q124 := (Tropic.Step.prod_nz Mist.kit q2 q6 q26 rfl q85 q123 :); have q125 := (Tropic.Step.of_zero Mist.kit q28 true (Mist.Rule.log_mul _ _ _ rfl q124) :); have q126 := (Tropic.Lin.ofGood Mist.kit q30 true q25 true q28
       (Tropic.Pack.spot (Nat.pow 51 21)) (Tropic.spot_intro Mist.kit q30 21 q28 51 rfl rfl) q125 :); have q132 := (fun (q128 : Tropic.Good Mist.kit true true q26) => Tropic.Step.prod_nz Mist.kit q2 q6 q26 rfl q85 q123
       (Tropic.Step.sign_zero _ _ q130 q128) :); have q134 := (Tropic.Lin.ofGood _ _ true q25 true _ _ q58 (Mist.Rule.bridge_lr q26 q29 false q133 q132) :); have q135 := (Tropic.Lin.plus Mist.kit q30 true q25 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 51 24))) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q57 q127) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 23))) q134 :); have q136 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 51 21))) q126 _ q135 :); have q137 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q64 _ q103) _ (Tropic.Lin.plus _ _ _ _ _ q118 _ q136) :); have q140 := (fun (q138 : Tropic.Good Mist.kit true true q22) =>
       Tropic.Step.prod_nz Mist.kit q17 q20 q22 (Tropic.Op.divRow Mist.kit q17 q6) q108 q114 (Tropic.Step.sign_zero _ _ q82 q138) :);
       (Tropic.Lin.finish Mist.kit q30 true q25 true (Tropic.Pack.spot (Nat.pow 51 19)) (@Tropic.spot_intro _ _ 19 _ 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 0)) (Tropic.Pack.spot (Nat.pow 51 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 51 3)) (Tropic.Pack.spot (Nat.pow 51 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 4)) (Tropic.Pack.spot (Nat.pow 51 5)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 7)) (Tropic.Pack.spot (Nat.pow 51 8)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 1)) (Tropic.Pack.spot (Nat.pow 51 9))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 51 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 11)) (Tropic.Pack.spot (Nat.pow 51 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 10)))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 13)) (Tropic.Pack.spot (Nat.pow 51 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 15))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 12)) (Tropic.Pack.spot (Nat.pow 51 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 51 17)) (Tropic.Pack.spot (Nat.pow 51 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 16)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 19)) (Tropic.Pack.spot
          (Nat.pow 51 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 0)) (Tropic.Pack.spot
          (Nat.pow 51 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 21)) (Tropic.Pack.spot (Nat.pow 51 22))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 51 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 23)) (Tropic.Pack.spot (Nat.pow 51 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 22)))) (Tropic.Pack.swap
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 9))))))))) (Tropic.Pack.spot (Nat.pow 51 15))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 3)) (Tropic.Pack.spot
          (Nat.pow 51 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 17)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 51 21))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 23))))))) q137 0 (@Tropic.checked _ q30 _ 51 rfl rfl)
          (Mist.Rule.bridge_s q13 q22 false q69 q140) :)
     exact Classical.byContradiction q142)
  · refine w.sup_le (by (set_option backward.isDefEq.respectTransparency false in
                         have q3 := @Eq.refl ℝ (Tropic.Op.mul Mist.kit (c'.toFun w) (chord X w x y))
                         have q8 := fun (q1 : ¬0 ≤ c'.toFun w * chord X w x y) => have q5 := (fun (q2 : Tropic.Good Mist.kit true false (c'.toFun w)) => have q4 := (Tropic.Step.prod_sign Mist.kit (c'.toFun w) (chord X w x y)
                           (Tropic.Op.mul Mist.kit (c'.toFun w) (chord X w x y)) q3 false false q2 (chord_nonneg X w x y) :); (q1 q4 :) :); have q6 := (Mist.Rule.bridge_np (Tropic.Step.one Mist.kit) (c'.toFun w) true (@Iff.mp _ _
                           (@Tropic.Op.leSub _ _ _) (@Slack.one_le c' w)) q5 :); have q7 := (Tropic.Step.sign_cover Mist.kit (Tropic.Step.one Mist.kit) q6 :); (Tropic.Step.pos_one _ q7 :)
                         exact Classical.byContradiction q8)) fun i => ?_
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [← ev, ← ev, ← (hom i).eval_smul, ← (hom i).eval_smul]
    exact (hc i w _ _ hr.le hs).trans
      (mul_le_mul (hc' i w) he (w.sup_nonneg _) (c'.nonneg _))

include hX ha

set_option maxHeartbeats 4000000 in
lemma exists_distortion :
    ∃ c : Slack, ∀ w,
      X.Distortion Y d f a w (c w) ∧ ∀ i m, w.v ((P i).coeff m) ≤ c w := by
  obtain ⟨c, hc⟩ := X.ratio_bounds Y d f a P hX ha hom ev halg
  obtain ⟨b, hb⟩ := X.after_align Y d f a P hom ev halg
  choose e he using fun i => exists_coeff_slack (P i) (halg i)
  obtain ⟨k, hk⟩ := Slack.uniform e
  refine ⟨Slack.arch 2 * c * b * k, fun w => ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩⟩
  · intro x
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := size Y w (f x)
     let q3 := size X w x ^ d
     have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q5 := Slack.arch 2 * c
     let q6 := q5 * b
     let q7 := (q6 * k).toFun w
     let q8 : ℝ := Tropic.Op.mul Mist.kit (DFunLike.coe (World.v w) (a x)) q2
     let q9 : ℝ := Tropic.Op.div Mist.kit q8 q3
     let q10 := Real.log q9
     let q11 := Real.log q7
     let q12 : ℝ := Tropic.Op.sub Mist.kit q10 q11
     let q13 := c.toFun w
     let q14 := Real.log q13
     let q15 := q6.toFun w
     let q16 := Real.log q15
     let q17 := k.toFun w
     let q18 := Real.log q17
     let q19 : ℝ := Tropic.Op.add Mist.kit q16 q18
     let q20 : ℝ := Tropic.Op.mul Mist.kit q15 q17
     let q21 : ℝ := Tropic.Op.sub Mist.kit q19 (Real.log q20)
     let q22 := q5.toFun w
     let q23 := b.toFun w
     let q24 := Real.log q23
     let q25 : ℝ := Tropic.Op.add Mist.kit (Real.log q22) q24
     let q26 : ℝ := Tropic.Op.mul Mist.kit q22 q23
     let q27 : ℝ := Tropic.Op.sub Mist.kit q25 (Real.log q26)
     let q28 : ℝ := Tropic.Step.one Mist.kit
     let q29 := (Slack.arch 2).toFun w
     let q30 := Real.log q29
     let q31 : ℝ := Tropic.Op.mul Mist.kit q29 q13
     let q32 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q30 q14) (Real.log q31)
     let q33 : (Tropic.Basis Mist.kit) := { base := 51, env := Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q12) fun h => q11) (Tropic.fork Mist.kit 2 (fun h => q10)
                                              (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit q10 q14) fun h => q14))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => q16) (Tropic.fork Mist.kit 6 (fun h => q18) fun h =>
                                              q19)) (Tropic.fork Mist.kit 8 (fun h => q21) (Tropic.fork Mist.kit 9 (fun h => Real.log q20) fun h => Real.log q22)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 11
       (fun h => q24) (Tropic.fork Mist.kit 12 (fun h => q25) fun h => q27)) (Tropic.fork Mist.kit 14 (fun h => Real.log q26) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Real.log q28) q18) fun h => Real.log q28)))
       (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (fun h => q30) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.add Mist.kit q30 q14) fun h => q32)) (Tropic.fork Mist.kit 20 (fun h => Real.log q31) (Tropic.fork Mist.kit 21 (fun h =>
       Tropic.Op.sub Mist.kit (Real.log q28) q24) fun h => Tropic.Op.sub Mist.kit (Real.log q28) q30)))) }
     have q34 := Tropic.spot_intro Mist.kit q33 3 (Tropic.Op.sub Mist.kit q10 q14) 51 rfl rfl
     have q35 := Tropic.Lin.radd _ _ _ _ q34 _ _ (Tropic.spot_intro Mist.kit q33 4 q14 51 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q33 2 q10 51 rfl rfl) (Tropic.Op.subRow Mist.kit q10 q14)
     have q36 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q33 5 q16 51 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q33 6 q18 51 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q33 7 q19 51 rfl rfl) (@Eq.refl ℝ q19)
     have q37 := Tropic.Lin.rzNeg Mist.kit q33 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 5)) (Tropic.Pack.spot (Nat.pow 51 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 7)))) q36
     have q38 := Tropic.Lin.radd Mist.kit q33 q12 (Tropic.Pack.spot (Nat.pow 51 0)) (Tropic.spot_intro Mist.kit q33 0 q12 51 rfl rfl) q11 (Tropic.Pack.spot (Nat.pow 51 1)) (Tropic.spot_intro Mist.kit q33 1 q11 51 rfl rfl) q10
       (Tropic.Pack.spot (Nat.pow 51 2)) (Tropic.spot_intro Mist.kit q33 2 q10 51 rfl rfl) (Tropic.Op.subRow Mist.kit q10 q11)
     have q39 := Tropic.Lin.rzNeg Mist.kit q33 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 0)) (Tropic.Pack.spot (Nat.pow 51 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2)))) q38
     have q40 := Tropic.Lin.rzPlus _ _ _ q39 _ (Tropic.Lin.rzPlus _ _ _ q35 _ q37)
     have q41 := Tropic.spot_intro Mist.kit q33 9 (Real.log q20) 51 rfl rfl
     have q42 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q33 8 q21 51 rfl rfl) _ _ q41 _ _ (Tropic.spot_intro Mist.kit q33 7 q19 51 rfl rfl) (Tropic.Op.subRow Mist.kit q19 (Real.log q20))
     have q43 := Tropic.Lin.req _ _ _ _ (Tropic.spot_intro Mist.kit q33 1 q11 51 rfl rfl) _ _ q41 (Mist.Rule.eq_log _ _ (Slack.mul_apply q6 k w))
     have q44 := Tropic.spot_intro Mist.kit q33 10 (Real.log q22) 51 rfl rfl
     have q45 := Tropic.Lin.radd _ _ _ _ q44 _ _ (Tropic.spot_intro Mist.kit q33 11 q24 51 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q33 12 q25 51 rfl rfl) (@Eq.refl ℝ q25)
     have q46 := Tropic.spot_intro Mist.kit q33 14 (Real.log q26) 51 rfl rfl
     have q47 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q33 13 q27 51 rfl rfl) _ _ q46 _ _ (Tropic.spot_intro Mist.kit q33 12 q25 51 rfl rfl) (Tropic.Op.subRow Mist.kit q25 (Real.log q26))
     have q48 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q45) _ q47
     have q49 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q42 _ q43) _ q48
     have q50 := Tropic.spot_intro Mist.kit q33 16 (Real.log q28) 51 rfl rfl
     have q51 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q33 15 _ 51 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q33 6 q18 51 rfl rfl) _ _ q50 (Tropic.Op.subRow Mist.kit (Real.log q28) q18)
     have q52 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q33 q30 _ (@Tropic.spot_intro _ q33 17 q30 51 rfl rfl) q14 _ (Tropic.spot_intro Mist.kit q33 4 q14 51 rfl rfl) _ _ (@Tropic.spot_intro _ q33 18 _ 51 rfl rfl) rfl)
     have q53 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req _ q33 q16 _ (Tropic.spot_intro Mist.kit q33 5 q16 51 rfl rfl) _ _ q46 (@Mist.Rule.eq_log q15 q26 (@Slack.mul_apply q5 b w))) _ (Tropic.Lin.rzPlus _ _ _ q51 _ q52)
     have q54 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q33 q32 _ (@Tropic.spot_intro _ q33 19 q32 51 rfl rfl) _ _ (@Tropic.spot_intro _ q33 20 _ 51 rfl rfl) _ _ (@Tropic.spot_intro _ q33 18 _ 51 rfl rfl) (@Tropic.Op.subRow _ _ _)) _
       (@Tropic.Lin.req _ q33 _ _ q44 _ _ (@Tropic.spot_intro _ q33 20 _ 51 rfl rfl) (@Mist.Rule.eq_log q22 q31 (@Slack.mul_apply _ c w)))
     have q55 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q33 21 _ 51 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q33 11 q24 51 rfl rfl) _ _ q50 (Tropic.Op.subRow Mist.kit (Real.log q28) q24)
     have q56 := Tropic.spot_intro Mist.kit q33 22 (Tropic.Op.sub Mist.kit (Real.log q28) q30) 51 rfl rfl
     have q57 := Tropic.Lin.radd _ _ _ _ q56 _ _ (Tropic.spot_intro Mist.kit q33 17 q30 51 rfl rfl) _ _ q50 (Tropic.Op.subRow Mist.kit (Real.log q28) q30)
     have q58 := Tropic.Lin.rzPlus _ _ _ q54 _ (Tropic.Lin.rzPlus _ _ _ q55 _ q57)
     have q59 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q40 _ q49) _ (Tropic.Lin.rzPlus _ _ _ q53 _ q58)
     have q60 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q9 q13)) (Tropic.Op.leSub Mist.kit q9 q13) (And.right (hc w x))
     let q62 : ℝ := Tropic.Op.sub Mist.kit q9 q7
     have q66 := @Iff.mp (1 ≤ q7) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q28 q7)) (Tropic.Op.leSub Mist.kit q28 q7) (@Slack.one_le _ w)
     have q68 := fun (q65 : Tropic.Good Mist.kit true true q7) => Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q28 q7 true q66 q65)
     have q72 := Tropic.Step.of_zero Mist.kit (Real.log q28) false Real.log_one
     have q73 := Tropic.Lin.times Mist.kit q33 true q12 (Tropic.Pack.spot (Nat.pow 51 16)) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q50 q72) 3
     have q75 := Mist.Rule.eq_sign _ _ true (Slack.mul_apply q6 k w)
     have q78 := fun (q74 : Tropic.Good Mist.kit false false q20) => have q76 := (@Iff.mpr (Tropic.Good Mist.kit true true q7) (Tropic.Good Mist.kit true true q20) q75 (Tropic.Step.of_zero Mist.kit q20 true q74) :);
       (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q28 q7 true q66 q76) :)
     have q79 := Tropic.Step.of_zero Mist.kit q21 true (Mist.Rule.log_mul _ _ _ rfl q78)
     have q80 := Tropic.Lin.ofGood Mist.kit q33 true q12 true q21 (Tropic.Pack.spot (Nat.pow 51 8)) (Tropic.spot_intro Mist.kit q33 8 q21 51 rfl rfl) q79
     have q81 := Tropic.Lin.plus Mist.kit q33 true q12 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 16)) 3) q73 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 8))) q80
     have q83 := @Iff.mp (1 ≤ q15) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q28 q15)) (Tropic.Op.leSub Mist.kit q28 q15) (Slack.one_le q6 w)
     have q84 := Mist.Rule.eq_sign _ _ true (Slack.mul_apply q5 b w)
     have q87 := fun (q82 : Tropic.Good Mist.kit false false q26) => have q85 := (@Iff.mpr (Tropic.Good Mist.kit true true q15) (Tropic.Good Mist.kit true true q26) q84 (Tropic.Step.of_zero Mist.kit q26 true q82) :);
       (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q28 q15 true q83 q85) :)
     have q88 := Tropic.Step.of_zero Mist.kit q27 true (Mist.Rule.log_mul _ _ _ rfl q87)
     have q89 := Tropic.Lin.ofGood Mist.kit q33 true q12 true q27 (Tropic.Pack.spot (Nat.pow 51 13)) (Tropic.spot_intro Mist.kit q33 13 q27 51 rfl rfl) q88
     have q90 := @Iff.mp (1 ≤ q17) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q28 q17)) (Tropic.Op.leSub Mist.kit q28 q17) (Slack.one_le k w)
     have q91 := Mist.Rule.bridge_lr q28 q17 false q90 (Tropic.Step.pos_one Mist.kit)
     have q92 := Tropic.spot_intro Mist.kit q33 15 (Tropic.Op.sub Mist.kit (Real.log q28) q18) 51 rfl rfl
     have q93 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 13))) q89 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 15))) (Tropic.Lin.ofGood _ _ true q12 true _ _ q92 q91)
     have q95 := Mist.Rule.eq_sign _ _ true (Slack.mul_apply (Slack.arch 2) c w)
     have q98 := @Iff.mp (1 ≤ q2) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q28 q2)) (Tropic.Op.leSub Mist.kit q28 q2) (one_le_size Y w (f x))
     have q100 := fun (q97 : ¬Tropic.Good Mist.kit true false q2) => have q99 := (Mist.Rule.bridge_nn q28 q2 true q98 (Tropic.Step.sign_cover _ _ q97) :); (Tropic.Step.pos_one _ q99 :)
     have q101 := Tropic.Step.prod_sign _ (DFunLike.coe (World.v w) (a x)) _ q8 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Classical.byContradiction q100)
     have q102 := Tropic.Step.inv_good Mist.kit q3 (Tropic.Op.inv Mist.kit q3) rfl true false
     have q104 := Tropic.Step.inv_good Mist.kit q3 (Tropic.Op.inv Mist.kit q3) rfl true true
     have q112 := @Iff.mp (1 ≤ q22) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q28 q22)) (Tropic.Op.leSub Mist.kit q28 q22) (Slack.one_le q5 w)
     have q122 := @Iff.mp (1 ≤ q23) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q28 q23)) (Tropic.Op.leSub Mist.kit q28 q23) (Slack.one_le b w)
     have q123 := Mist.Rule.bridge_lr q28 q23 false q122 (Tropic.Step.pos_one Mist.kit)
     have q124 := Tropic.spot_intro Mist.kit q33 21 (Tropic.Op.sub Mist.kit (Real.log q28) q24) 51 rfl rfl
     have q125 := Tropic.Lin.ofGood _ _ true q12 true _ _ q124 q123
     have q126 := @Iff.mp (1 ≤ q29) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q28 q29)) (Tropic.Op.leSub Mist.kit q28 q29) (Slack.one_le (Slack.arch 2) w)
     have q127 := Mist.Rule.bridge_lr q28 q29 false q126 (Tropic.Step.pos_one Mist.kit)
     have q128 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 21))) q125 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 22))) (Tropic.Lin.ofGood _ _ true q12 true _ _ q56 q127)
     have q135 := fun (q1 : ¬DFunLike.coe (World.v w) (a x) * q2 / q3 ≤ q7) => have q64 := (fun (q61 : ¬Tropic.Good Mist.kit true false q62) => have q63 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q62) (Tropic.Op.leSub Mist.kit q9 q7)
       (Tropic.Step.sign_cover _ _ q61) :); (q1 q63 :) :); have q69 := (Mist.Rule.bridge_np q9 q7 false (Classical.byContradiction q64) q68 :); have q70 := (Tropic.Lin.ofGood _ _ true q12 true _ _ q34
       (Mist.Rule.bridge_lr q9 q13 false q60 q69) :); have q71 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q59) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 3))) q70 :); have q107 := (fun
       (q103 : ¬Tropic.Good Mist.kit true false q3) => have q105 := (Tropic.Step.prod_sign _ _ _ q9 (Tropic.Op.divRow Mist.kit q8 q3) false _ q101 (Iff.mpr q104 (Tropic.Step.sign_cover _ _ q103)) :); (Mist.Rule.bridge_np q9 q7 false
       (Classical.byContradiction q64) q68 q105 :) :); have q108 := (Tropic.Step.prod_sign _ _ _ q9 (Tropic.Op.divRow Mist.kit q8 q3) false _ q101 (Iff.mpr q102 (Classical.byContradiction q107)) :); have q109 := (fun
       (q96 : ¬Tropic.Good Mist.kit true false q13) => Mist.Rule.bridge_np q9 q13 true q60 q96 q108 :); have q114 := (fun (q94 : Tropic.Good Mist.kit false false q29) => have q110 := (Tropic.Step.prod_sign _ _ _ q31 rfl _ _
       (Tropic.Step.of_zero Mist.kit q29 true q94) (Classical.byContradiction q109) :); have q111 := (@Iff.mpr (Tropic.Good Mist.kit true true q22) (Tropic.Good Mist.kit true true q31) q95 q110 :); (Tropic.Step.pos_one _
       (Mist.Rule.bridge_nn q28 q22 true q112 q111) :) :); have q118 := (fun (q115 : Tropic.Good Mist.kit false false q13) => have q116 := (Mist.Rule.bridge_nn q9 q13 true q60 (Tropic.Step.of_zero Mist.kit q13 true q115) :);
       (Mist.Rule.bridge_np q9 q7 false (Classical.byContradiction q64) q68 q116 :) :); have q119 := (Tropic.Step.prod_nz Mist.kit q29 q13 q31 rfl q114 q118 :); have q120 := (Tropic.Step.of_zero Mist.kit q32 true
       (Mist.Rule.log_mul _ _ _ rfl q119) :); have q121 := (Tropic.Lin.ofGood Mist.kit q33 true q12 true q32 (Tropic.Pack.spot (Nat.pow 51 19)) (Tropic.spot_intro Mist.kit q33 19 q32 51 rfl rfl) q120 :);
       have q129 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 19))) q121 _ q128 :); have q130 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q71 _ q81) _ (Tropic.Lin.plus _ _ _ _ _ q93 _ q129) :);
       have q133 := (fun (q131 : Tropic.Good Mist.kit true true q62) => q1 (@Iff.mpr _ _ (Tropic.Op.leSub Mist.kit q9 q7) q131) :);
       (Tropic.Lin.finish Mist.kit q33 true q12 true (Tropic.Pack.spot (Nat.pow 51 0)) (@Tropic.spot_intro _ _ 0 _ 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 0)) (Tropic.Pack.spot (Nat.pow 51 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 3)) (Tropic.Pack.spot (Nat.pow 51 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 5))
          (Tropic.Pack.spot (Nat.pow 51 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 7))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 8)) (Tropic.Pack.spot
          (Nat.pow 51 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 9))))) (Tropic.Pack.plus (Tropic.Pack.swap
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 10)) (Tropic.Pack.spot (Nat.pow 51 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 51 13)) (Tropic.Pack.spot (Nat.pow 51 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 12))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 5)) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 51 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 15)) (Tropic.Pack.spot (Nat.pow 51 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 16))))
          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 17)) (Tropic.Pack.spot (Nat.pow 51 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 18))))))) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 19)) (Tropic.Pack.spot (Nat.pow 51 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 18)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 10))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 21)) (Tropic.Pack.spot (Nat.pow 51 11))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 51 16)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 22)) (Tropic.Pack.spot (Nat.pow 51 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 16)))))))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 51 3)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 16)) 3) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 51 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 19))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 21)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 22))))))) q130 0 (@Tropic.checked _ q33 _ 51 rfl rfl) (Mist.Rule.bridge_s q9 q7 false q133 q68) :)
     exact Classical.byContradiction q135)
  · intro x
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 := Slack.arch 2 * c
     let q4 := q3 * b
     let q5 := (q4 * k).toFun w
     let q6 : ℝ := Tropic.Op.inv Mist.kit q5
     let q7 := Real.log q6
     let q8 : ℝ := Tropic.Op.div Mist.kit (Tropic.Op.mul Mist.kit (DFunLike.coe (World.v w) (a x)) (size Y w (f x))) (size X w x ^ d)
     let q9 := Real.log q8
     let q10 : ℝ := Tropic.Op.sub Mist.kit q7 q9
     let q11 := c.toFun w
     let q12 : ℝ := Tropic.Op.inv Mist.kit q11
     let q13 := Real.log q12
     let q14 := q4.toFun w
     let q15 := Real.log q14
     let q16 := k.toFun w
     let q17 := Real.log q16
     let q18 : ℝ := Tropic.Op.add Mist.kit q15 q17
     let q19 : ℝ := Tropic.Op.mul Mist.kit q14 q16
     let q20 : ℝ := Tropic.Op.sub Mist.kit q18 (Real.log q19)
     let q21 := q3.toFun w
     let q22 := b.toFun w
     let q23 := Real.log q22
     let q24 : ℝ := Tropic.Op.mul Mist.kit q21 q22
     let q25 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) q23) (Real.log q24)
     let q26 : ℝ := Tropic.Step.one Mist.kit
     let q27 := (Slack.arch 2).toFun w
     let q28 := Real.log q27
     let q29 : ℝ := Tropic.Op.add Mist.kit q28 (Real.log q11)
     let q30 : ℝ := Tropic.Op.mul Mist.kit q27 q11
     let q31 : ℝ := Tropic.Op.sub Mist.kit q29 (Real.log q30)
     let q32 : (Tropic.Basis Mist.kit) := { base := 57, env := Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q7) (Tropic.fork Mist.kit 1 (fun h => Real.log q5) fun h =>
                                              Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 3 (fun h => q10) (Tropic.fork Mist.kit 4 (fun h => q9) fun h => q13))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q11)
                                              (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit q13 q9) fun h => q15)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => q17) fun h => q18) (Tropic.fork Mist.kit 11 (fun h =>
                                              q20) fun h => Real.log q19)))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 13 (fun h => Real.log q21) (Tropic.fork Mist.kit 14 (fun h => q23) fun h =>
       Tropic.Op.add Mist.kit (Real.log q21) q23)) (Tropic.fork Mist.kit 16 (fun h => q25) (Tropic.fork Mist.kit 17 (fun h => Real.log q24) fun h => Tropic.Op.sub Mist.kit (Real.log q26) q17))) (Tropic.fork Mist.kit 21
       (Tropic.fork Mist.kit 19 (fun h => Real.log q26) (Tropic.fork Mist.kit 20 (fun h => q28) fun h => q29)) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22 (fun h => q31) fun h => Real.log q30) (Tropic.fork Mist.kit 24 (fun h =>
       Tropic.Op.sub Mist.kit (Real.log q26) q23) fun h => Tropic.Op.sub Mist.kit (Real.log q26) q28)))) }
     have q33 := Tropic.spot_intro Mist.kit q32 1 (Real.log q5) 57 rfl rfl
     have q34 := Tropic.spot_intro Mist.kit q32 2 (Tropic.Step.zero Mist.kit) 57 rfl rfl
     have q35 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q32 0 q7 57 rfl rfl) _ _ q33 _ _ q34 (Mist.Rule.log_inv q5)
     have q36 := Tropic.Lin.radd Mist.kit q32 q10 (Tropic.Pack.spot (Nat.pow 57 3)) (Tropic.spot_intro Mist.kit q32 3 q10 57 rfl rfl) q9 (Tropic.Pack.spot (Nat.pow 57 4)) (Tropic.spot_intro Mist.kit q32 4 q9 57 rfl rfl) q7 (Tropic.Pack.spot
       (Nat.pow 57 0)) (Tropic.spot_intro Mist.kit q32 0 q7 57 rfl rfl) (Tropic.Op.subRow Mist.kit q7 q9)
     have q37 := Tropic.Lin.rzNeg Mist.kit q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 3)) (Tropic.Pack.spot (Nat.pow 57 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 0)))) q36
     have q38 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q35) _ q37
     have q39 := Tropic.spot_intro Mist.kit q32 6 (Real.log q11) 57 rfl rfl
     have q40 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q32 5 q13 57 rfl rfl) _ _ q39 _ _ q34 (Mist.Rule.log_inv q11)
     have q41 := Tropic.spot_intro Mist.kit q32 7 (Tropic.Op.sub Mist.kit q13 q9) 57 rfl rfl
     have q42 := Tropic.Lin.radd _ _ _ _ q41 _ _ (Tropic.spot_intro Mist.kit q32 4 q9 57 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q32 5 q13 57 rfl rfl) (Tropic.Op.subRow Mist.kit q13 q9)
     have q43 := Tropic.Lin.rzPlus _ _ _ q38 _ (Tropic.Lin.rzPlus _ _ _ q40 _ q42)
     have q44 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q32 8 q15 57 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q32 9 q17 57 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q32 10 q18 57 rfl rfl) (@Eq.refl ℝ q18)
     have q45 := Tropic.Lin.rzNeg Mist.kit q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 8)) (Tropic.Pack.spot (Nat.pow 57 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 10)))) q44
     have q46 := Tropic.spot_intro Mist.kit q32 12 (Real.log q19) 57 rfl rfl
     have q47 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q32 11 q20 57 rfl rfl) _ _ q46 _ _ (Tropic.spot_intro Mist.kit q32 10 q18 57 rfl rfl) (Tropic.Op.subRow Mist.kit q18 (Real.log q19))
     have q48 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req _ q32 _ _ q33 _ _ q46 (@Mist.Rule.eq_log q5 q19 (@Slack.mul_apply q4 k w))) _ (@Tropic.Lin.rzNeg _ q32 _ (@Tropic.Lin.radd _ q32 _ _ (@Tropic.spot_intro _ q32 13 _ 57 rfl rfl) q23 _
       (@Tropic.spot_intro _ q32 14 q23 57 rfl rfl) _ _ (@Tropic.spot_intro _ q32 15 _ 57 rfl rfl) rfl))
     have q49 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q45 _ q47) _ q48
     have q50 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q32 q25 _ (@Tropic.spot_intro _ q32 16 q25 57 rfl rfl) _ _ (@Tropic.spot_intro _ q32 17 _ 57 rfl rfl) _ _ (@Tropic.spot_intro _ q32 15 _ 57 rfl rfl) (@Tropic.Op.subRow _ _ _)) _
       (@Tropic.Lin.req _ q32 q15 _ (Tropic.spot_intro Mist.kit q32 8 q15 57 rfl rfl) _ _ (@Tropic.spot_intro _ q32 17 _ 57 rfl rfl) (@Mist.Rule.eq_log q14 q24 (@Slack.mul_apply q3 b w)))
     have q51 := Tropic.spot_intro Mist.kit q32 19 (Real.log q26) 57 rfl rfl
     have q52 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q32 18 _ 57 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q32 9 q17 57 rfl rfl) _ _ q51 (Tropic.Op.subRow Mist.kit (Real.log q26) q17)
     have q53 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q32 20 q28 57 rfl rfl) _ _ q39 _ _ (Tropic.spot_intro Mist.kit q32 21 q29 57 rfl rfl) (@Eq.refl ℝ q29)
     have q54 := Tropic.Lin.rzNeg Mist.kit q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 20)) (Tropic.Pack.spot (Nat.pow 57 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 21)))) q53
     have q55 := Tropic.Lin.rzPlus _ _ _ q50 _ (Tropic.Lin.rzPlus _ _ _ q52 _ q54)
     have q56 := Tropic.spot_intro Mist.kit q32 23 (Real.log q30) 57 rfl rfl
     have q57 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q32 22 q31 57 rfl rfl) _ _ q56 _ _ (Tropic.spot_intro Mist.kit q32 21 q29 57 rfl rfl) (Tropic.Op.subRow Mist.kit q29 (Real.log q30))
     have q58 := Mist.Rule.eq_log _ _ (Slack.mul_apply (Slack.arch 2) c w)
     have q59 := Tropic.Lin.req _ _ _ _ (@Tropic.spot_intro _ q32 13 _ 57 rfl rfl) _ _ q56 q58
     have q60 := Tropic.spot_intro Mist.kit q32 24 (Tropic.Op.sub Mist.kit (Real.log q26) q23) 57 rfl rfl
     have q61 := Tropic.Lin.radd _ _ _ _ q60 _ _ (Tropic.spot_intro Mist.kit q32 14 q23 57 rfl rfl) _ _ q51 (Tropic.Op.subRow Mist.kit (Real.log q26) q23)
     have q62 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q32 25 _ 57 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q32 20 q28 57 rfl rfl) _ _ q51 (Tropic.Op.subRow Mist.kit (Real.log q26) q28)
     have q63 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q57 _ q59) _ (Tropic.Lin.rzPlus _ _ _ q61 _ q62)
     have q64 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q43 _ q49) _ (Tropic.Lin.rzPlus _ _ _ q55 _ q63)
     have q65 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q12 q8)) (Tropic.Op.leSub Mist.kit q12 q8) (And.left (hc w x))
     have q67 := @Iff.mp (1 ≤ q11) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q26 q11)) (Tropic.Op.leSub Mist.kit q26 q11) (Slack.one_le c w)
     have q68 := Tropic.Step.inv_good Mist.kit q11 q12 rfl true true
     have q70 := fun (q66 : Tropic.Good Mist.kit true true q12) => have q69 := (Mist.Rule.bridge_nn q26 q11 true q67 (Iff.mp q68 q66) :); (Tropic.Step.pos_one _ q69 :)
     have q71 := Tropic.Lin.ofGood _ _ true q10 true _ _ q41 (Mist.Rule.bridge_lr q12 q8 false q65 q70)
     have q72 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q64) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 7))) q71
     have q73 := Tropic.Step.of_zero Mist.kit (Real.log q26) false Real.log_one
     have q74 := Tropic.Lin.times Mist.kit q32 true q10 (Tropic.Pack.spot (Nat.pow 57 19)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q51 q73) 3
     have q76 := @Iff.mp (1 ≤ q5) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q26 q5)) (Tropic.Op.leSub Mist.kit q26 q5) (@Slack.one_le _ w)
     have q77 := Mist.Rule.eq_sign _ _ true (Slack.mul_apply q4 k w)
     have q80 := fun (q75 : Tropic.Good Mist.kit false false q19) => have q78 := (@Iff.mpr (Tropic.Good Mist.kit true true q5) (Tropic.Good Mist.kit true true q19) q77 (Tropic.Step.of_zero Mist.kit q19 true q75) :);
       (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q26 q5 true q76 q78) :)
     have q81 := Tropic.Step.of_zero Mist.kit q20 true (Mist.Rule.log_mul _ _ _ rfl q80)
     have q82 := Tropic.Lin.ofGood Mist.kit q32 true q10 true q20 (Tropic.Pack.spot (Nat.pow 57 11)) (Tropic.spot_intro Mist.kit q32 11 q20 57 rfl rfl) q81
     have q83 := Tropic.Lin.plus Mist.kit q32 true q10 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 57 19)) 3) q74 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 11))) q82
     have q85 := @Iff.mp (1 ≤ q14) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q26 q14)) (Tropic.Op.leSub Mist.kit q26 q14) (Slack.one_le q4 w)
     have q86 := Mist.Rule.eq_sign _ _ true (Slack.mul_apply q3 b w)
     have q89 := fun (q84 : Tropic.Good Mist.kit false false q24) => have q87 := (@Iff.mpr (Tropic.Good Mist.kit true true q14) (Tropic.Good Mist.kit true true q24) q86 (Tropic.Step.of_zero Mist.kit q24 true q84) :);
       (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q26 q14 true q85 q87) :)
     have q90 := Tropic.Step.of_zero Mist.kit q25 true (Mist.Rule.log_mul _ _ _ rfl q89)
     have q91 := Tropic.Lin.ofGood Mist.kit q32 true q10 true q25 (Tropic.Pack.spot (Nat.pow 57 16)) (Tropic.spot_intro Mist.kit q32 16 q25 57 rfl rfl) q90
     have q92 := @Iff.mp (1 ≤ q16) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q26 q16)) (Tropic.Op.leSub Mist.kit q26 q16) (Slack.one_le k w)
     have q93 := Mist.Rule.bridge_lr q26 q16 false q92 (Tropic.Step.pos_one Mist.kit)
     have q94 := Tropic.spot_intro Mist.kit q32 18 (Tropic.Op.sub Mist.kit (Real.log q26) q17) 57 rfl rfl
     have q95 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 16))) q91 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 18))) (Tropic.Lin.ofGood _ _ true q10 true _ _ q94 q93)
     have q97 := Mist.Rule.eq_sign _ _ true (Slack.mul_apply (Slack.arch 2) c w)
     have q98 := Tropic.Step.inv_good Mist.kit q11 q12 rfl true false
     have q101 := fun (q99 : ¬Tropic.Good Mist.kit true false q12) => have q100 := (Mist.Rule.bridge_nn q26 q11 true q67 (Iff.mp q68 (Tropic.Step.sign_cover _ _ q99)) :); (Tropic.Step.pos_one _ q100 :)
     have q104 := @Iff.mp (1 ≤ q21) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q26 q21)) (Tropic.Op.leSub Mist.kit q26 q21) (Slack.one_le q3 w)
     have q106 := fun (q96 : Tropic.Good Mist.kit false false q27) => have q102 := (Tropic.Step.prod_sign _ _ _ q30 rfl _ _ (Tropic.Step.of_zero Mist.kit q27 true q96) (Iff.mp q98 (Classical.byContradiction q101)) :); have q103 := (@Iff.mpr
       (Tropic.Good Mist.kit true true q21) (Tropic.Good Mist.kit true true q30) q97 q102 :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q26 q21 true q104 q103) :)
     have q108 := Tropic.Step.inv_good Mist.kit q11 q12 rfl false false
     have q111 := fun (q107 : Tropic.Good Mist.kit false false q11) => have q109 := (Tropic.Step.of_zero Mist.kit q12 true (Iff.mpr q108 q107) :); have q110 := (Mist.Rule.bridge_nn q26 q11 true q67 (Iff.mp q68 q109) :);
       (Tropic.Step.pos_one _ q110 :)
     have q112 := Tropic.Step.prod_nz Mist.kit q27 q11 q30 rfl q106 q111
     have q113 := Tropic.Step.of_zero Mist.kit q31 true (Mist.Rule.log_mul _ _ _ rfl q112)
     have q114 := Tropic.Lin.ofGood Mist.kit q32 true q10 true q31 (Tropic.Pack.spot (Nat.pow 57 22)) (Tropic.spot_intro Mist.kit q32 22 q31 57 rfl rfl) q113
     have q115 := @Iff.mp (1 ≤ q22) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q26 q22)) (Tropic.Op.leSub Mist.kit q26 q22) (Slack.one_le b w)
     have q116 := Mist.Rule.bridge_lr q26 q22 false q115 (Tropic.Step.pos_one Mist.kit)
     have q117 := @Iff.mp (1 ≤ q27) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q26 q27)) (Tropic.Op.leSub Mist.kit q26 q27) (Slack.one_le (Slack.arch 2) w)
     have q118 := Mist.Rule.bridge_lr q26 q27 false q117 (Tropic.Step.pos_one Mist.kit)
     have q119 := Tropic.spot_intro Mist.kit q32 25 (Tropic.Op.sub Mist.kit (Real.log q26) q28) 57 rfl rfl
     have q120 := Tropic.Lin.ofGood _ _ true q10 true _ _ q119 q118
     have q121 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 24))) (Tropic.Lin.ofGood _ _ true q10 true _ _ q60 q116) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 25))) q120
     have q122 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 22))) q114 _ q121
     have q123 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q72 _ q83) _ (Tropic.Lin.plus _ _ _ _ _ q95 _ q122)
     let q125 : ℝ := Tropic.Op.sub Mist.kit q6 q8
     have q131 := fun (q128 : Tropic.Good Mist.kit true true q8) => have q129 := (Iff.mp q68 (Mist.Rule.bridge_nn q12 q8 true q65 q128) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q26 q11 true q67 q129) :)
     have q133 := fun (q1 : (¬q5⁻¹ ≤ DFunLike.coe (World.v w) (a x) * size Y w (f x) / size X w x ^ d :)) => have q127 := (fun (q124 : Tropic.Good Mist.kit true true q125) => have q126 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q125)
       (Tropic.Op.leSub Mist.kit q6 q8) q124 :); (q1 q126 :) :); (Tropic.Lin.finish Mist.kit q32 true q10 true (Tropic.Pack.spot (Nat.pow 57 3)) (@Tropic.spot_intro _ _ 3 _ 57 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 0))
                                                                    (Tropic.Pack.spot (Nat.pow 57 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                    (Nat.pow 57 3)) (Tropic.Pack.spot (Nat.pow 57 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 0)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                    (Tropic.Pack.spot (Nat.pow 57 5)) (Tropic.Pack.spot (Nat.pow 57 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                    (Tropic.Pack.spot (Nat.pow 57 7)) (Tropic.Pack.spot (Nat.pow 57 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 8)) (Tropic.Pack.spot (Nat.pow 57 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 57 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 11)) (Tropic.Pack.spot (Nat.pow 57 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 57 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 12)))) (Tropic.Pack.swap
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 13)) (Tropic.Pack.spot (Nat.pow 57 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 15))))))))
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 16)) (Tropic.Pack.spot (Nat.pow 57 17)))
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 15)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 17)))))
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 18)) (Tropic.Pack.spot (Nat.pow 57 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 57 19)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 20)) (Tropic.Pack.spot (Nat.pow 57 6))) (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 57 21))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 22)) (Tropic.Pack.spot
                                                                    (Nat.pow 57 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 21)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 13)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 57 23))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 24)) (Tropic.Pack.spot (Nat.pow 57 14))) (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 57 19)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 25)) (Tropic.Pack.spot (Nat.pow 57 20))) (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 57 19)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 7)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 57 19)) 3)
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 16))) (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 57 18)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 22))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 57 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 25))))))) q123 0 (@Tropic.checked _ q32 _ 57 rfl rfl) (Mist.Rule.bridge_s q6 q8 false q127 q131) :)
     exact Classical.byContradiction q133)
  · intro x y
    obtain ⟨r, s, hr, -, h⟩ := hb w x y
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := chord Y w (f x) (f y)
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q4 := Slack.arch 2 * c
     let q5 := q4 * b
     let q6 := (q5 * k).toFun w
     let q7 := chord X w x y
     let q8 : ℝ := Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)
     let q9 : ℝ := Tropic.Op.mul Mist.kit q6 q7
     let q10 := Real.log q9
     let q11 : ℝ := Tropic.Op.sub Mist.kit q8 q10
     let q12 := Real.log q2
     let q13 : ℝ := Tropic.Op.sub Mist.kit q12 q10
     let q14 := Y.coord (f x)
     let q15 := World.sup w (r • q14)
     let q16 : ℝ := Tropic.Op.add Mist.kit q12 (Real.log q15)
     let q17 : ℝ := Tropic.Op.mul Mist.kit q2 q15
     let q18 := Real.log q17
     let q19 : ℝ := Tropic.Op.sub Mist.kit q16 q18
     let q20 := World.loss w 2
     let q21 := Real.log q20
     let q22 := World.sup w (r • q14 - s • Y.coord (f y))
     let q23 := Real.log q22
     let q24 : ℝ := Tropic.Op.add Mist.kit q21 q23
     let q25 : ℝ := Tropic.Op.mul Mist.kit q20 q22
     let q26 := Real.log q25
     let q27 : ℝ := Tropic.Op.sub Mist.kit q24 q26
     let q28 := c.toFun w
     let q29 : ℝ := Tropic.Op.inv Mist.kit q28
     let q30 := Real.log q29
     let q31 : ℝ := Tropic.Op.div Mist.kit (Tropic.Op.mul Mist.kit (DFunLike.coe (World.v w) (a x)) (size Y w (f x))) (size X w x ^ d)
     let q32 := Real.log q31
     let q33 := b.toFun w
     let q34 : ℝ := Tropic.Op.add Mist.kit (Real.log q33) (Real.log q7)
     let q35 : ℝ := Tropic.Op.mul Mist.kit q33 q7
     let q36 := Real.log q35
     let q37 : ℝ := Tropic.Op.sub Mist.kit q34 q36
     let q38 := q5.toFun w
     let q39 := Real.log q38
     let q40 := k.toFun w
     let q41 := Real.log q40
     let q42 : ℝ := Tropic.Op.add Mist.kit q39 q41
     let q43 : ℝ := Tropic.Op.mul Mist.kit q38 q40
     let q44 : ℝ := Tropic.Op.sub Mist.kit q42 (Real.log q43)
     let q45 := q4.toFun w
     let q46 : ℝ := Tropic.Op.mul Mist.kit q45 q33
     let q47 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q45) (Real.log q33)) (Real.log q46)
     let q48 : ℝ := Tropic.Step.one Mist.kit
     let q49 := (Slack.arch 2).toFun w
     let q50 : ℝ := Tropic.Op.add Mist.kit (Real.log q49) (Real.log q28)
     let q51 : ℝ := Tropic.Op.mul Mist.kit q49 q28
     let q52 := Real.log q51
     let q53 : ℝ := Tropic.Op.sub Mist.kit q50 q52
     let q54 : ℝ := Tropic.Op.sup Mist.kit q48 q20
     let q55 := Real.log q54
     let q56 : (Tropic.Basis Mist.kit) := { base := 89, env := Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q6) fun h => Real.log q7)
                                              (Tropic.fork Mist.kit 2 (fun h => q8) (Tropic.fork Mist.kit 3 (fun h => q11) fun h => q10))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => q13) (Tropic.fork Mist.kit 6 (fun h => q12)
                                              fun h => Real.log q15)) (Tropic.fork Mist.kit 8 (fun h => q16) (Tropic.fork Mist.kit 9 (fun h => q19) fun h => q18)))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11
                                              (fun h => q21) fun h => q23) (Tropic.fork Mist.kit 13 (fun h => q24) (Tropic.fork Mist.kit 14 (fun h => q27) fun h => q26))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 16 (fun h =>
                                              Tropic.Op.sub Mist.kit q18 q26) (Tropic.fork Mist.kit 17 (fun h => q30) fun h => Real.log q28)) (Tropic.fork Mist.kit 19 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 20 (fun h =>
                                              Tropic.Op.sub Mist.kit q30 q32) fun h => q32))))) (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22 (fun h => Real.log q33) fun h => q34)
       (Tropic.fork Mist.kit 24 (fun h => q37) (Tropic.fork Mist.kit 25 (fun h => q36) fun h => Tropic.Op.sub Mist.kit q23 q36))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 27 (fun h => q39) (Tropic.fork Mist.kit 28 (fun h => q41)
       fun h => q42)) (Tropic.fork Mist.kit 30 (fun h => q44) (Tropic.fork Mist.kit 31 (fun h => Real.log q43) fun h => Real.log q45)))) (Tropic.fork Mist.kit 37 (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 33 (fun h =>
       Tropic.Op.add Mist.kit (Real.log q45) (Real.log q33)) fun h => q47) (Tropic.fork Mist.kit 35 (fun h => Real.log q46) (Tropic.fork Mist.kit 36 (fun h => Tropic.Op.sub Mist.kit (Real.log q48) q41) fun h => Real.log q48)))
       (Tropic.fork Mist.kit 40 (Tropic.fork Mist.kit 38 (fun h => Real.log q49) (Tropic.fork Mist.kit 39 (fun h => q50) fun h => q53)) (Tropic.fork Mist.kit 41 (fun h => q52) (Tropic.fork Mist.kit 42 (fun h =>
       Tropic.Op.sub Mist.kit q55 q21) fun h => q55))))) }
     have q57 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q56 3 q11 89 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q56 4 q10 89 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q56 2 q8 89 rfl rfl) (Tropic.Op.subRow Mist.kit q8 q10)
     have q58 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q56 5 q13 89 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q56 4 q10 89 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q56 6 q12 89 rfl rfl) (Tropic.Op.subRow Mist.kit q12 q10)
     have q59 := Tropic.Lin.rzNeg Mist.kit q56 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 5)) (Tropic.Pack.spot (Nat.pow 89 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 6)))) q58
     have q60 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 89 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 89 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 89 rfl rfl) rfl)) _
       (Tropic.Lin.rzPlus _ _ _ q57 _ q59)
     have q61 := Tropic.spot_intro Mist.kit q56 7 (Real.log q15) 89 rfl rfl
     have q62 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q56 6 q12 89 rfl rfl) _ _ q61 _ _ (Tropic.spot_intro Mist.kit q56 8 q16 89 rfl rfl) (@Eq.refl ℝ q16)
     have q63 := Tropic.Lin.rzNeg Mist.kit q56 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 6)) (Tropic.Pack.spot (Nat.pow 89 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 8)))) q62
     have q64 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q56 9 q19 89 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q56 10 q18 89 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q56 8 q16 89 rfl rfl) (Tropic.Op.subRow Mist.kit q16 q18)
     have q65 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q56 11 q21 89 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q56 12 q23 89 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q56 13 q24 89 rfl rfl) rfl
     have q66 := Tropic.Lin.rzPlus _ _ _ q63 _ (Tropic.Lin.rzPlus _ _ _ q64 _ q65)
     have q67 := Tropic.Lin.radd Mist.kit q56 q27 (Tropic.Pack.spot (Nat.pow 89 14)) (Tropic.spot_intro Mist.kit q56 14 q27 89 rfl rfl) q26 (Tropic.Pack.spot (Nat.pow 89 15)) (Tropic.spot_intro Mist.kit q56 15 q26 89 rfl rfl) q24
       (Tropic.Pack.spot (Nat.pow 89 13)) (Tropic.spot_intro Mist.kit q56 13 q24 89 rfl rfl) (Tropic.Op.subRow Mist.kit q24 q26)
     have q68 := Tropic.Lin.rzNeg Mist.kit q56 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 14)) (Tropic.Pack.spot (Nat.pow 89 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 13)))) q67
     have q69 := Tropic.spot_intro Mist.kit q56 18 (Real.log q28) 89 rfl rfl
     have q70 := Tropic.spot_intro Mist.kit q56 19 (Tropic.Step.zero Mist.kit) 89 rfl rfl
     have q71 := Tropic.Lin.radd Mist.kit q56 q30 (Tropic.Pack.spot (Nat.pow 89 17)) (Tropic.spot_intro Mist.kit q56 17 q30 89 rfl rfl) (Real.log q28) (Tropic.Pack.spot (Nat.pow 89 18)) q69 (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot
       (Nat.pow 89 19)) q70 (Mist.Rule.log_inv q28)
     have q72 := Tropic.spot_intro Mist.kit q56 16 (Tropic.Op.sub Mist.kit q18 q26) 89 rfl rfl
     have q73 := Tropic.Lin.radd _ _ _ _ q72 _ _ (Tropic.spot_intro Mist.kit q56 15 q26 89 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q56 10 q18 89 rfl rfl) (Tropic.Op.subRow Mist.kit q18 q26)
     have q74 := Tropic.Lin.rzPlus _ _ _ q68 _ (Tropic.Lin.rzPlus _ _ _ q73 _ q71)
     have q75 := Tropic.spot_intro Mist.kit q56 22 (Real.log q33) 89 rfl rfl
     have q76 := Tropic.spot_intro Mist.kit q56 1 (Real.log q7) 89 rfl rfl
     have q77 := Tropic.Lin.radd _ _ _ _ q75 _ _ q76 _ _ (Tropic.spot_intro Mist.kit q56 23 q34 89 rfl rfl) (@Eq.refl ℝ q34)
     have q78 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q56 24 q37 89 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q56 25 q36 89 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q56 23 q34 89 rfl rfl) (Tropic.Op.subRow Mist.kit q34 q36)
     have q79 := Tropic.Lin.rzPlus _ _ _ q77 _ (Tropic.Lin.rzNeg _ _ _ q78)
     have q80 := Tropic.Lin.req _ _ _ _ q61 _ _ (Tropic.spot_intro Mist.kit q56 21 q32 89 rfl rfl) (Mist.Rule.eq_log _ _ hr)
     have q81 := Tropic.spot_intro Mist.kit q56 20 (Tropic.Op.sub Mist.kit q30 q32) 89 rfl rfl
     have q82 := Tropic.Lin.radd _ _ _ _ q81 _ _ (Tropic.spot_intro Mist.kit q56 21 q32 89 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q56 17 q30 89 rfl rfl) (Tropic.Op.subRow Mist.kit q30 q32)
     have q83 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q82 _ q80) _ q79
     have q84 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q60 _ q66) _ (Tropic.Lin.rzPlus _ _ _ q74 _ q83)
     have q85 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q56 27 q39 89 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q56 28 q41 89 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q56 29 q42 89 rfl rfl) (@Eq.refl ℝ q42)
     have q86 := Tropic.Lin.rzNeg Mist.kit q56 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 27)) (Tropic.Pack.spot (Nat.pow 89 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 29)))) q85
     have q87 := Tropic.spot_intro Mist.kit q56 31 (Real.log q43) 89 rfl rfl
     have q88 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q56 30 q44 89 rfl rfl) _ _ q87 _ _ (Tropic.spot_intro Mist.kit q56 29 q42 89 rfl rfl) (Tropic.Op.subRow Mist.kit q42 (Real.log q43))
     have q89 := Tropic.spot_intro Mist.kit q56 26 (Tropic.Op.sub Mist.kit q23 q36) 89 rfl rfl
     have q90 := Tropic.Lin.radd _ _ _ _ q89 _ _ (Tropic.spot_intro Mist.kit q56 25 q36 89 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q56 12 q23 89 rfl rfl) (Tropic.Op.subRow Mist.kit q23 q36)
     have q91 := Tropic.Lin.rzPlus _ _ _ q90 _ (Tropic.Lin.rzPlus _ _ _ q86 _ q88)
     have q92 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q56 _ (@Tropic.Lin.radd _ q56 _ _ (@Tropic.spot_intro _ q56 32 _ 89 rfl rfl) _ _ q75 _ _ (@Tropic.spot_intro _ q56 33 _ 89 rfl rfl) rfl)) _ (@Tropic.Lin.radd _ q56 q47 _
       (@Tropic.spot_intro _ q56 34 q47 89 rfl rfl) _ _ (@Tropic.spot_intro _ q56 35 _ 89 rfl rfl) _ _ (@Tropic.spot_intro _ q56 33 _ 89 rfl rfl) (@Tropic.Op.subRow _ _ _))
     have q93 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req _ q56 _ _ (@Tropic.spot_intro _ q56 0 _ 89 rfl rfl) _ _ q87 (@Mist.Rule.eq_log q6 q43 (@Slack.mul_apply q5 k w))) _ q92
     have q94 := Tropic.spot_intro Mist.kit q56 37 (Real.log q48) 89 rfl rfl
     have q95 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q56 36 _ 89 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q56 28 q41 89 rfl rfl) _ _ q94 (Tropic.Op.subRow Mist.kit (Real.log q48) q41)
     have q96 := Tropic.spot_intro Mist.kit q56 38 (Real.log q49) 89 rfl rfl
     have q97 := Tropic.Lin.radd _ _ _ _ q96 _ _ q69 _ _ (Tropic.spot_intro Mist.kit q56 39 q50 89 rfl rfl) rfl
     have q98 := Tropic.Lin.rzPlus _ _ _ q95 _ (Tropic.Lin.rzNeg _ _ _ q97)
     have q99 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req _ q56 q39 _ (Tropic.spot_intro Mist.kit q56 27 q39 89 rfl rfl) _ _ (@Tropic.spot_intro _ q56 35 _ 89 rfl rfl) (@Mist.Rule.eq_log q38 q46 (@Slack.mul_apply q4 b w))) _ q98
     have q100 := Tropic.Lin.radd Mist.kit q56 q53 (Tropic.Pack.spot (Nat.pow 89 40)) (Tropic.spot_intro Mist.kit q56 40 q53 89 rfl rfl) q52 (Tropic.Pack.spot (Nat.pow 89 41)) (Tropic.spot_intro Mist.kit q56 41 q52 89 rfl rfl) q50
       (Tropic.Pack.spot (Nat.pow 89 39)) (Tropic.spot_intro Mist.kit q56 39 q50 89 rfl rfl) (Tropic.Op.subRow Mist.kit q50 q52)
     have q101 := Mist.Rule.eq_log _ _ (Slack.mul_apply (Slack.arch 2) c w)
     have q102 := Tropic.Lin.req _ _ _ _ (@Tropic.spot_intro _ q56 32 _ 89 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q56 41 q52 89 rfl rfl) q101
     have q103 := Tropic.Lin.req _ _ _ _ q96 _ _ (Tropic.spot_intro Mist.kit q56 43 q55 89 rfl rfl) (Mist.Rule.eq_log _ q54 (Slack.arch_apply 2 w))
     have q104 := Tropic.spot_intro Mist.kit q56 42 (Tropic.Op.sub Mist.kit q55 q21) 89 rfl rfl
     have q105 := Tropic.Lin.radd _ _ _ _ q104 _ _ (Tropic.spot_intro Mist.kit q56 11 q21 89 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q56 43 q55 89 rfl rfl) (Tropic.Op.subRow Mist.kit q55 q21)
     have q106 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q105) _ q103
     have q107 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q100 _ q102) _ q106
     have q108 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q91 _ q93) _ (Tropic.Lin.rzPlus _ _ _ q99 _ q107)
     have q109 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q84 _ q108)
     have q110 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
     have q112 := @Iff.mp (1 ≤ q6) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q48 q6)) (Tropic.Op.leSub Mist.kit q48 q6) (@Slack.one_le _ w)
     have q114 := fun (q111 : Tropic.Good Mist.kit false false q6) => have q113 := (Mist.Rule.bridge_nn q48 q6 true q112 (Tropic.Step.of_zero Mist.kit q6 true q111) :); (Tropic.Step.pos_one _ q113 :)
     let q118 : ℝ := Tropic.Op.sub Mist.kit q2 q9
     have q121 := Mist.Rule.eq_sign _ _ false (Slack.mul_apply q5 k w)
     have q123 := Mist.Rule.eq_sign _ _ true (Slack.mul_apply q5 k w)
     have q126 := fun (q122 : ¬Tropic.Good Mist.kit true false q43) => have q124 := (@Iff.mpr (Tropic.Good Mist.kit true true q6) (Tropic.Good Mist.kit true true q43) q123 (Tropic.Step.sign_cover _ _ q122) :);
       (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q48 q6 true q112 q124) :)
     have q127 := @Iff.mpr (Tropic.Good Mist.kit true false q6) (Tropic.Good Mist.kit true false q43) q121 (Classical.byContradiction q126)
     have q128 := Tropic.Step.prod_sign Mist.kit q6 q7 q9 (@Eq.refl ℝ q9) false false q127 (chord_nonneg X w x y)
     have q132 := Tropic.Step.inv_good Mist.kit q28 q29 rfl true true
     have q133 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q29 q31)) (Tropic.Op.leSub Mist.kit q29 q31) (And.left (hc w x))
     have q136 := @Iff.mp (1 ≤ q28) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q48 q28)) (Tropic.Op.leSub Mist.kit q48 q28) (Slack.one_le c w)
     have q138 := fun (q131 : Tropic.Good Mist.kit false false q15) => have q134 := (@Iff.mp (Tropic.Good Mist.kit true true q15) (Tropic.Good Mist.kit true true q31) (Mist.Rule.eq_sign _ _ true hr)
       (Tropic.Step.of_zero Mist.kit q15 true q131) :); have q135 := (Iff.mp q132 (Mist.Rule.bridge_nn q29 q31 true q133 q134) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q48 q28 true q136 q135) :)
     have q139 := @World.sup_smul w _ (@Finite.of_fintype Y.ι Y.fin) r q14
     have q140 := @World.sup_nonneg w _ (@Finite.of_fintype Y.ι Y.fin) q14
     let q141 : ℝ := Tropic.Op.mul Mist.kit (DFunLike.coe (World.v w) r) (World.sup w q14)
     have q142 := Tropic.Step.prod_sign Mist.kit (DFunLike.coe (World.v w) r) (World.sup w q14) q141 rfl false false (@And.left _ _ (@Mist.Abs.basic _ _ _ r)) q140
     have q143 := @Iff.mpr (Tropic.Good Mist.kit true false q15) (Tropic.Good Mist.kit true false q141) (Mist.Rule.eq_sign _ _ false q139) q142
     have q144 := Tropic.Step.prod_sign Mist.kit q2 q15 q17 (@Eq.refl ℝ q17) false false (chord_nonneg Y w (f x) (f y)) q143
     have q146 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 q20)) (Tropic.Op.leSub Mist.kit q7 q20) (chord_le X w x y)
     have q148 := fun (q145 : ¬Tropic.Good Mist.kit true false q20) => Mist.Rule.bridge_np q7 q20 true q146 q145 (chord_nonneg X w x y)
     have q151 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q22 q35)) (Tropic.Op.leSub Mist.kit q22 q35) h
     have q153 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q17 q25)) (Tropic.Op.leSub Mist.kit q17 q25) (chord_le_sub Y w (f x) (f y) r s)
     have q170 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q20)) (Tropic.Op.leSub Mist.kit q2 q20) (chord_le Y w (f x) (f y))
     have q188 := fun (q186 : Tropic.Good Mist.kit true true q29) => have q187 := (Mist.Rule.bridge_nn q48 q28 true q136 (@Iff.mp _ _ q132 q186) :); (Tropic.Step.pos_one _ q187 :)
     have q189 := Tropic.Lin.ofGood _ _ true q13 true _ _ q81 (Mist.Rule.bridge_lr q29 q31 false q133 q188)
     have q208 := Tropic.Step.of_zero Mist.kit (Real.log q48) false Real.log_one
     have q209 := Tropic.Lin.ofGood Mist.kit q56 true q13 false (Real.log q48) (Tropic.Pack.spot (Nat.pow 89 37)) q94 q208
     have q213 := fun (q210 : Tropic.Good Mist.kit false false q43) => have q211 := (@Iff.mpr (Tropic.Good Mist.kit true true q6) (Tropic.Good Mist.kit true true q43) q123 (Tropic.Step.of_zero Mist.kit q43 true q210) :);
       (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q48 q6 true q112 q211) :)
     have q214 := Tropic.Step.of_zero Mist.kit q44 true (Mist.Rule.log_mul _ _ _ rfl q213)
     have q215 := Tropic.Lin.ofGood Mist.kit q56 true q13 true q44 (Tropic.Pack.spot (Nat.pow 89 30)) (Tropic.spot_intro Mist.kit q56 30 q44 89 rfl rfl) q214
     have q216 := Tropic.Lin.plus Mist.kit q56 true q13 (Tropic.Pack.spot (Nat.pow 89 37)) q209 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 30))) q215
     have q219 := Mist.Rule.eq_sign _ _ false (Slack.mul_apply q4 b w)
     have q220 := Mist.Rule.eq_sign _ _ false (Slack.mul_apply (Slack.arch 2) c w)
     have q221 := Tropic.Step.inv_good Mist.kit q28 q29 rfl true false
     have q224 := fun (q222 : ¬Tropic.Good Mist.kit true false q29) => have q223 := (Mist.Rule.bridge_nn q48 q28 true q136 (Iff.mp q132 (Tropic.Step.sign_cover _ _ q222)) :); (Tropic.Step.pos_one _ q223 :)
     have q225 := Mist.Rule.eq_sign _ q54 false (Slack.arch_apply 2 w)
     have q226 := Mist.Rule.bridge_nn q54 q20 false (Tropic.Op.maxY Mist.kit q48 q20) (Classical.byContradiction q148)
     have q227 := @Iff.mpr (Tropic.Good Mist.kit true false q49) (Tropic.Good Mist.kit true false q54) q225 q226
     have q228 := Tropic.Step.prod_sign _ _ _ q51 (@Eq.refl ℝ q51) _ _ q227 (Iff.mp q221 (Classical.byContradiction q224))
     have q229 := @Iff.mpr (Tropic.Good Mist.kit true false q45) (Tropic.Good Mist.kit true false q51) q220 q228
     have q236 := Mist.Rule.eq_sign _ _ true (Slack.mul_apply q4 b w)
     have q246 := @Iff.mp (1 ≤ q40) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q48 q40)) (Tropic.Op.leSub Mist.kit q48 q40) (Slack.one_le k w)
     have q247 := Mist.Rule.bridge_lr q48 q40 false q246 (Tropic.Step.pos_one Mist.kit)
     have q248 := Tropic.spot_intro Mist.kit q56 36 (Tropic.Op.sub Mist.kit (Real.log q48) q41) 89 rfl rfl
     have q249 := Tropic.Lin.ofGood _ _ true q13 true _ _ q248 q247
     have q252 := Mist.Rule.eq_sign _ _ true (Slack.mul_apply (Slack.arch 2) c w)
     have q273 := fun (q1 : ¬q2 ≤ q6 * q7) => have q120 := (fun (q117 : Tropic.Good Mist.kit true true q118) => have q119 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q118) (Tropic.Op.leSub Mist.kit q2 q9) q117 :); (q1 q119 :) :);
       have q130 := (fun (q116 : Tropic.Good Mist.kit false false q2) => Mist.Rule.bridge_pn q2 q9 false q120 q128 (Tropic.Step.of_zero Mist.kit q2 true q116) :); have q156 := (fun (q149 : ¬Tropic.Good Mist.kit true false q33) =>
       have q150 := (Tropic.Step.prod_sign Mist.kit q33 q7 q35 rfl true false (Tropic.Step.sign_cover _ _ q149) (chord_nonneg X w x y) :); have q152 := (Tropic.Step.prod_sign Mist.kit q20 q22 q25 (@Eq.refl ℝ q25) false true
       (Classical.byContradiction q148) (Mist.Rule.bridge_nn q22 q35 true q151 q150) :); have q154 := (Tropic.Step.sign_zero _ _ q144 (Mist.Rule.bridge_nn q17 q25 true q153 q152) :);
       (Tropic.Step.prod_nz Mist.kit q2 q15 q17 rfl q130 q138 q154 :) :); have q161 := (fun (q115 : Tropic.Good Mist.kit false false q7) => have q157 := (Tropic.Step.prod_sign _ _ _ q35 rfl _ _ (Classical.byContradiction q156)
       (Tropic.Step.of_zero Mist.kit q7 true q115) :); have q158 := (Tropic.Step.prod_sign Mist.kit q20 q22 q25 (@Eq.refl ℝ q25) false true (Classical.byContradiction q148) (Mist.Rule.bridge_nn q22 q35 true q151 q157) :);
       have q159 := (Tropic.Step.sign_zero _ _ q144 (Mist.Rule.bridge_nn q17 q25 true q153 q158) :); (Tropic.Step.prod_nz Mist.kit q2 q15 q17 rfl q130 q138 q159 :) :); have q162 := (Tropic.Step.prod_nz Mist.kit q6 q7 q9 rfl q114 q161 :);
       have q163 := (Tropic.Step.of_zero Mist.kit q11 true (Mist.Rule.log_mul _ _ _ rfl q162) :); have q164 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro Mist.kit q56 3 q11 89 rfl rfl) q163 :);
       have q165 := (Tropic.Lin.plus Mist.kit q56 true q13 (Tropic.Pack.spot (Nat.pow 89 19)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q70 q110) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 3))) q164 :);
       have q166 := (Tropic.Step.prod_nz Mist.kit q2 q15 q17 rfl q130 q138 :); have q167 := (Tropic.Step.of_zero Mist.kit q19 true (Mist.Rule.log_mul _ _ _ rfl q166) :); have q168 := (Tropic.Lin.ofGood Mist.kit q56 true q13 true q19
       (Tropic.Pack.spot (Nat.pow 89 9)) (Tropic.spot_intro Mist.kit q56 9 q19 89 rfl rfl) q167 :); have q172 := (fun (q169 : Tropic.Good Mist.kit false false q20) => have q171 := (Mist.Rule.bridge_nn q2 q20 true q170
       (Tropic.Step.of_zero Mist.kit q20 true q169) :); (Mist.Rule.bridge_pn q2 q9 false q120 q128 q171 :) :); have q177 := (fun (q173 : Tropic.Good Mist.kit false false q22) => have q174 := (Tropic.Step.prod_sign _ _ _ q25 rfl _ _
       (Classical.byContradiction q148) (Tropic.Step.of_zero Mist.kit q22 true q173) :); have q175 := (Tropic.Step.sign_zero _ _ q144 (Mist.Rule.bridge_nn q17 q25 true q153 q174) :);
       (Tropic.Step.prod_nz Mist.kit q2 q15 q17 rfl q130 q138 q175 :) :); have q178 := (Tropic.Step.prod_nz Mist.kit q20 q22 q25 rfl q172 q177 :); have q179 := (Tropic.Step.of_zero Mist.kit q27 false (Mist.Rule.log_mul _ _ _ rfl q178) :);
       have q180 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro Mist.kit q56 14 q27 89 rfl rfl) q179 :); have q181 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 9))) q168 (Tropic.Pack.spot
       (Nat.pow 89 14)) q180 :); have q184 := (fun (q182 : Tropic.Good Mist.kit true true q17) => Tropic.Step.prod_nz Mist.kit q2 q15 q17 rfl q130 q138 (Tropic.Step.sign_zero _ _ q144 q182) :);
       have q185 := (Tropic.Lin.ofGood _ _ true q13 true _ _ q72 (Mist.Rule.bridge_lr q17 q25 false q153 q184) :); have q190 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 16))) q185 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 89 20))) q189 :); have q191 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q109 _ q165) _ (Tropic.Lin.plus _ _ _ _ _ q181 _ q190) :); have q197 := (fun
       (q192 : Tropic.Good Mist.kit false false q33) => have q193 := (Tropic.Step.prod_sign Mist.kit q33 q7 q35 (@Eq.refl ℝ q35) true false (Tropic.Step.of_zero Mist.kit q33 true q192) (chord_nonneg X w x y) :);
       have q194 := (Tropic.Step.prod_sign Mist.kit q20 q22 q25 (@Eq.refl ℝ q25) false true (Classical.byContradiction q148) (Mist.Rule.bridge_nn q22 q35 true q151 q193) :); have q195 := (Tropic.Step.sign_zero _ _ q144
       (Mist.Rule.bridge_nn q17 q25 true q153 q194) :); (Tropic.Step.prod_nz Mist.kit q2 q15 q17 rfl q130 q138 q195 :) :); have q198 := (Tropic.Step.prod_nz Mist.kit q33 q7 q35 rfl q197 q161 :);
       have q199 := (Tropic.Step.of_zero Mist.kit q37 false (Mist.Rule.log_mul _ _ _ rfl q198) :); have q200 := (Tropic.Lin.ofGood Mist.kit q56 true q13 false q37 (Tropic.Pack.spot (Nat.pow 89 24))
       (Tropic.spot_intro Mist.kit q56 24 q37 89 rfl rfl) q199 :); have q205 := (fun (q201 : Tropic.Good Mist.kit true true q22) => have q202 := (Tropic.Step.prod_sign _ _ _ q25 rfl _ _ (Classical.byContradiction q148) q201 :);
       have q203 := (Tropic.Step.sign_zero _ _ q144 (Mist.Rule.bridge_nn q17 q25 true q153 q202) :); (Tropic.Step.prod_nz Mist.kit q2 q15 q17 rfl q130 q138 q203 :) :); have q206 := (Tropic.Lin.ofGood _ _ true q13 true _ _ q89
       (Mist.Rule.bridge_lr q22 q35 false q151 q205) :); have q207 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 89 24)) q200 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 26))) q206 :);
       have q230 := (Tropic.Step.prod_sign _ _ _ q46 rfl _ _ q229 (Classical.byContradiction q156) :); have q231 := (@Iff.mpr (Tropic.Good Mist.kit true false q38) (Tropic.Good Mist.kit true false q46) q219 q230 :); have q235 := (fun
       (q218 : ¬Tropic.Good Mist.kit true false q40) => have q232 := (Tropic.Step.prod_sign _ _ q40 q43 rfl _ true q231 (Tropic.Step.sign_cover _ _ q218) :); have q233 := (@Iff.mpr (Tropic.Good Mist.kit true true q6)
       (Tropic.Good Mist.kit true true q43) q123 q232 :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q48 q6 true q112 q233) :) :); have q242 := (fun (q217 : Tropic.Good Mist.kit false false q45) =>
       have q237 := (Tropic.Step.prod_sign _ _ _ q46 rfl _ _ (Tropic.Step.of_zero Mist.kit q45 true q217) (Classical.byContradiction q156) :); have q238 := (@Iff.mpr (Tropic.Good Mist.kit true true q38)
       (Tropic.Good Mist.kit true true q46) q236 q237 :); have q239 := (Tropic.Step.prod_sign _ _ _ q43 (@Eq.refl ℝ q43) _ _ q238 (Classical.byContradiction q235) :); have q240 := (@Iff.mpr (Tropic.Good Mist.kit true true q6)
       (Tropic.Good Mist.kit true true q43) q123 q239 :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q48 q6 true q112 q240) :) :); have q243 := (Tropic.Step.prod_nz Mist.kit q45 q33 q46 rfl q242 q197 :);
       have q244 := (Tropic.Step.of_zero Mist.kit q47 true (Mist.Rule.log_mul _ _ _ rfl q243) :); have q245 := (Tropic.Lin.ofGood Mist.kit q56 true q13 true q47 (Tropic.Pack.spot (Nat.pow 89 34))
       (Tropic.spot_intro Mist.kit q56 34 q47 89 rfl rfl) q244 :); have q250 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 34))) q245 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 36))) q249 :);
       have q259 := (fun (q251 : Tropic.Good Mist.kit false false q51) => have q253 := (@Iff.mpr (Tropic.Good Mist.kit true true q45) (Tropic.Good Mist.kit true true q51) q252 (Tropic.Step.of_zero Mist.kit q51 true q251) :);
       have q254 := (Tropic.Step.prod_sign _ _ _ q46 (@Eq.refl ℝ q46) _ _ q253 (Classical.byContradiction q156) :); have q255 := (@Iff.mpr (Tropic.Good Mist.kit true true q38) (Tropic.Good Mist.kit true true q46) q236 q254 :);
       have q256 := (Tropic.Step.prod_sign _ _ _ q43 rfl _ _ q255 (Classical.byContradiction q235) :); have q257 := (@Iff.mpr (Tropic.Good Mist.kit true true q6) (Tropic.Good Mist.kit true true q43) q123 q256 :); (Tropic.Step.pos_one _
       (Mist.Rule.bridge_nn q48 q6 true q112 q257) :) :); have q260 := (Tropic.Step.of_zero Mist.kit q53 true (Mist.Rule.log_mul _ _ _ rfl q259) :); have q261 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _
       (Tropic.spot_intro Mist.kit q56 40 q53 89 rfl rfl) q260 :); have q264 := (fun (q262 : Tropic.Good Mist.kit true true q20) => Mist.Rule.bridge_pn q2 q9 false q120 q128 (Mist.Rule.bridge_nn q2 q20 true q170 q262) :);
       have q265 := (Mist.Rule.bridge_l q54 q20 false (Tropic.Op.maxY Mist.kit q48 q20) q264 :); have q266 := (Tropic.Lin.ofGood _ _ true q13 false _ _ q104 q265 :); have q267 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 89 40))) q261 (Tropic.Pack.spot (Nat.pow 89 42)) q266 :); have q268 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q207 _ q216) _ (Tropic.Lin.plus _ _ _ _ _ q250 _ q267) :); have q271 := (fun
       (q269 : Tropic.Good Mist.kit true true q9) => Tropic.Step.prod_nz Mist.kit q6 q7 q9 rfl q114 q161 (Tropic.Step.sign_zero _ _ q128 q269) :);
       (Tropic.Lin.finish Mist.kit q56 true q13 true (Tropic.Pack.spot (Nat.pow 89 5)) (@Tropic.spot_intro _ _ 5 _ 89 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 0)) (Tropic.Pack.spot (Nat.pow 89 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 2))))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 3)) (Tropic.Pack.spot (Nat.pow 89 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 89 5)) (Tropic.Pack.spot (Nat.pow 89 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 6))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 6))
          (Tropic.Pack.spot (Nat.pow 89 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 9)) (Tropic.Pack.spot (Nat.pow 89 10)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 11)) (Tropic.Pack.spot (Nat.pow 89 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 13)))))))
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 14)) (Tropic.Pack.spot (Nat.pow 89 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 13)))))
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 16)) (Tropic.Pack.spot (Nat.pow 89 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 10)))) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 89 17)) (Tropic.Pack.spot (Nat.pow 89 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 19)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 89 20)) (Tropic.Pack.spot (Nat.pow 89 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 17)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 21)))))
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 22)) (Tropic.Pack.spot (Nat.pow 89 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 23)))) (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 24)) (Tropic.Pack.spot (Nat.pow 89 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 23))))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 26)) (Tropic.Pack.spot (Nat.pow 89 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 89 27)) (Tropic.Pack.spot (Nat.pow 89 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 29))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 30)) (Tropic.Pack.spot
          (Nat.pow 89 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 29)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 31)))) (Tropic.Pack.plus
          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 32)) (Tropic.Pack.spot (Nat.pow 89 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 33))))) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 89 34)) (Tropic.Pack.spot (Nat.pow 89 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 33))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 27))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 35)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 36)) (Tropic.Pack.spot (Nat.pow 89 28))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 89 37)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 38)) (Tropic.Pack.spot (Nat.pow 89 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 39))))))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 40)) (Tropic.Pack.spot (Nat.pow 89 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 39)))) (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 89 32)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 41))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 42)) (Tropic.Pack.spot (Nat.pow 89 11)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 43))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 38)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 43))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 19))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 9))) (Tropic.Pack.spot (Nat.pow 89 14))) (Tropic.Pack.plus (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 89 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 20)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 24)) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 89 26)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 37)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 30))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 34)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 36)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 40))) (Tropic.Pack.spot (Nat.pow 89 42)))))) (Tropic.Lin.plus _ _ _ _ _ q191 _ q268) 0
          (@Tropic.checked _ q56 _ 89 rfl rfl) (Mist.Rule.bridge_s q2 q9 false q120 q271) :)
     exact Classical.byContradiction q273)
  · intro _ x y h
    have aux x y (h : X.chord w x y < (b w * c w)⁻¹) :
        w.v (a x) * Y.size w (f x) / X.size w x ^ d ≤
        w.v (a y) * Y.size w (f y) / X.size w y ^ d := by
      obtain ⟨r, s, hr, hs, he⟩ := hb w x y
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 _ _ _
       let q2 := b.toFun w
       let q3 := c.toFun w
       let q4 : ℝ := Tropic.Op.mul Mist.kit q2 q3
       let q5 : ℝ := Tropic.Op.inv Mist.kit q4
       let q6 := chord X w x y
       let q7 : ℝ := Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q6)
       let q8 : ℝ := Tropic.Op.inv Mist.kit q3
       let q9 : ℝ := Tropic.Op.div Mist.kit (Tropic.Op.mul Mist.kit (DFunLike.coe (World.v w) (a x)) (size Y w (f x))) (size X w x ^ d)
       let q10 := World.sup w (r • Y.coord (f x))
       let q11 : ℝ := Tropic.Op.mul Mist.kit q2 q6
       let q12 := World.sup w (r • Y.coord (f x) - s • Y.coord (f y))
       let q13 := World.sup w (s • Y.coord (f y))
       let q14 : ℝ := Tropic.Op.sup Mist.kit q12 q13
       let q15 : ℝ := Tropic.Op.div Mist.kit (Tropic.Op.mul Mist.kit (DFunLike.coe (World.v w) (a y)) (size Y w (f y))) (size X w y ^ d)
       let q16 : ℝ := Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q15)
       let q17 : (Tropic.Basis Mist.kit) := { base := 43, env := Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) (Tropic.fork Mist.kit 1 (fun h => Real.log q3) fun h =>
                                                Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) (Real.log q4))
                                                (Tropic.fork Mist.kit 4 (fun h => Real.log q4) fun h => Real.log q5))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 7 (fun h =>
                                                q7) fun h => Real.log q6)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q9)) (Tropic.fork Mist.kit 11
                                                (fun h => Real.log q9) fun h => Real.log q10)))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6))
         (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) (Real.log q11)) fun h => Real.log q11)) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Real.log q12)
         (Real.log q11)) (Tropic.fork Mist.kit 17 (fun h => Real.log q12) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q12)))) (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (fun h => Real.log q14) (Tropic.fork Mist.kit 20
         (fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q14)) fun h => q16)) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22 (fun h => Real.log q15) fun h => Tropic.Op.sub Mist.kit (Real.log q13) (Real.log q15))
         (Tropic.fork Mist.kit 24 (fun h => Real.log q13) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q13))))) }
       have q18 := Tropic.spot_intro Mist.kit q17 3 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) (Real.log q4)) 43 rfl rfl
       have q19 := Tropic.spot_intro Mist.kit q17 4 (Real.log q4) 43 rfl rfl
       have q20 := Tropic.spot_intro Mist.kit q17 2 (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) 43 rfl rfl
       have q21 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) (Real.log q4)
       have q22 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q17 _ _ (@Tropic.spot_intro _ q17 5 _ 43 rfl rfl) _ _ q19 _ _ (@Tropic.spot_intro _ q17 6 _ 43 rfl rfl) (@Mist.Rule.log_inv q4))
       have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q18 _ _ q19 _ _ q20 q21) _ q22
       have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 43 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 43 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 43 rfl rfl) rfl)) _ q23
       have q25 := Tropic.spot_intro Mist.kit q17 8 (Real.log q6) 43 rfl rfl
       have q26 := Tropic.spot_intro Mist.kit q17 5 (Real.log q5) 43 rfl rfl
       have q27 := Tropic.Op.subRow Mist.kit (Real.log q5) (Real.log q6)
       have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q17 7 q7 43 rfl rfl) _ _ q25 _ _ q26 q27
       have q29 := Tropic.spot_intro Mist.kit q17 9 (Real.log q8) 43 rfl rfl
       have q30 := Tropic.spot_intro Mist.kit q17 1 (Real.log q3) 43 rfl rfl
       have q31 := Tropic.spot_intro Mist.kit q17 6 (Tropic.Step.zero Mist.kit) 43 rfl rfl
       have q32 := Tropic.Lin.radd _ _ _ _ q29 _ _ q30 _ _ q31 (Mist.Rule.log_inv q3)
       have q33 := Tropic.spot_intro Mist.kit q17 10 (Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q9)) 43 rfl rfl
       have q34 := Tropic.spot_intro Mist.kit q17 11 (Real.log q9) 43 rfl rfl
       have q35 := Tropic.Op.subRow Mist.kit (Real.log q8) (Real.log q9)
       have q36 := Tropic.Lin.rzPlus _ _ _ q32 _ (Tropic.Lin.radd _ _ _ _ q33 _ _ q34 _ _ q29 q35)
       have q37 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q28) _ q36
       have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q17 _ _ (@Tropic.spot_intro _ q17 0 _ 43 rfl rfl) _ _ q25 _ _ (@Tropic.spot_intro _ q17 13 _ 43 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg _ q17 _ (@Tropic.Lin.radd _ q17 _ _
         (@Tropic.spot_intro _ q17 14 _ 43 rfl rfl) _ _ (@Tropic.spot_intro _ q17 15 _ 43 rfl rfl) _ _ (@Tropic.spot_intro _ q17 13 _ 43 rfl rfl) (@Tropic.Op.subRow _ _ _)))
       have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req _ q17 _ _ (@Tropic.spot_intro _ q17 12 _ 43 rfl rfl) _ _ q34 (@Mist.Rule.eq_log q10 q9 hr)) _ q38
       have q40 := Tropic.spot_intro Mist.kit q17 16 (Tropic.Op.sub Mist.kit (Real.log q12) (Real.log q11)) 43 rfl rfl
       have q41 := Tropic.spot_intro Mist.kit q17 15 (Real.log q11) 43 rfl rfl
       have q42 := Tropic.spot_intro Mist.kit q17 17 (Real.log q12) 43 rfl rfl
       have q43 := Tropic.Op.subRow Mist.kit (Real.log q12) (Real.log q11)
       have q44 := Tropic.spot_intro Mist.kit q17 18 (Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q12)) 43 rfl rfl
       have q45 := Tropic.spot_intro Mist.kit q17 19 (Real.log q14) 43 rfl rfl
       have q46 := Tropic.Op.subRow Mist.kit (Real.log q14) (Real.log q12)
       have q47 := Tropic.spot_intro Mist.kit q17 12 (Real.log q10) 43 rfl rfl
       have q48 := Tropic.spot_intro Mist.kit q17 20 (Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q14)) 43 rfl rfl
       have q49 := Tropic.Op.subRow Mist.kit (Real.log q10) (Real.log q14)
       have q50 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q44 _ _ q42 _ _ q45 q46) _ (Tropic.Lin.radd _ _ _ _ q48 _ _ q45 _ _ q47 q49)
       have q51 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q40 _ _ q41 _ _ q42 q43) _ q50
       have q52 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q24 _ q37) _ (Tropic.Lin.rzPlus _ _ _ q39 _ q51)
       have q56 := fun (q54 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 q6)) => have q55 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 q6)) (Tropic.Op.leSub Mist.kit q5 q6) q54 :);
         (Iff.mp (Tropic.Op.ltNot Mist.kit q6 q5) h q55 :)
       have q57 := Tropic.Step.inv_good Mist.kit q4 q5 (@Eq.refl ℝ q5) true true
       have q59 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       have q60 := Mist.Rule.eq_sign _ (Tropic.Step.one Mist.kit) false (@World.loss_ultra _ qi1 2)
       have q62 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 (World.loss w 2))) (Tropic.Op.leSub Mist.kit q6 (World.loss w 2)) (chord_le X w x y)
       have q64 := fun (q61 : ¬Tropic.Good Mist.kit true false (World.loss w 2)) => Mist.Rule.bridge_np q6 (World.loss w 2) true q62 q61 (chord_nonneg X w x y)
       have q65 := @Iff.mp (Tropic.Good Mist.kit true false (World.loss w 2)) (Tropic.Good Mist.kit true false (Tropic.Step.one Mist.kit)) q60 (Classical.byContradiction q64)
       have q66 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q3
       have q67 := @Iff.mp (1 ≤ q3) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q3)) q66 (Slack.one_le c w)
       have q69 := fun (q58 : ¬Tropic.Good Mist.kit true false q3) => Mist.Rule.bridge_np (Tropic.Step.one Mist.kit) q3 true q67 q58 q65
       have q72 := fun (q53 : Tropic.Good Mist.kit false false q2) => have q70 := (Tropic.Step.prod_sign _ _ _ q4 rfl _ _ (Tropic.Step.of_zero Mist.kit q2 true q53) (Classical.byContradiction q69) :);
         (Mist.Rule.bridge_pn q5 q6 false q56 (chord_nonneg X w x y) (Iff.mpr q57 q70) :)
       have q75 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q2
       have q76 := @Iff.mp (1 ≤ q2) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q2)) q75 (Slack.one_le b w)
       have q78 := fun (q74 : ¬Tropic.Good Mist.kit true false q2) => Mist.Rule.bridge_np (Tropic.Step.one Mist.kit) q2 true q76 q74 q65
       have q79 := Tropic.Step.inv_good Mist.kit q3 q8 rfl true true
       have q80 := Tropic.Step.inv_good Mist.kit q3 q8 rfl false false
       have q84 := fun (q73 : Tropic.Good Mist.kit false false q3) => have q81 := (Tropic.Step.of_zero Mist.kit q8 true (Iff.mpr q80 q73) :); have q82 := (Tropic.Step.prod_sign _ _ _ q4 rfl _ _ (Classical.byContradiction q78)
         (Iff.mp q79 q81) :); (Mist.Rule.bridge_pn q5 q6 false q56 (chord_nonneg X w x y) (Iff.mpr q57 q82) :)
       have q85 := Tropic.Step.prod_nz Mist.kit q2 q3 q4 rfl q72 q84
       have q86 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) (Real.log q4)) true (Mist.Rule.log_mul _ _ _ rfl q85)
       have q87 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 q9)) (Tropic.Op.leSub Mist.kit q8 q9) (And.left (hc w x))
       have q91 := fun (q88 : Tropic.Good Mist.kit true true q8) => have q89 := (Tropic.Step.prod_sign _ _ _ q4 rfl _ _ (Classical.byContradiction q78) (@Iff.mp _ _ q79 q88) :);
         (Mist.Rule.bridge_pn q5 q6 false q56 (chord_nonneg X w x y) (Iff.mpr q57 q89) :)
       have q92 := Tropic.Lin.ofGood _ _ true q7 true _ _ q33 (Mist.Rule.bridge_lr q8 q9 false q87 q91)
       have q93 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q18 q86) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))) q92
       have q94 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q52) _ q93
       have q96 := @World.sup_sub_ultra' _ _ (@Finite.of_fintype Y.ι Y.fin) qi1 (r • Y.coord (f x)) (s • Y.coord (f y))
       have q97 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 q14)) (Tropic.Op.leSub Mist.kit q10 q14) (And.left (And.right q96))
       have q99 := Tropic.spot_intro Mist.kit q17 22 (Real.log q15) 43 rfl rfl
       have q100 := Tropic.Op.subRow Mist.kit (Real.log q9) (Real.log q15)
       have q101 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q17 21 q16 43 rfl rfl) _ _ q99 _ _ q34 q100
       have q102 := Tropic.Lin.req _ _ _ _ q47 _ _ q34 (Mist.Rule.eq_log _ _ hr)
       have q103 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q101) _ q102
       have q104 := Tropic.spot_intro Mist.kit q17 24 (Real.log q13) 43 rfl rfl
       have q105 := Tropic.spot_intro Mist.kit q17 23 (Tropic.Op.sub Mist.kit (Real.log q13) (Real.log q15)) 43 rfl rfl
       have q106 := Tropic.Op.subRow Mist.kit (Real.log q13) (Real.log q15)
       have q107 := Tropic.Lin.radd _ _ _ _ q105 _ _ q99 _ _ q104 q106
       have q108 := Tropic.spot_intro Mist.kit q17 25 (Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q13)) 43 rfl rfl
       have q109 := Tropic.Op.subRow Mist.kit (Real.log q14) (Real.log q13)
       have q110 := Tropic.Lin.radd _ _ _ _ q108 _ _ q104 _ _ q45 q109
       have q111 := Tropic.Lin.rzPlus _ _ _ q110 _ (Tropic.Lin.radd _ _ _ _ q48 _ _ q45 _ _ q47 q49)
       have q112 := Tropic.Lin.rzPlus _ _ _ q103 _ (Tropic.Lin.rzPlus _ _ _ q107 _ q111)
       have q121 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q13 q15)) (Tropic.Op.leSub Mist.kit q13 q15) hs
       have q128 := fun (q124 : Tropic.Good Mist.kit true true q10) => have q125 := (Mist.Rule.bridge_nn q8 q9 true q87 (@Iff.mp _ _ (Mist.Rule.eq_sign _ _ true hr) q124) :); have q126 := (Tropic.Step.prod_sign _ _ _ q4 (@Eq.refl ℝ q4) _ _
         (Classical.byContradiction q78) (Iff.mp q79 q125) :); (Mist.Rule.bridge_pn q5 q6 false q56 (chord_nonneg X w x y) (Iff.mpr q57 q126) :)
       have q129 := Tropic.Lin.ofGood _ _ true q16 true _ _ q48 (Mist.Rule.bridge_lr q10 q14 false q97 q128)
       have q147 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q12 q11)) (Tropic.Op.leSub Mist.kit q12 q11) he
       have q166 := Tropic.Lin.ofGood _ _ true q7 true _ _ q48 (Mist.Rule.bridge_lr q10 q14 false q97 q128)
       have q178 := fun (q1 : (¬DFunLike.coe (World.v w) (a x) * size Y w (f x) / size X w x ^ d ≤ DFunLike.coe (World.v w) (a y) * size Y w (f y) / size X w y ^ d :)) => have q135 := (fun (q133 : Tropic.Good Mist.kit true true
         (Tropic.Op.sub Mist.kit q9 q15)) => have q134 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q9 q15)) (Tropic.Op.leSub Mist.kit q9 q15) q133 :); (q1 q134 :) :); have q144 := (fun
         (q98 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q14 q12)) => have q114 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q12 q13 q98) :); have q120 := (fun (q113 : Tropic.Good Mist.kit true true q13) =>
         have q115 := (Mist.Rule.bridge_nn q10 q14 true q97 (Mist.Rule.bridge_nn q14 q13 true q114 q113) :); have q116 := (@Iff.mp (Tropic.Good Mist.kit true true q10) (Tropic.Good Mist.kit true true q9)
         (Mist.Rule.eq_sign _ _ true hr) q115 :); have q117 := (Iff.mp q79 (Mist.Rule.bridge_nn q8 q9 true q87 q116) :); have q118 := (Tropic.Step.prod_sign _ _ _ q4 rfl _ _ (Classical.byContradiction q78) q117 :);
         (Mist.Rule.bridge_pn q5 q6 false q56 (chord_nonneg X w x y) (Iff.mpr q57 q118) :) :); have q122 := (Tropic.Lin.ofGood _ _ true q16 true _ _ q105 (Mist.Rule.bridge_lr q13 q15 false q121 q120) :);
         have q123 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q112) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 23))) q122 :); have q130 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q12 q13 q98) :);
         have q131 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q13)) true q130 :); have q132 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 25)))
         (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q108 q131) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 20))) q129 :); have q142 := (fun (q136 : Tropic.Good Mist.kit true true q15) => have q137 := (Mist.Rule.bridge_nn q14 q13 true q114
         (Mist.Rule.bridge_nn q13 q15 true q121 q136) :); have q138 := (@Iff.mp (Tropic.Good Mist.kit true true q10) (Tropic.Good Mist.kit true true q9) (Mist.Rule.eq_sign _ _ true hr) (Mist.Rule.bridge_nn q10 q14 true q97 q137) :);
         have q139 := (Iff.mp q79 (Mist.Rule.bridge_nn q8 q9 true q87 q138) :); have q140 := (Tropic.Step.prod_sign _ _ _ q4 rfl _ _ (Classical.byContradiction q78) q139 :); (Mist.Rule.bridge_pn q5 q6 false q56 (chord_nonneg X w x y)
         (Iff.mpr q57 q140) :) :); (Tropic.Lin.finish Mist.kit q17 true q16 true (Tropic.Pack.spot (Nat.pow 43 21)) (Tropic.spot_intro Mist.kit q17 21 q16 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 21)) (Tropic.Pack.spot (Nat.pow 43 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 11))))) (Tropic.Pack.plus (Tropic.Pack.spot
         (Nat.pow 43 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 23)) (Tropic.Pack.spot (Nat.pow 43 22))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 43 24)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 25)) (Tropic.Pack.spot (Nat.pow 43 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 19))))
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 20)) (Tropic.Pack.spot (Nat.pow 43 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 23))))
         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 20))))) (Tropic.Lin.plus _ _ _ _ _ q123 _ q132) 0 (@Tropic.checked _ q17 _ 43 rfl rfl)
         (Mist.Rule.bridge_s q9 q15 false q135 q142) :) :); have q145 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q144) :); have q153 := (fun (q95 : Tropic.Good Mist.kit false false q6) =>
         have q146 := (Tropic.Step.prod_sign _ _ _ q11 rfl _ _ (Classical.byContradiction q78) (Tropic.Step.of_zero Mist.kit q6 true q95) :); have q148 := (Mist.Rule.bridge_nn q14 q12 true q145
         (Mist.Rule.bridge_nn q12 q11 true q147 q146) :); have q149 := (@Iff.mp (Tropic.Good Mist.kit true true q10) (Tropic.Good Mist.kit true true q9) (Mist.Rule.eq_sign _ _ true hr) (Mist.Rule.bridge_nn q10 q14 true q97 q148) :);
         have q150 := (Iff.mp q79 (Mist.Rule.bridge_nn q8 q9 true q87 q149) :); have q151 := (Tropic.Step.prod_sign _ _ _ q4 rfl _ _ (Classical.byContradiction q78) q150 :); (Mist.Rule.bridge_pn q5 q6 false q56 (chord_nonneg X w x y)
         (Iff.mpr q57 q151) :) :); have q154 := (Tropic.Step.prod_nz Mist.kit q2 q6 q11 rfl q72 q153 :); have q155 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6))
         (Real.log q11)) false (Mist.Rule.log_mul _ _ _ rfl q154) :); have q156 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@Tropic.spot_intro _ q17 14 _ 43 rfl rfl) q155 :); have q161 := (fun (q157 : Tropic.Good Mist.kit true true q12) =>
         have q158 := (Mist.Rule.bridge_nn q8 q9 true q87 (@Iff.mp _ _ (Mist.Rule.eq_sign _ _ true hr) (@Mist.Rule.bridge_nn q10 q14 _ q97 (@Mist.Rule.bridge_nn q14 q12 _ q145 q157))) :); have q159 := (Tropic.Step.prod_sign _ _ _ q4 rfl _ _
         (Classical.byContradiction q78) (Iff.mp q79 q158) :); (Mist.Rule.bridge_pn q5 q6 false q56 (chord_nonneg X w x y) (Iff.mpr q57 q159) :) :); have q162 := (Tropic.Lin.ofGood _ _ true q7 true _ _ q40
         (Mist.Rule.bridge_lr q12 q11 false q147 q161) :); have q163 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 14)) q156 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 16))) q162 :); have q164 := (Mist.Rule.bridge_eq _ _
         (Classical.byContradiction q144) :); have q165 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q12)) true q164 :); have q167 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 43 18))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q44 q165) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 20))) q166 :); have q168 := (Tropic.Lin.plus _ _ _ _ _ q94 _ (Tropic.Lin.plus _ _ _ _ _ q163 _ q167) :);
         have q176 := (fun (q169 : Tropic.Good Mist.kit true true q6) => have q170 := (Tropic.Step.prod_sign _ _ _ q11 rfl _ _ (Classical.byContradiction q78) q169 :); have q171 := (Mist.Rule.bridge_nn q14 q12 true q145
         (Mist.Rule.bridge_nn q12 q11 true q147 q170) :); have q172 := (@Iff.mp (Tropic.Good Mist.kit true true q10) (Tropic.Good Mist.kit true true q9) (Mist.Rule.eq_sign _ _ true hr) (Mist.Rule.bridge_nn q10 q14 true q97 q171) :);
         have q173 := (Iff.mp q79 (Mist.Rule.bridge_nn q8 q9 true q87 q172) :); have q174 := (Tropic.Step.prod_sign _ _ _ q4 rfl _ _ (Classical.byContradiction q78) q173 :); (Mist.Rule.bridge_pn q5 q6 false q56 (chord_nonneg X w x y)
         (Iff.mpr q57 q174) :) :); (Tropic.Lin.finish Mist.kit q17 true q7 true (Tropic.Pack.spot (Nat.pow 43 7)) (@Tropic.spot_intro _ _ 7 _ 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.spot (Nat.pow 43 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2)))))
                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2)))) (Tropic.Pack.swap
                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 5)) (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot (Nat.pow 43 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 9)) (Tropic.Pack.spot (Nat.pow 43 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                      (Nat.pow 43 10)) (Tropic.Pack.spot (Nat.pow 43 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 12))
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.spot (Nat.pow 43 8))) (Tropic.Pack.swap
                                      (Tropic.Pack.spot (Nat.pow 43 13)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.spot (Nat.pow 43 15))) (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 43 13))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 16)) (Tropic.Pack.spot (Nat.pow 43 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 17))))
                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 18)) (Tropic.Pack.spot (Nat.pow 43 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 19)))) (Tropic.Pack.plus
                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 20)) (Tropic.Pack.spot (Nat.pow 43 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 43 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 16))))
                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 20)))))) q168 0 (@Tropic.checked _ q17 _ 43 rfl rfl)
                                      (Mist.Rule.bridge_s q5 q6 false q56 q176) :)
       exact Classical.byContradiction q178)
    have h' : X.chord w x y < (b w * c w)⁻¹ := by (set_option backward.isDefEq.respectTransparency false in
                                                   rename_i qi1
                                                   let q2 := chord X w x y
                                                   let q3 := b.toFun w
                                                   let q4 := c.toFun w
                                                   let q5 := Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)
                                                   let q6 := Tropic.Op.mul Mist.kit q3 q4
                                                   let q7 := Tropic.Op.sub Mist.kit q5 (Real.log q6)
                                                   let q8 := Tropic.Op.inv Mist.kit q6
                                                   let q9 := Real.log q8
                                                   let q10 := Real.log q2
                                                   have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                   let q12 := Slack.arch 2 * c
                                                   let q13 := q12 * b
                                                   let q14 := (q13 * k).toFun w
                                                   let q15 := Tropic.Op.inv Mist.kit q14
                                                   let q16 := Real.log q15
                                                   let q17 := Tropic.Op.sub Mist.kit q16 q10
                                                   let q18 := q13.toFun w
                                                   let q19 := Real.log q18
                                                   let q20 := k.toFun w
                                                   let q21 := Real.log q20
                                                   let q22 := Tropic.Op.add Mist.kit q19 q21
                                                   let q23 := Tropic.Op.mul Mist.kit q18 q20
                                                   let q24 := Tropic.Op.sub Mist.kit q22 (Real.log q23)
                                                   let q25 := q12.toFun w
                                                   let q26 := Tropic.Op.mul Mist.kit q25 q3
                                                   let q27 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q25) (Real.log q3)) (Real.log q26)
                                                   let q28 := Tropic.Step.one Mist.kit
                                                   let q29 := (Slack.arch 2).toFun w
                                                   let q30 := Real.log q29
                                                   let q31 := Tropic.Op.mul Mist.kit q29 q4
                                                   let q32 := Real.log q31
                                                   let q33 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q30 (Real.log q4)) q32
                                                   let q34 : (Tropic.Basis Mist.kit) := { base := 59, env := Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3)
                                                                                            (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => q5)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => q7) fun h => Real.log q6)
                                                                                            (Tropic.fork Mist.kit 5 (fun h => q9) fun h => Tropic.Step.zero Mist.kit))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h =>
                                                                                            Tropic.Op.sub Mist.kit q9 q10) (Tropic.fork Mist.kit 8 (fun h => q10) fun h => q16)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                                                            Real.log q14) fun h => q17) (Tropic.fork Mist.kit 12 (fun h => q19) fun h => q21)))) (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 16
                                                     (Tropic.fork Mist.kit 14 (fun h => q22) (Tropic.fork Mist.kit 15 (fun h => q24) fun h => Real.log q23)) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 17 (fun h => Real.log q25) fun h =>
                                                     Tropic.Op.add Mist.kit (Real.log q25) (Real.log q3)) (Tropic.fork Mist.kit 19 (fun h => q27) fun h => Real.log q26))) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 21 (fun h =>
                                                     Tropic.Op.sub Mist.kit (Real.log q28) q21) (Tropic.fork Mist.kit 22 (fun h => Real.log q28) fun h => q30)) (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h =>
                                                     Tropic.Op.add Mist.kit q30 (Real.log q4)) fun h => q33) (Tropic.fork Mist.kit 26 (fun h => q32) fun h => Tropic.Op.sub Mist.kit (Real.log q28) q30)))) }
                                                   have q35 := Tropic.spot_intro Mist.kit q34 0 (Real.log q3) 59 rfl rfl
                                                   have q36 := Tropic.spot_intro Mist.kit q34 1 (Real.log q4) 59 rfl rfl
                                                   have q37 := Tropic.Lin.radd _ _ _ _ q35 _ _ q36 _ _ (Tropic.spot_intro Mist.kit q34 2 q5 59 rfl rfl) (@Eq.refl ℝ q5)
                                                   have q38 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q34 q7 _ (@Tropic.spot_intro _ q34 3 q7 59 rfl rfl) _ _ (@Tropic.spot_intro _ q34 4 _ 59 rfl rfl) q5 _
                                                     (Tropic.spot_intro Mist.kit q34 2 q5 59 rfl rfl) (@Tropic.Op.subRow _ q5 _))
                                                   have q39 := Tropic.spot_intro Mist.kit q34 6 (Tropic.Step.zero Mist.kit) 59 rfl rfl
                                                   have q40 := Tropic.spot_intro Mist.kit q34 4 (Real.log q6) 59 rfl rfl
                                                   have q41 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q34 5 q9 59 rfl rfl) _ _ q40 _ _ q39 (Mist.Rule.log_inv q6)
                                                   have q42 := Tropic.spot_intro Mist.kit q34 7 (Tropic.Op.sub Mist.kit q9 q10) 59 rfl rfl
                                                   have q43 := Tropic.Lin.radd _ _ _ _ q42 _ _ (Tropic.spot_intro Mist.kit q34 8 q10 59 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q34 5 q9 59 rfl rfl) (Tropic.Op.subRow Mist.kit q9 q10)
                                                   have q44 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q37 _ q38) _ (Tropic.Lin.rzPlus _ _ _ q41 _ q43)
                                                   have q45 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q34 q16 _ (@Tropic.spot_intro _ q34 9 q16 59 rfl rfl) _ _ (@Tropic.spot_intro _ q34 10 _ 59 rfl rfl) _ _ q39 (@Mist.Rule.log_inv q14))
                                                   have q46 := Tropic.Lin.radd Mist.kit q34 q17 (Tropic.Pack.spot (Nat.pow 59 11)) (Tropic.spot_intro Mist.kit q34 11 q17 59 rfl rfl) q10 (Tropic.Pack.spot (Nat.pow 59 8))
                                                     (Tropic.spot_intro Mist.kit q34 8 q10 59 rfl rfl) q16 (Tropic.Pack.spot (Nat.pow 59 9)) (Tropic.spot_intro Mist.kit q34 9 q16 59 rfl rfl) (Tropic.Op.subRow Mist.kit q16 q10)
                                                   have q47 := Tropic.Lin.rzNeg Mist.kit q34 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 11)) (Tropic.Pack.spot (Nat.pow 59 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 59 9)))) q46
                                                   have q48 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q34 12 q19 59 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q34 13 q21 59 rfl rfl) _ _
                                                     (Tropic.spot_intro Mist.kit q34 14 q22 59 rfl rfl) (@Eq.refl ℝ q22)
                                                   have q49 := Tropic.Lin.rzNeg Mist.kit q34 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 12)) (Tropic.Pack.spot (Nat.pow 59 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 59 14)))) q48
                                                   have q50 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q34 15 q24 59 rfl rfl) _ _ (@Tropic.spot_intro _ q34 16 _ 59 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q34 14 q22 59 rfl rfl)
                                                     (@Tropic.Op.subRow _ q22 _)
                                                   have q51 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q45 _ q47) _ (Tropic.Lin.rzPlus _ _ _ q49 _ q50)
                                                   have q52 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req _ q34 _ _ (@Tropic.spot_intro _ q34 10 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q34 16 _ 59 rfl rfl) (@Mist.Rule.eq_log q14 q23
                                                     (@Slack.mul_apply q13 k w))) _ (@Tropic.Lin.rzNeg _ q34 _ (@Tropic.Lin.radd _ q34 _ _ (@Tropic.spot_intro _ q34 17 _ 59 rfl rfl) _ _ q35 _ _
                                                     (@Tropic.spot_intro _ q34 18 _ 59 rfl rfl) rfl))
                                                   have q53 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q34 q27 _ (@Tropic.spot_intro _ q34 19 q27 59 rfl rfl) _ _ (@Tropic.spot_intro _ q34 20 _ 59 rfl rfl) _ _
                                                     (@Tropic.spot_intro _ q34 18 _ 59 rfl rfl) (@Tropic.Op.subRow _ _ _)) _ (@Tropic.Lin.req _ q34 q19 _ (Tropic.spot_intro Mist.kit q34 12 q19 59 rfl rfl) _ _
                                                     (@Tropic.spot_intro _ q34 20 _ 59 rfl rfl) (@Mist.Rule.eq_log q18 q26 (@Slack.mul_apply q12 b w)))
                                                   have q54 := Tropic.spot_intro Mist.kit q34 22 (Real.log q28) 59 rfl rfl
                                                   have q55 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q34 21 _ 59 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q34 13 q21 59 rfl rfl) _ _ q54 (Tropic.Op.subRow Mist.kit (Real.log q28) q21)
                                                   have q56 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q34 q30 _ (@Tropic.spot_intro _ q34 23 q30 59 rfl rfl) _ _ q36 _ _ (@Tropic.spot_intro _ q34 24 _ 59 rfl rfl) rfl)
                                                   have q57 := Mist.Rule.eq_log _ _ (Slack.mul_apply (Slack.arch 2) c w)
                                                   have q58 := Tropic.spot_intro Mist.kit q34 17 (Real.log q25) 59 rfl rfl
                                                   have q59 := Tropic.Lin.req _ _ _ _ q58 _ _ (Tropic.spot_intro Mist.kit q34 26 q32 59 rfl rfl) q57
                                                   have q60 := Tropic.spot_intro Mist.kit q34 27 (Tropic.Op.sub Mist.kit (Real.log q28) q30) 59 rfl rfl
                                                   have q61 := Tropic.Lin.radd _ _ _ _ q60 _ _ (Tropic.spot_intro Mist.kit q34 23 q30 59 rfl rfl) _ _ q54 (Tropic.Op.subRow Mist.kit (Real.log q28) q30)
                                                   have q62 := Tropic.spot_intro Mist.kit q34 24 (Tropic.Op.add Mist.kit q30 (Real.log q4)) 59 rfl rfl
                                                   have q63 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q30 (Real.log q4)) q32
                                                   have q64 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q34 25 q33 59 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q34 26 q32 59 rfl rfl) _ _ q62 q63
                                                   have q65 := Tropic.Lin.rzPlus _ _ _ q64 _ (Tropic.Lin.rzPlus _ _ _ q59 _ q61)
                                                   have q66 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q55 _ q56) _ q65
                                                   have q67 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q52 _ q53) _ q66
                                                   have q68 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q44 _ q51) _ q67
                                                   have q72 := fun (q70 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q15 q2)) => Iff.mp (Tropic.Op.ltNot Mist.kit q2 q15) h (@Iff.mpr _ _ (@Tropic.Op.leSub _ q15 q2) q70)
                                                   have q73 := Tropic.Step.inv_good Mist.kit q14 q15 rfl true true
                                                   have q74 := Mist.Rule.eq_sign _ _ true (Slack.mul_apply q13 k w)
                                                   have q75 := Mist.Rule.eq_sign _ _ true (Slack.mul_apply q12 b w)
                                                   have q77 := Mist.Rule.eq_sign _ q28 false (@World.loss_ultra _ qi1 2)
                                                   let q79 := World.loss w 2
                                                   have q80 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q79)) (Tropic.Op.leSub Mist.kit q2 q79) (chord_le X w x y)
                                                   have q82 := fun (q78 : ¬Tropic.Good Mist.kit true false q79) => Mist.Rule.bridge_np q2 q79 true q80 q78 (chord_nonneg X w x y)
                                                   have q83 := @Iff.mp (Tropic.Good Mist.kit true false q79) (Tropic.Good Mist.kit true false q28) q77 (Classical.byContradiction q82)
                                                   have q85 := fun (q76 : ¬Tropic.Good Mist.kit true false q25) => Mist.Rule.bridge_np q28 q25 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q28 q25) (@Slack.one_le q12 w)) q76 q83
                                                   have q90 := fun (q88 : ¬Tropic.Good Mist.kit true false q20) => Mist.Rule.bridge_np q28 q20 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q28 q20) (@Slack.one_le k w)) q88 q83
                                                   have q94 := fun (q69 : Tropic.Good Mist.kit false false q3) => have q86 := (Tropic.Step.prod_sign _ _ _ q26 rfl _ _ (Classical.byContradiction q85)
                                                     (Tropic.Step.of_zero Mist.kit q3 true q69) :); have q87 := (@Iff.mpr (Tropic.Good Mist.kit true true q18) (Tropic.Good Mist.kit true true q26) q75 q86 :);
                                                     have q91 := (Tropic.Step.prod_sign _ _ _ q23 rfl _ _ q87 (Classical.byContradiction q90) :); have q92 := (@Iff.mpr (Tropic.Good Mist.kit true true q14)
                                                     (Tropic.Good Mist.kit true true q23) q74 q91 :); (Mist.Rule.bridge_pn q15 q2 false q72 (chord_nonneg X w x y) (Iff.mpr q73 q92) :)
                                                   have q96 := Mist.Rule.eq_sign _ _ true (Slack.mul_apply (Slack.arch 2) c w)
                                                   have q99 := fun (q97 : ¬Tropic.Good Mist.kit true false q29) => Mist.Rule.bridge_np q28 q29 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q28 q29) (@Slack.one_le _ w)) q97 q83
                                                   have q104 := fun (q102 : ¬Tropic.Good Mist.kit true false q3) => Mist.Rule.bridge_np q28 q3 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q28 q3) (@Slack.one_le b w)) q102 q83
                                                   have q110 := fun (q95 : Tropic.Good Mist.kit false false q4) => have q100 := (Tropic.Step.prod_sign _ _ _ q31 rfl _ _ (Classical.byContradiction q99)
                                                     (Tropic.Step.of_zero Mist.kit q4 true q95) :); have q101 := (@Iff.mpr (Tropic.Good Mist.kit true true q25) (Tropic.Good Mist.kit true true q31) q96 q100 :);
                                                     have q105 := (Tropic.Step.prod_sign _ _ _ q26 rfl _ _ q101 (Classical.byContradiction q104) :); have q106 := (@Iff.mpr (Tropic.Good Mist.kit true true q18)
                                                     (Tropic.Good Mist.kit true true q26) q75 q105 :); have q107 := (Tropic.Step.prod_sign _ _ _ q23 rfl _ _ q106 (Classical.byContradiction q90) :); have q108 := (@Iff.mpr
                                                     (Tropic.Good Mist.kit true true q14) (Tropic.Good Mist.kit true true q23) q74 q107 :); (Mist.Rule.bridge_pn q15 q2 false q72 (chord_nonneg X w x y) (Iff.mpr q73 q108) :)
                                                   have q111 := Tropic.Step.prod_nz Mist.kit q3 q4 q6 rfl q94 q110
                                                   have q112 := Tropic.Step.of_zero Mist.kit q7 false (Mist.Rule.log_mul _ _ _ rfl q111)
                                                   have q113 := Tropic.Lin.ofGood Mist.kit q34 true q17 false q7 (Tropic.Pack.spot (Nat.pow 59 3)) (Tropic.spot_intro Mist.kit q34 3 q7 59 rfl rfl) q112
                                                   have q114 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q68) (Tropic.Pack.spot (Nat.pow 59 3)) q113
                                                   have q120 := Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q8) false false
                                                   have q121 := Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q8) true false
                                                   have q124 := fun (q122 : ¬Tropic.Good Mist.kit true false q4) => Mist.Rule.bridge_np q28 q4 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q28 q4) (@Slack.one_le c w)) q122 q83
                                                   have q125 := Tropic.Step.prod_sign _ _ _ q6 rfl _ _ (Classical.byContradiction q104) (Classical.byContradiction q124)
                                                   have q128 := fun (q119 : Tropic.Good Mist.kit true true q8) => have q126 := (Tropic.Step.sign_zero _ _ (Iff.mpr q121 q125) q119 :);
                                                     (Tropic.Step.prod_nz Mist.kit q3 q4 q6 (@Eq.refl ℝ q6) q94 q110 (Iff.mp q120 q126) :)
                                                   have q130 := Tropic.Step.of_zero Mist.kit (Real.log q28) false Real.log_one
                                                   have q131 := Tropic.Lin.times Mist.kit q34 true q17 (Tropic.Pack.spot (Nat.pow 59 22)) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q54 q130) 2
                                                   have q137 := fun (q133 : Tropic.Good Mist.kit false false q18) => have q134 := (Tropic.Step.prod_sign _ _ _ q23 rfl _ _ (Tropic.Step.of_zero Mist.kit q18 true q133)
                                                     (Classical.byContradiction q90) :); have q135 := (@Iff.mpr (Tropic.Good Mist.kit true true q14) (Tropic.Good Mist.kit true true q23) q74 q134 :);
                                                     (Mist.Rule.bridge_pn q15 q2 false q72 (chord_nonneg X w x y) (Iff.mpr q73 q135) :)
                                                   have q141 := fun (q139 : ¬Tropic.Good Mist.kit true false q18) => Mist.Rule.bridge_np q28 q18 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q28 q18) (@Slack.one_le q13 w)) q139 q83
                                                   have q145 := fun (q138 : Tropic.Good Mist.kit false false q20) => have q142 := (Tropic.Step.prod_sign _ _ _ q23 rfl _ _ (Classical.byContradiction q141)
                                                     (Tropic.Step.of_zero Mist.kit q20 true q138) :); have q143 := (@Iff.mpr (Tropic.Good Mist.kit true true q14) (Tropic.Good Mist.kit true true q23) q74 q142 :);
                                                     (Mist.Rule.bridge_pn q15 q2 false q72 (chord_nonneg X w x y) (Iff.mpr q73 q143) :)
                                                   have q146 := Tropic.Step.prod_nz Mist.kit q18 q20 q23 rfl q137 q145
                                                   have q147 := Tropic.Step.of_zero Mist.kit q24 true (Mist.Rule.log_mul _ _ _ rfl q146)
                                                   have q148 := Tropic.Lin.ofGood Mist.kit q34 true q17 true q24 (Tropic.Pack.spot (Nat.pow 59 15)) (Tropic.spot_intro Mist.kit q34 15 q24 59 rfl rfl) q147
                                                   have q155 := fun (q149 : Tropic.Good Mist.kit false false q25) => have q150 := (Tropic.Step.prod_sign _ _ _ q26 rfl _ _ (Tropic.Step.of_zero Mist.kit q25 true q149)
                                                     (Classical.byContradiction q104) :); have q151 := (@Iff.mpr (Tropic.Good Mist.kit true true q18) (Tropic.Good Mist.kit true true q26) q75 q150 :);
                                                     have q152 := (Tropic.Step.prod_sign _ _ _ q23 (@Eq.refl ℝ q23) _ _ q151 (Classical.byContradiction q90) :); have q153 := (@Iff.mpr (Tropic.Good Mist.kit true true q14)
                                                     (Tropic.Good Mist.kit true true q23) q74 q152 :); (Mist.Rule.bridge_pn q15 q2 false q72 (chord_nonneg X w x y) (Iff.mpr q73 q153) :)
                                                   have q156 := Tropic.Step.prod_nz Mist.kit q25 q3 q26 rfl q155 q94
                                                   have q157 := Tropic.Step.of_zero Mist.kit q27 true (Mist.Rule.log_mul _ _ _ rfl q156)
                                                   have q158 := Tropic.Lin.ofGood Mist.kit q34 true q17 true q27 (Tropic.Pack.spot (Nat.pow 59 19)) (Tropic.spot_intro Mist.kit q34 19 q27 59 rfl rfl) q157
                                                   have q159 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 15))) q148 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 19))) q158
                                                   have q166 := Tropic.spot_intro Mist.kit q34 21 (Tropic.Op.sub Mist.kit (Real.log q28) q21) 59 rfl rfl
                                                   have q176 := fun (q168 : Tropic.Good Mist.kit false false q29) => have q169 := (Tropic.Step.prod_sign _ _ _ q31 rfl _ _ (Tropic.Step.of_zero Mist.kit q29 true q168)
                                                     (Classical.byContradiction q124) :); have q170 := (@Iff.mpr (Tropic.Good Mist.kit true true q25) (Tropic.Good Mist.kit true true q31) q96 q169 :);
                                                     have q171 := (Tropic.Step.prod_sign _ _ _ q26 (@Eq.refl ℝ q26) _ _ q170 (Classical.byContradiction q104) :); have q172 := (@Iff.mpr (Tropic.Good Mist.kit true true q18)
                                                     (Tropic.Good Mist.kit true true q26) q75 q171 :); have q173 := (Tropic.Step.prod_sign _ _ _ q23 rfl _ _ q172 (Classical.byContradiction q90) :); have q174 := (@Iff.mpr
                                                     (Tropic.Good Mist.kit true true q14) (Tropic.Good Mist.kit true true q23) q74 q173 :); (Mist.Rule.bridge_pn q15 q2 false q72 (chord_nonneg X w x y) (Iff.mpr q73 q174) :)
                                                   have q177 := Tropic.Step.prod_nz Mist.kit q29 q4 q31 rfl q176 q110
                                                   have q178 := Tropic.Step.of_zero Mist.kit q33 true (Mist.Rule.log_mul _ _ _ rfl q177)
                                                   have q179 := Tropic.Lin.ofGood Mist.kit q34 true q17 true q33 (Tropic.Pack.spot (Nat.pow 59 25)) (Tropic.spot_intro Mist.kit q34 25 q33 59 rfl rfl) q178
                                                   have q189 := fun (q1 : ¬q2 < (q3 * q4)⁻¹) => have q117 := (fun (q115 : ¬Tropic.Op.le Mist.kit q8 q2) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot _ q2 q8) q115) :); have q118 := (@Iff.mp _
                                                     (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 q2)) (Tropic.Op.leSub Mist.kit q8 q2) (Classical.byContradiction q117) :);
                                                     have q129 := (Tropic.Lin.ofGood _ _ true q17 true _ _ q42 (Mist.Rule.bridge_lr q8 q2 false q118 q128) :); have q132 := (Tropic.Lin.plus Mist.kit q34 true q17 (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 59 7))) q129 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 59 22)) 2) q131 :); have q164 := (fun (q160 : Tropic.Good Mist.kit true true q28) =>
                                                     have q161 := (Mist.Rule.bridge_nn q2 q79 true q80 (@Iff.mpr _ _ (@Mist.Rule.eq_sign q79 q28 _ (@World.loss_ultra _ qi1 2)) q160) :); have q162 := (Tropic.Step.sign_zero _ _
                                                     (Iff.mpr q121 q125) (Mist.Rule.bridge_nn q8 q2 true q118 q161) :); (Tropic.Step.prod_nz Mist.kit q3 q4 q6 (@Eq.refl ℝ q6) q94 q110 (Iff.mp q120 q162) :) :);
                                                     have q165 := (Mist.Rule.bridge_lr q28 q20 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q28 q20) (@Slack.one_le k w)) q164 :); have q167 := (Tropic.Lin.ofGood _ _ true q17 true _ _ q166 q165 :);
                                                     have q180 := (Mist.Rule.bridge_lr q28 q29 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q28 q29) (@Slack.one_le _ w)) q164 :); have q181 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 59 25))) q179 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 27))) (Tropic.Lin.ofGood _ _ true q17 true _ _ q60 q180) :); have q182 := (Tropic.Lin.plus _ _ _ _
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 21))) q167 _ q181 :); have q183 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q114 _ q132) _
                                                     (Tropic.Lin.plus _ _ _ _ _ q159 _ q182) :); have q187 := (fun (q184 : Tropic.Good Mist.kit true true q2) => have q185 := (Tropic.Step.sign_zero _ _ (Iff.mpr q121 q125)
                                                     (Mist.Rule.bridge_nn q8 q2 true q118 q184) :); (Tropic.Step.prod_nz Mist.kit q3 q4 q6 (@Eq.refl ℝ q6) q94 q110 (Iff.mp q120 q185) :) :);
                                                     (Tropic.Lin.finish Mist.kit q34 true q17 true (Tropic.Pack.spot (Nat.pow 59 11)) (@Tropic.spot_intro _ _ 11 _ 59 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 0)) (Tropic.Pack.spot (Nat.pow 59 1)))
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 3)) (Tropic.Pack.spot (Nat.pow 59 4)))
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 5)) (Tropic.Pack.spot (Nat.pow 59 4)))
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 7)) (Tropic.Pack.spot (Nat.pow 59 8))) (Tropic.Pack.swap
                                                        (Tropic.Pack.spot (Nat.pow 59 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 9)) (Tropic.Pack.spot
                                                        (Nat.pow 59 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 11)) (Tropic.Pack.spot
                                                        (Nat.pow 59 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 12))
                                                        (Tropic.Pack.spot (Nat.pow 59 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 15)) (Tropic.Pack.spot
                                                        (Nat.pow 59 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 14))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 10))
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 16)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 17)) (Tropic.Pack.spot (Nat.pow 59 0)))
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 18)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 19)) (Tropic.Pack.spot (Nat.pow 59 20)))
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 18)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 20)))))) (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 21)) (Tropic.Pack.spot (Nat.pow 59 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 22))))
                                                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 23)) (Tropic.Pack.spot (Nat.pow 59 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 24))))))
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 25)) (Tropic.Pack.spot (Nat.pow 59 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 24))))
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 26)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                        (Nat.pow 59 27)) (Tropic.Pack.spot (Nat.pow 59 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 22))))))))) (Tropic.Pack.spot (Nat.pow 59 3))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                        (Tropic.Pack.spot (Nat.pow 59 7))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 59 22)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 15)))
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 19)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 21))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 59 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 27))))))) q183 0 (@Tropic.checked _ q34 _ 59 rfl rfl) (Mist.Rule.bridge_s q15 q2 false q72 q187) :)
                                                   exact Classical.byContradiction q189)
    exact le_antisymm (aux x y h') (aux y x (by rwa [X.chord_comm]))
  · intro i m
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := DFunLike.coe (World.v w) (MvPolynomial.coeff m (P i))
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q4 := Slack.arch 2 * c * b
     let q5 := (q4 * k).toFun w
     let q6 := Real.log q2
     let q7 := Real.log q5
     let q8 := Tropic.Op.sub Mist.kit q6 q7
     let q9 := (e i).toFun w
     let q10 := Real.log q9
     let q11 := k.toFun w
     let q12 := Real.log q11
     let q13 := q4.toFun w
     let q14 := Real.log q13
     let q15 := Tropic.Op.add Mist.kit q14 q12
     let q16 := Tropic.Op.mul Mist.kit q13 q11
     let q17 := Tropic.Op.sub Mist.kit q15 (Real.log q16)
     let q18 := Tropic.Step.one Mist.kit
     let q19 : (Tropic.Basis Mist.kit) := { base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q8) (Tropic.fork Mist.kit 1 (fun h => q7) fun h => q6)) (Tropic.fork Mist.kit 3 (fun h =>
                                              Tropic.Op.sub Mist.kit q6 q10) (Tropic.fork Mist.kit 4 (fun h => q10) fun h => Tropic.Op.sub Mist.kit q10 q12))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => q12)
       (Tropic.fork Mist.kit 7 (fun h => q14) fun h => q15)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => q17) fun h => Real.log q16) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q18) q14) fun h =>
       Real.log q18))) }
     have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q19 0 q8 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q19 1 q7 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q19 2 q6 27 rfl rfl) (Tropic.Op.subRow Mist.kit q6 q7)
     have q21 := Tropic.spot_intro Mist.kit q19 3 (Tropic.Op.sub Mist.kit q6 q10) 27 rfl rfl
     have q22 := Tropic.Lin.radd _ _ _ _ q21 _ _ (Tropic.spot_intro Mist.kit q19 4 q10 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q19 2 q6 27 rfl rfl) (Tropic.Op.subRow Mist.kit q6 q10)
     have q23 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q19 5 _ 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q19 6 q12 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q19 4 q10 27 rfl rfl) (Tropic.Op.subRow Mist.kit q10 q12)
     have q24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q20) _ (Tropic.Lin.rzPlus _ _ _ q22 _ q23)
     have q25 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q19 7 q14 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q19 6 q12 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q19 8 q15 27 rfl rfl) (@Eq.refl ℝ q15)
     have q26 := Tropic.Lin.rzNeg Mist.kit q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) q25
     have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q19 9 q17 27 rfl rfl) _ _ (@Tropic.spot_intro _ q19 10 _ 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q19 8 q15 27 rfl rfl) (@Tropic.Op.subRow _ q15 _)
     have q28 := Tropic.Lin.req _ _ _ _ (Tropic.spot_intro Mist.kit q19 1 q7 27 rfl rfl) _ _ (@Tropic.spot_intro _ q19 10 _ 27 rfl rfl) (Mist.Rule.eq_log _ _ (Slack.mul_apply q4 k w))
     have q29 := Tropic.spot_intro Mist.kit q19 12 (Real.log q18) 27 rfl rfl
     have q30 := Tropic.spot_intro Mist.kit q19 11 (Tropic.Op.sub Mist.kit (Real.log q18) q14) 27 rfl rfl
     have q31 := Tropic.Lin.radd _ _ _ _ q30 _ _ (Tropic.spot_intro Mist.kit q19 7 q14 27 rfl rfl) _ _ q29 (Tropic.Op.subRow Mist.kit (Real.log q18) q14)
     have q32 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q26 _ q27) _ (Tropic.Lin.rzPlus _ _ _ q28 _ q31)
     have q33 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q32)
     have q34 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q9)) (Tropic.Op.leSub Mist.kit q2 q9) (he i w m)
     let q36 := Tropic.Op.sub Mist.kit q2 q5
     have q40 := @Iff.mp (1 ≤ q5) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q18 q5)) (Tropic.Op.leSub Mist.kit q18 q5) (@Slack.one_le _ w)
     have q42 := fun (q39 : Tropic.Good Mist.kit true true q5) => Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q18 q5 true q40 q39)
     have q45 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q9 q11)) (Tropic.Op.leSub Mist.kit q9 q11) (hk i w)
     have q49 := Tropic.spot_intro Mist.kit q19 5 (Tropic.Op.sub Mist.kit q10 q12) 27 rfl rfl
     have q52 := Tropic.Step.of_zero Mist.kit (Real.log q18) false Real.log_one
     have q54 := Mist.Rule.eq_sign _ _ true (Slack.mul_apply q4 k w)
     have q58 := fun (q56 : ¬Tropic.Good Mist.kit true false q9) => Mist.Rule.bridge_np q2 q9 true q34 q56 (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
     have q60 := fun (q55 : ¬Tropic.Good Mist.kit true false q11) => Mist.Rule.bridge_np q9 q11 true q45 q55 (Classical.byContradiction q58)
     have q64 := fun (q53 : Tropic.Good Mist.kit false false q13) => have q61 := (Tropic.Step.prod_sign _ _ _ q16 rfl _ _ (Tropic.Step.of_zero Mist.kit q13 true q53) (Classical.byContradiction q60) :); have q62 := (@Iff.mpr
       (Tropic.Good Mist.kit true true q5) (Tropic.Good Mist.kit true true q16) q54 q61 :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q18 q5 true q40 q62) :)
     have q72 := @Iff.mp (1 ≤ q13) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q18 q13)) (Tropic.Op.leSub Mist.kit q18 q13) (Slack.one_le q4 w)
     have q73 := Mist.Rule.bridge_lr q18 q13 false q72 (Tropic.Step.pos_one Mist.kit)
     have q81 := fun (q1 : ¬q2 ≤ q5) => have q38 := (fun (q35 : ¬Tropic.Good Mist.kit true false q36) => have q37 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q36) (Tropic.Op.leSub Mist.kit q2 q5) (Tropic.Step.sign_cover _ _ q35) :);
       (q1 q37 :) :); have q43 := (Mist.Rule.bridge_np q2 q5 false (Classical.byContradiction q38) q42 :); have q44 := (Tropic.Lin.ofGood _ _ true q8 true _ _ q21 (Mist.Rule.bridge_lr q2 q9 false q34 q43) :); have q48 := (fun
       (q46 : Tropic.Good Mist.kit true true q9) => Mist.Rule.bridge_np q2 q5 false (Classical.byContradiction q38) q42 (Mist.Rule.bridge_nn q2 q9 true q34 q46) :); have q50 := (Tropic.Lin.ofGood _ _ true q8 true _ _ q49
       (Mist.Rule.bridge_lr q9 q11 false q45 q48) :); have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) q44 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) q50 :); have q68 := (fun
       (q65 : Tropic.Good Mist.kit false false q11) => have q66 := (Mist.Rule.bridge_nn q9 q11 true q45 (Tropic.Step.of_zero Mist.kit q11 true q65) :); (Mist.Rule.bridge_np q2 q5 false (Classical.byContradiction q38) q42
       (Mist.Rule.bridge_nn q2 q9 true q34 q66) :) :); have q69 := (Tropic.Step.prod_nz Mist.kit q13 q11 q16 rfl q64 q68 :); have q70 := (Tropic.Step.of_zero Mist.kit q17 true (Mist.Rule.log_mul _ _ _ rfl q69) :);
       have q71 := (Tropic.Lin.ofGood Mist.kit q19 true q8 true q17 (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.spot_intro Mist.kit q19 9 q17 27 rfl rfl) q70 :); have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 27 9))) q71 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Lin.ofGood _ _ true q8 true _ _ q30 q73) :); have q75 := (Tropic.Lin.plus Mist.kit q19 true q8 (Tropic.Pack.spot (Nat.pow 27 12))
       (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q29 q52) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))) q74 :); have q76 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.plus _ _ _ _ _ q33 _ q51) _ q75 :); have q79 := (fun (q77 : Tropic.Good Mist.kit true true q36) => q1 (@Iff.mpr _ _ (Tropic.Op.leSub Mist.kit q2 q5) q77) :);
       (Tropic.Lin.finish Mist.kit q19 true q8 true (Tropic.Pack.spot (Nat.pow 27 0)) (@Tropic.spot_intro _ _ 0 _ 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3))
          (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 27 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 27 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 27 12))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.plus
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))))) q76 0 (@Tropic.checked _ q19 _ 27 rfl rfl) (Mist.Rule.bridge_s q2 q5 false q79 q42) :)
     exact Classical.byContradiction q81)

end PV
end SAV
