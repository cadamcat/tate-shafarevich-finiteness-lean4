-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaAV.Metric.Size
public import OAI.NumberTheory.ShaAV.PV.Coord

/-!
# Chordal estimates

We give the basic Plücker inequalities for the sup-norm chord. In
particular it's ultrametric at nonarchimedean places. Elsewhere we use
a crude max-type triangle inequality instead of needing a metric.
-/

public section
noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.RankCircuits.EC.World

variable (w : World) {ι : Type*} (x y z : ι → ℂ)

lemma wedge_comm : w.wedge x y = w.wedge y x := by
  apply w.sup_congr
  intro p
  rw [← w.v.map_neg]
  congr 1
  ring

@[simp] lemma wedge_self : w.wedge x x = 0 := by
  simp only [wedge, mul_comm, sub_self]
  exact w.sup_zero

variable [Finite ι]

lemma wedge_nonneg : 0 ≤ w.wedge x y :=
  w.sup_nonneg _

lemma le_wedge (i j : ι) : w.v (x i * y j - x j * y i) ≤ w.wedge x y :=
  w.le_sup (fun p : ι × ι => x p.1 * y p.2 - x p.2 * y p.1) (i,j)

lemma wedge_eq_zero :
    w.wedge x y = 0 ↔ ∀ i j, x i * y j = x j * y i := by
  simp [wedge, funext_iff, sub_eq_zero]

@[simp] lemma wedge_smul_left (a : ℂ) :
    w.wedge (a • x) y = w.v a * w.wedge x y := by
  unfold wedge
  rw [← sup_smul]
  congr 1
  funext p
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

@[simp] lemma wedge_smul_right (a : ℂ) :
    w.wedge x (a • y) = w.v a * w.wedge x y := by
  rw [wedge_comm, wedge_smul_left, wedge_comm]

lemma wedge_le : w.wedge x y ≤ w.loss 2 * w.sup x * w.sup y := by
  refine w.sup_le (by (set_option backward.isDefEq.respectTransparency false in
                       rename_i qi1
                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                       let q3 := loss w 2
                       have q5 := Tropic.Op.eqSub Mist.kit q3 (Tropic.Step.one Mist.kit)
                       have q10 := fun (q8 : ¬Tropic.Good Mist.kit true false (Mist.Rule.nat 2)) => Mist.Rule.pos_nat _ (Tropic.Step.sign_cover _ _ q8)
                       have q22 := fun (q1 : ¬0 ≤ q3 * sup w x * sup w y) => have q14 := (fun (q6 : q3 = 2 ∧ ¬Mist.Ultra (v w)) => have q7 := (@Iff.mp (q3 = 2) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 (Mist.Rule.nat 2)))
                         (Tropic.Op.eqSub Mist.kit q3 (Mist.Rule.nat 2)) (And.left q6) :); have q11 := (Mist.Rule.bridge_nn q3 (Mist.Rule.nat 2) false (Tropic.Step.of_zero _ _ false q7) (Classical.byContradiction q10) :);
                         have q12 := (Tropic.Step.prod_sign Mist.kit q3 (sup w x) (Tropic.Op.mul Mist.kit q3 (sup w x)) rfl false false q11 (@sup_nonneg w _ qi1 x) :); have q13 := (Tropic.Step.prod_sign _ _ _ _ rfl false false q12
                         (@sup_nonneg w _ qi1 y) :); (q1 q13 :) :); have q15 := (And.left (Tropic.Op.orElim _ _ (loss_cases w 2) q14) :); have q16 := (@Iff.mp (q3 = 1) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3
                         (Tropic.Step.one Mist.kit))) q5 q15 :); have q20 := (fun (q4 : Tropic.Good Mist.kit true false (Tropic.Step.one Mist.kit)) => have q17 := (Mist.Rule.bridge_nn q3 (Tropic.Step.one Mist.kit) false
                         (Tropic.Step.of_zero _ _ false q16) q4 :); have q18 := (Tropic.Step.prod_sign Mist.kit q3 (sup w x) (Tropic.Op.mul Mist.kit q3 (sup w x)) rfl false false q17 (@sup_nonneg w _ qi1 x) :);
                         have q19 := (Tropic.Step.prod_sign _ _ _ _ rfl false false q18 (@sup_nonneg w _ qi1 y) :); (q1 q19 :) :); (Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q20) :)
                       exact Classical.byContradiction q22)) ?_
  rintro ⟨i,j⟩
  refine (w.v_sub (x i * y j) (x j * y i)).trans ?_
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := loss w 2
   let q4 := DFunLike.coe (v w) (x i * y j)
   let q5 := DFunLike.coe (v w) (x j * y i)
   let q6 := sup w x
   let q7 := sup w y
   let q9 := Tropic.Op.sup Mist.kit q4 q5
   let q10 := Tropic.Op.mul Mist.kit q3 q9
   let q11 := Tropic.Op.mul Mist.kit q3 q6
   let q12 := Tropic.Op.mul Mist.kit q11 q7
   have q15 := Tropic.Op.eqSub Mist.kit q3 (Tropic.Step.one Mist.kit)
   have q20 := fun (q18 : ¬Tropic.Good Mist.kit true false (Mist.Rule.nat 2)) => Mist.Rule.pos_nat _ (Tropic.Step.sign_cover _ _ q18)
   let q25 := Real.log q9
   let q26 := Real.log q10
   let q27 := Real.log q11
   let q28 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q6)) q27
   let q29 := Real.log q12
   let q30 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q27 (Real.log q7)) q29
   let q31 := Tropic.Op.sub Mist.kit q26 q29
   let q32 := DFunLike.coe (v w) (x j)
   let q33 := DFunLike.coe (v w) (y i)
   let q34 := Tropic.Op.mul Mist.kit q32 q33
   let q35 := DFunLike.coe (v w) (x i)
   let q36 := DFunLike.coe (v w) (y j)
   let q37 := Tropic.Op.mul Mist.kit q35 q36
   let q38 : (Tropic.Basis Mist.kit) := { base := 47, env := Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit q25 (Real.log q5))
                                            fun h => Real.log q5) (Tropic.fork Mist.kit 2 (fun h => q25) fun h => Real.log q3)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q3) q25) fun h =>
                                            Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) q25) q26) (Tropic.fork Mist.kit 6 (fun h => q26) fun h => Real.log q6))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9
                                            (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q6)) fun h => q28) (Tropic.fork Mist.kit 10 (fun h => q27) fun h => Real.log q7)) (Tropic.fork Mist.kit 13
                                            (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.add Mist.kit q27 (Real.log q7)) fun h => q30) (Tropic.fork Mist.kit 14 (fun h => q29) fun h => q31)))) (Tropic.fork Mist.kit 23
     (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Real.log q32) (Real.log q6)) fun h => Real.log q32) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Real.log q33)
     (Real.log q7)) fun h => Real.log q33)) (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.add Mist.kit (Real.log q32) (Real.log q33)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q32)
     (Real.log q33)) (Real.log q34)) (Tropic.fork Mist.kit 22 (fun h => Real.log q34) fun h => Tropic.Op.sub Mist.kit q25 (Real.log q4)))) (Tropic.fork Mist.kit 27 (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => Real.log q4)
     fun h => Tropic.Op.sub Mist.kit (Real.log q35) (Real.log q6)) (Tropic.fork Mist.kit 26 (fun h => Real.log q35) fun h => Tropic.Op.sub Mist.kit (Real.log q36) (Real.log q7))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h =>
     Real.log q36) fun h => Tropic.Op.add Mist.kit (Real.log q35) (Real.log q36)) (Tropic.fork Mist.kit 30 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q35) (Real.log q36)) (Real.log q37)) fun h => Real.log q37)))) }
   have q39 := Tropic.spot_intro Mist.kit q38 3 (Real.log q3) 47 rfl rfl
   have q40 := Tropic.spot_intro Mist.kit q38 4 (Tropic.Op.add Mist.kit (Real.log q3) q25) 47 rfl rfl
   have q41 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log q3) q25)
   have q42 := Tropic.Lin.radd _ _ _ _ q39 _ _ (Tropic.spot_intro Mist.kit q38 2 q25 47 rfl rfl) _ _ q40 q41
   have q43 := Tropic.spot_intro Mist.kit q38 5 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) q25) q26) 47 rfl rfl
   have q44 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) q25) q26
   have q45 := Tropic.Lin.radd _ _ _ _ q43 _ _ (Tropic.spot_intro Mist.kit q38 6 q26 47 rfl rfl) _ _ q40 q44
   have q46 := Tropic.Lin.rzPlus _ _ _ q42 _ (Tropic.Lin.rzNeg _ _ _ q45)
   have q47 := Tropic.spot_intro Mist.kit q38 24 (Real.log q4) 47 rfl rfl
   have q48 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q38 23 _ 47 rfl rfl) _ _ q47 _ _ (Tropic.spot_intro Mist.kit q38 2 q25 47 rfl rfl) (Tropic.Op.subRow Mist.kit q25 (Real.log q4))
   have q49 := Tropic.spot_intro Mist.kit q38 8 (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q6)) 47 rfl rfl
   have q50 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q6)) q27
   have q51 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q38 9 q28 47 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q38 10 q27 47 rfl rfl) _ _ q49 q50
   have q52 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q38 q27 _ (Tropic.spot_intro Mist.kit q38 10 q27 47 rfl rfl) _ _ (@Tropic.spot_intro _ q38 11 _ 47 rfl rfl) _ _ (@Tropic.spot_intro _ q38 12 _ 47 rfl rfl) rfl)
   have q53 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q38 _ (@Tropic.Lin.radd _ q38 _ _ q39 _ _ (@Tropic.spot_intro _ q38 7 _ 47 rfl rfl) _ _ (@Tropic.spot_intro _ q38 8 _ 47 rfl rfl) rfl)) _ (Tropic.Lin.rzPlus _ _ _ q51 _ q52)
   have q54 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q48 _ q46) _ q53
   have q55 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q38 15 q31 47 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q38 14 q29 47 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q38 6 q26 47 rfl rfl) (Tropic.Op.subRow Mist.kit q26 q29)
   have q56 := Tropic.spot_intro Mist.kit q38 7 (Real.log q6) 47 rfl rfl
   have q57 := Tropic.spot_intro Mist.kit q38 26 (Real.log q35) 47 rfl rfl
   have q58 := Tropic.Op.subRow Mist.kit (Real.log q35) (Real.log q6)
   have q59 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q38 25 _ 47 rfl rfl) _ _ q56 _ _ q57 q58
   have q60 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q55) _ q59
   have q61 := Tropic.spot_intro Mist.kit q38 12 (Tropic.Op.add Mist.kit q27 (Real.log q7)) 47 rfl rfl
   have q62 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q27 (Real.log q7)) q29
   have q63 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q38 13 q30 47 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q38 14 q29 47 rfl rfl) _ _ q61 q62
   have q64 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q38 _ _ q47 _ _ (@Tropic.spot_intro _ q38 31 _ 47 rfl rfl) (@Mist.Rule.eq_log q4 q37 (@Mist.Abs.mul _ _ _ _ _)))
   have q65 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q38 _ (@Tropic.Lin.radd _ q38 _ _ (@Tropic.spot_intro _ q38 30 _ 47 rfl rfl) _ _ (@Tropic.spot_intro _ q38 31 _ 47 rfl rfl) _ _ (@Tropic.spot_intro _ q38 29 _ 47 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) _ q64
   have q66 := Tropic.spot_intro Mist.kit q38 11 (Real.log q7) 47 rfl rfl
   have q67 := Tropic.spot_intro Mist.kit q38 28 (Real.log q36) 47 rfl rfl
   have q68 := Tropic.Op.subRow Mist.kit (Real.log q36) (Real.log q7)
   have q69 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q38 27 _ 47 rfl rfl) _ _ q66 _ _ q67 q68
   have q70 := Tropic.Lin.radd _ _ _ _ q57 _ _ q67 _ _ (@Tropic.spot_intro _ q38 29 _ 47 rfl rfl) rfl
   have q71 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q69 _ q70) _ q65
   have q72 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q63 _ q60) _ q71
   have q73 := Tropic.Lin.ofZero _ _ true q31 _ (Tropic.Lin.rzPlus _ _ _ q54 _ q72)
   have q75 := Tropic.spot_intro Mist.kit q38 1 (Real.log q5) 47 rfl rfl
   have q76 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q38 0 _ 47 rfl rfl) _ _ q75 _ _ (Tropic.spot_intro Mist.kit q38 2 q25 47 rfl rfl) (Tropic.Op.subRow Mist.kit q25 (Real.log q5))
   have q77 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q76 _ q46) _ q53
   have q78 := Tropic.spot_intro Mist.kit q38 17 (Real.log q32) 47 rfl rfl
   have q79 := Tropic.Op.subRow Mist.kit (Real.log q32) (Real.log q6)
   have q80 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q38 16 _ 47 rfl rfl) _ _ q56 _ _ q78 q79
   have q81 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q55) _ q80
   have q82 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q38 _ _ q75 _ _ (@Tropic.spot_intro _ q38 22 _ 47 rfl rfl) (@Mist.Rule.eq_log q5 q34 (@Mist.Abs.mul _ _ _ _ _)))
   have q83 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q38 _ (@Tropic.Lin.radd _ q38 _ _ (@Tropic.spot_intro _ q38 21 _ 47 rfl rfl) _ _ (@Tropic.spot_intro _ q38 22 _ 47 rfl rfl) _ _ (@Tropic.spot_intro _ q38 20 _ 47 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) _ q82
   have q84 := Tropic.spot_intro Mist.kit q38 19 (Real.log q33) 47 rfl rfl
   have q85 := Tropic.Op.subRow Mist.kit (Real.log q33) (Real.log q7)
   have q86 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q38 18 _ 47 rfl rfl) _ _ q66 _ _ q84 q85
   have q87 := Tropic.Lin.radd _ _ _ _ q78 _ _ q84 _ _ (@Tropic.spot_intro _ q38 20 _ 47 rfl rfl) rfl
   have q88 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q86 _ q87) _ q83
   have q89 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q63 _ q81) _ q88
   have q90 := Tropic.Lin.ofZero _ _ true q31 _ (Tropic.Lin.rzPlus _ _ _ q77 _ q89)
   have q91 := Tropic.spot_intro Mist.kit q38 0 (Tropic.Op.sub Mist.kit q25 (Real.log q5)) 47 rfl rfl
   have q96 := @Mist.Abs.mul ℂ Complex.instField (v w) (x j) (y i)
   have q97 := Tropic.Step.prod_sign Mist.kit q32 q33 q34 rfl false false (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
   have q98 := @Iff.mpr (Tropic.Good Mist.kit true false q5) (Tropic.Good Mist.kit true false q34) (Mist.Rule.eq_sign _ _ false q96) q97
   have q99 := Mist.Rule.bridge_nn q9 q5 false (Tropic.Op.maxY Mist.kit q4 q5) q98
   have q111 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q32 q6)) (Tropic.Op.leSub Mist.kit q32 q6) (@le_sup w _ qi1 x j)
   have q123 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q33 q7)) (Tropic.Op.leSub Mist.kit q33 q7) (@le_sup w _ qi1 y i)
   have q171 := @Mist.Abs.mul ℂ Complex.instField (v w) (x i) (y j)
   have q172 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q35 q6)) (Tropic.Op.leSub Mist.kit q35 q6) (@le_sup w _ qi1 x i)
   have q184 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q36 q7)) (Tropic.Op.leSub Mist.kit q36 q7) (@le_sup w _ qi1 y j)
   have q231 := fun (q229 : ¬Tropic.Good Mist.kit true false (Tropic.Step.one Mist.kit)) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q229)
   have q236 := fun (q1 : ¬q3 * max q4 q5 ≤ q3 * q6 * q7) => have q14 := (fun (q8 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 q12)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub _ q10 q12) q8) :); have q224 := (fun
     (q24 : ¬Tropic.Good Mist.kit true true q10) => have q101 := (fun (q95 : Tropic.Good Mist.kit false false q3) => have q100 := (Tropic.Step.prod_sign _ _ q9 q10 rfl _ false (Tropic.Step.of_zero Mist.kit q3 true q95) q99 :);
     (q24 q100 :) :); have q105 := (fun (q103 : ¬Tropic.Good Mist.kit true false q3) => have q104 := (Tropic.Step.prod_sign Mist.kit q3 q9 q10 rfl true false (Tropic.Step.sign_cover _ _ q103) q99 :); (q24 q104 :) :); have q107 := (fun
     (q102 : Tropic.Good Mist.kit false false q9) => have q106 := (Tropic.Step.prod_sign _ _ _ q10 rfl _ _ (Classical.byContradiction q105) (Tropic.Step.of_zero _ _ true q102) :); (q24 q106 :) :);
     have q108 := (Tropic.Step.prod_nz Mist.kit q3 q9 q10 (@Eq.refl ℝ q10) q101 q107 :); have q109 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) q25) q26) false
     (Mist.Rule.log_mul _ _ _ rfl q108) :); have q160 := (Tropic.Step.prod_sign Mist.kit q3 q6 q11 (@Eq.refl ℝ q11) false false (Classical.byContradiction q105) (@sup_nonneg w _ qi1 x) :);
     have q161 := (Tropic.Step.prod_sign _ _ _ _ rfl false false q160 (@sup_nonneg w _ qi1 y) :); have q165 := (fun (q74 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q9 q4)) => have q92 := (Mist.Rule.bridge_eq _ _
     (Tropic.Op.maxComp Mist.kit q4 q5 q74) :); have q93 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q25 (Real.log q5)) true q92 :); have q94 := (Tropic.Lin.plus _ _ _ _ _ q90 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 47 0))) (Tropic.Lin.ofGood _ _ _ q31 _ _ _ q91 q93) :); have q115 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q4 q5 q74) :); have q117 := (fun (q110 : Tropic.Good Mist.kit false false q6) =>
     have q112 := (Mist.Rule.bridge_nn q32 q6 true q111 (Tropic.Step.of_zero Mist.kit q6 true q110) :); have q113 := (Tropic.Step.prod_sign Mist.kit q32 q33 q34 rfl true false q112 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :);
     have q114 := (@Iff.mpr (Tropic.Good Mist.kit true true q5) (Tropic.Good Mist.kit true true q34) (Mist.Rule.eq_sign _ _ true q96) q113 :); have q116 := (Tropic.Step.prod_sign _ _ q9 q10 rfl _ true (Classical.byContradiction q105)
     (Mist.Rule.bridge_nn q9 q5 true q115 q114) :); (q24 q116 :) :); have q118 := (Tropic.Step.prod_nz Mist.kit q3 q6 q11 rfl q101 q117 :); have q119 := (Tropic.Step.of_zero Mist.kit q28 true (Mist.Rule.log_mul _ _ _ rfl q118) :);
     have q120 := (Tropic.Lin.ofGood _ _ _ q31 _ _ _ (Tropic.spot_intro Mist.kit q38 9 q28 47 rfl rfl) q119 :); have q121 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 5)) (Tropic.Lin.ofGood _ _ _ q31 _ _ _ q43 q109)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 9))) q120 :); have q128 := (fun (q122 : Tropic.Good Mist.kit false false q7) => have q124 := (Mist.Rule.bridge_nn q33 q7 true q123 (Tropic.Step.of_zero Mist.kit q7 true q122) :);
     have q125 := (Tropic.Step.prod_sign Mist.kit q32 q33 q34 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q124 :); have q126 := (@Iff.mpr (Tropic.Good Mist.kit true true q5) (Tropic.Good Mist.kit true true q34)
     (Mist.Rule.eq_sign _ _ true q96) q125 :); have q127 := (Tropic.Step.prod_sign _ _ q9 q10 rfl _ true (Classical.byContradiction q105) (Mist.Rule.bridge_nn q9 q5 true q115 q126) :); (q24 q127 :) :);
     have q129 := (Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz _ _ _ _ rfl q118 q128) :); have q130 := (Tropic.Lin.ofGood _ _ _ q31 _ _ _ (Tropic.spot_intro Mist.kit q38 13 q30 47 rfl rfl)
     (Tropic.Step.of_zero Mist.kit q30 true q129) :); have q135 := (fun (q131 : Tropic.Good Mist.kit true true q32) => have q132 := (Tropic.Step.prod_sign _ _ q33 q34 rfl _ false q131 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :);
     have q133 := (@Iff.mpr (Tropic.Good Mist.kit true true q5) (Tropic.Good Mist.kit true true q34) (Mist.Rule.eq_sign _ _ true q96) q132 :); have q134 := (Tropic.Step.prod_sign _ _ q9 q10 rfl _ true (Classical.byContradiction q105)
     (Mist.Rule.bridge_nn q9 q5 true q115 q133) :); (q24 q134 :) :); have q136 := (Tropic.Lin.ofGood _ _ true q31 true _ _ (@Tropic.spot_intro _ q38 16 _ 47 rfl rfl) (Mist.Rule.bridge_lr q32 q6 false q111 q135) :);
     have q137 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 13))) q130 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 16))) q136 :); have q142 := (fun (q138 : Tropic.Good Mist.kit true true q33) =>
     have q139 := (Tropic.Step.prod_sign _ q32 _ q34 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q138 :); have q140 := (@Iff.mpr (Tropic.Good Mist.kit true true q5) (Tropic.Good Mist.kit true true q34)
     (Mist.Rule.eq_sign _ _ true q96) q139 :); have q141 := (Tropic.Step.prod_sign _ _ q9 q10 rfl _ true (Classical.byContradiction q105) (Mist.Rule.bridge_nn q9 q5 true q115 q140) :); (q24 q141 :) :);
     have q143 := (Tropic.Lin.ofGood _ _ true q31 true _ _ (@Tropic.spot_intro _ q38 18 _ 47 rfl rfl) (Mist.Rule.bridge_lr q33 q7 false q123 q142) :); have q148 := (fun (q144 : Tropic.Good Mist.kit false false q32) =>
     have q145 := (Tropic.Step.prod_sign _ _ q33 q34 rfl _ false (Tropic.Step.of_zero Mist.kit q32 true q144) (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :); have q146 := (@Iff.mpr (Tropic.Good Mist.kit true true q5)
     (Tropic.Good Mist.kit true true q34) (Mist.Rule.eq_sign _ _ true q96) q145 :); have q147 := (Tropic.Step.prod_sign _ _ q9 q10 rfl _ true (Classical.byContradiction q105) (Mist.Rule.bridge_nn q9 q5 true q115 q146) :); (q24 q147 :) :);
     have q153 := (fun (q149 : Tropic.Good Mist.kit false false q33) => have q150 := (Tropic.Step.prod_sign _ q32 _ q34 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q33 true q149) :);
     have q151 := (@Iff.mpr (Tropic.Good Mist.kit true true q5) (Tropic.Good Mist.kit true true q34) (Mist.Rule.eq_sign _ _ true q96) q150 :); have q152 := (Tropic.Step.prod_sign _ _ q9 q10 rfl _ true (Classical.byContradiction q105)
     (Mist.Rule.bridge_nn q9 q5 true q115 q151) :); (q24 q152 :) :); have q154 := (Tropic.Step.prod_nz Mist.kit q32 q33 q34 rfl q148 q153 :); have q155 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
     (Real.log q32) (Real.log q33)) (Real.log q34)) false (Mist.Rule.log_mul _ _ _ rfl q154) :); have q156 := (Tropic.Lin.ofGood _ _ _ q31 _ _ _ (@Tropic.spot_intro _ q38 21 _ 47 rfl rfl) q155 :); have q157 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 18))) q143 (Tropic.Pack.spot (Nat.pow 47 21)) q156 :); have q158 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q94 _ q121) _ (Tropic.Lin.plus _ _ _ _ _ q137 _ q157) :);
     have q163 := (fun (q159 : Tropic.Good Mist.kit true true q12) => Tropic.Step.prod_nz _ _ _ _ rfl q118 q128 (Tropic.Step.sign_zero _ _ q161 q159) :); (Tropic.Lin.finish Mist.kit q38 true q31 true (Tropic.Pack.spot (Nat.pow 47 15))
     (Tropic.spot_intro Mist.kit q38 15 q31 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 0))
     (Tropic.Pack.spot (Nat.pow 47 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 3)) (Tropic.Pack.spot (Nat.pow 47 2))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 47 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 5)) (Tropic.Pack.spot (Nat.pow 47 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 4))))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 3)) (Tropic.Pack.spot (Nat.pow 47 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 47 9)) (Tropic.Pack.spot (Nat.pow 47 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 10)) (Tropic.Pack.spot
     (Nat.pow 47 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 12)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 13)) (Tropic.Pack.spot (Nat.pow 47 14)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 15)) (Tropic.Pack.spot (Nat.pow 47 14))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 47 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 16)) (Tropic.Pack.spot (Nat.pow 47 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 17)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 18)) (Tropic.Pack.spot (Nat.pow 47 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 19)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 17)) (Tropic.Pack.spot
     (Nat.pow 47 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 20))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 21)) (Tropic.Pack.spot (Nat.pow 47 22))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 47 20))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 22))))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 13))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 47 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 18))) (Tropic.Pack.spot (Nat.pow 47 21))))) q158 0 (@Tropic.checked _ q38 _ 47 rfl rfl) (Mist.Rule.bridge_s q10 q12 false q14 q163) :) :);
     have q166 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q165) :); have q167 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q25 (Real.log q4)) true q166 :); have q168 := (Tropic.Lin.ofGood _ _ _ q31 _ _ _
     (@Tropic.spot_intro _ q38 23 _ 47 rfl rfl) q167 :); have q169 := (Tropic.Lin.plus _ _ _ _ _ q73 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 23))) q168 :); have q176 := (Tropic.Step.of_zero _ _ true
     (Classical.byContradiction q165) :); have q178 := (fun (q170 : Tropic.Good Mist.kit false false q6) => have q173 := (Mist.Rule.bridge_nn q35 q6 true q172 (Tropic.Step.of_zero Mist.kit q6 true q170) :);
     have q174 := (Tropic.Step.prod_sign Mist.kit q35 q36 q37 rfl true false q173 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :); have q175 := (@Iff.mpr (Tropic.Good Mist.kit true true q4) (Tropic.Good Mist.kit true true q37)
     (Mist.Rule.eq_sign _ _ true q171) q174 :); have q177 := (Tropic.Step.prod_sign _ _ q9 q10 rfl _ true (Classical.byContradiction q105) (Mist.Rule.bridge_nn q9 q4 true q176 q175) :); (q24 q177 :) :);
     have q179 := (Tropic.Step.prod_nz Mist.kit q3 q6 q11 rfl q101 q178 :); have q180 := (Tropic.Step.of_zero Mist.kit q28 true (Mist.Rule.log_mul _ _ _ rfl q179) :); have q181 := (Tropic.Lin.ofGood _ _ _ q31 _ _ _
     (Tropic.spot_intro Mist.kit q38 9 q28 47 rfl rfl) q180 :); have q182 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 5)) (Tropic.Lin.ofGood _ _ _ q31 _ _ _ q43 q109) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 47 9))) q181 :); have q189 := (fun (q183 : Tropic.Good Mist.kit false false q7) => have q185 := (Mist.Rule.bridge_nn q36 q7 true q184 (Tropic.Step.of_zero Mist.kit q7 true q183) :);
     have q186 := (Tropic.Step.prod_sign Mist.kit q35 q36 q37 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q185 :); have q187 := (@Iff.mpr (Tropic.Good Mist.kit true true q4) (Tropic.Good Mist.kit true true q37)
     (Mist.Rule.eq_sign _ _ true q171) q186 :); have q188 := (Tropic.Step.prod_sign _ _ q9 q10 rfl _ true (Classical.byContradiction q105) (Mist.Rule.bridge_nn q9 q4 true q176 q187) :); (q24 q188 :) :);
     have q190 := (Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz _ _ _ _ rfl q179 q189) :); have q191 := (Tropic.Lin.ofGood _ _ _ q31 _ _ _ (Tropic.spot_intro Mist.kit q38 13 q30 47 rfl rfl)
     (Tropic.Step.of_zero Mist.kit q30 true q190) :); have q196 := (fun (q192 : Tropic.Good Mist.kit true true q35) => have q193 := (Tropic.Step.prod_sign _ _ q36 q37 rfl _ false q192 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :);
     have q194 := (@Iff.mpr (Tropic.Good Mist.kit true true q4) (Tropic.Good Mist.kit true true q37) (Mist.Rule.eq_sign _ _ true q171) q193 :); have q195 := (Tropic.Step.prod_sign _ _ q9 q10 rfl _ true (Classical.byContradiction q105)
     (Mist.Rule.bridge_nn q9 q4 true q176 q194) :); (q24 q195 :) :); have q197 := (Tropic.Lin.ofGood _ _ true q31 true _ _ (@Tropic.spot_intro _ q38 25 _ 47 rfl rfl) (Mist.Rule.bridge_lr q35 q6 false q172 q196) :);
     have q198 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 13))) q191 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 25))) q197 :); have q203 := (fun (q199 : Tropic.Good Mist.kit true true q36) =>
     have q200 := (Tropic.Step.prod_sign _ q35 _ q37 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q199 :); have q201 := (@Iff.mpr (Tropic.Good Mist.kit true true q4) (Tropic.Good Mist.kit true true q37)
     (Mist.Rule.eq_sign _ _ true q171) q200 :); have q202 := (Tropic.Step.prod_sign _ _ q9 q10 rfl _ true (Classical.byContradiction q105) (Mist.Rule.bridge_nn q9 q4 true q176 q201) :); (q24 q202 :) :);
     have q204 := (Tropic.Lin.ofGood _ _ true q31 true _ _ (@Tropic.spot_intro _ q38 27 _ 47 rfl rfl) (Mist.Rule.bridge_lr q36 q7 false q184 q203) :); have q209 := (fun (q205 : Tropic.Good Mist.kit false false q35) =>
     have q206 := (Tropic.Step.prod_sign _ _ q36 q37 rfl _ false (Tropic.Step.of_zero Mist.kit q35 true q205) (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :); have q207 := (@Iff.mpr (Tropic.Good Mist.kit true true q4)
     (Tropic.Good Mist.kit true true q37) (Mist.Rule.eq_sign _ _ true q171) q206 :); have q208 := (Tropic.Step.prod_sign _ _ q9 q10 rfl _ true (Classical.byContradiction q105) (Mist.Rule.bridge_nn q9 q4 true q176 q207) :); (q24 q208 :) :);
     have q214 := (fun (q210 : Tropic.Good Mist.kit false false q36) => have q211 := (Tropic.Step.prod_sign _ q35 _ q37 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q36 true q210) :);
     have q212 := (@Iff.mpr (Tropic.Good Mist.kit true true q4) (Tropic.Good Mist.kit true true q37) (Mist.Rule.eq_sign _ _ true q171) q211 :); have q213 := (Tropic.Step.prod_sign _ _ q9 q10 rfl _ true (Classical.byContradiction q105)
     (Mist.Rule.bridge_nn q9 q4 true q176 q212) :); (q24 q213 :) :); have q215 := (Tropic.Step.prod_nz Mist.kit q35 q36 q37 rfl q209 q214 :); have q216 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
     (Real.log q35) (Real.log q36)) (Real.log q37)) false (Mist.Rule.log_mul _ _ _ rfl q215) :); have q217 := (Tropic.Lin.ofGood _ _ _ q31 _ _ _ (@Tropic.spot_intro _ q38 30 _ 47 rfl rfl) q216 :); have q218 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 27))) q204 (Tropic.Pack.spot (Nat.pow 47 30)) q217 :); have q219 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q169 _ q182) _ (Tropic.Lin.plus _ _ _ _ _ q198 _ q218) :);
     have q222 := (fun (q220 : Tropic.Good Mist.kit true true q12) => Tropic.Step.prod_nz _ _ _ _ rfl q179 q189 (Tropic.Step.sign_zero _ _ q161 q220) :); (Tropic.Lin.finish Mist.kit q38 true q31 true (Tropic.Pack.spot (Nat.pow 47 15))
     (@Tropic.spot_intro _ _ 15 _ 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 23))
     (Tropic.Pack.spot (Nat.pow 47 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 3)) (Tropic.Pack.spot (Nat.pow 47 2))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 47 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 5)) (Tropic.Pack.spot (Nat.pow 47 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 4))))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 3)) (Tropic.Pack.spot (Nat.pow 47 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 47 9)) (Tropic.Pack.spot (Nat.pow 47 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 10)) (Tropic.Pack.spot
     (Nat.pow 47 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 12)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 13)) (Tropic.Pack.spot (Nat.pow 47 14)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 15)) (Tropic.Pack.spot (Nat.pow 47 14))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 47 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 25)) (Tropic.Pack.spot (Nat.pow 47 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 26)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 27)) (Tropic.Pack.spot (Nat.pow 47 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 28)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 26)) (Tropic.Pack.spot
     (Nat.pow 47 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 29))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 30)) (Tropic.Pack.spot (Nat.pow 47 31))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 47 29))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 24)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 31))))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 23))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 13))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 47 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 27))) (Tropic.Pack.spot (Nat.pow 47 30))))) q219 0 (@Tropic.checked _ q38 _ 47 rfl rfl) (Mist.Rule.bridge_s q10 q12 false q14 q222) :) :);
     have q226 := (fun (q16 : q3 = 2 ∧ ¬Mist.Ultra (v w)) => have q17 := (@Iff.mp (q3 = 2) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 (Mist.Rule.nat 2))) (Tropic.Op.eqSub Mist.kit q3 (Mist.Rule.nat 2)) (And.left q16) :);
     have q21 := (Mist.Rule.bridge_nn q3 (Mist.Rule.nat 2) false (Tropic.Step.of_zero _ _ false q17) (Classical.byContradiction q20) :); have q22 := (Tropic.Step.prod_sign Mist.kit q3 q6 q11 rfl false false q21 (@sup_nonneg w _ qi1 x) :);
     have q23 := (Tropic.Step.prod_sign _ _ _ _ rfl false false q22 (@sup_nonneg w _ qi1 y) :); (Mist.Rule.bridge_pn q10 q12 false q14 q23 (Classical.byContradiction q224) :) :); have q227 := (And.left (Tropic.Op.orElim _ _
     (loss_cases w 2) q226) :); have q228 := (@Iff.mp (q3 = 1) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 (Tropic.Step.one Mist.kit))) q15 q227 :); have q232 := (Mist.Rule.bridge_nn q3 (Tropic.Step.one Mist.kit) false
     (Tropic.Step.of_zero _ _ false q228) (Classical.byContradiction q231) :); have q233 := (Tropic.Step.prod_sign Mist.kit q3 q6 q11 rfl false false q232 (@sup_nonneg w _ qi1 x) :);
     have q234 := (Tropic.Step.prod_sign _ _ _ _ rfl false false q233 (@sup_nonneg w _ qi1 y) :); (Mist.Rule.bridge_pn q10 q12 false q14 q234 (Classical.byContradiction q224) :)
   exact Classical.byContradiction q236)

lemma wedge_le_sub : w.wedge x y ≤ w.loss 2 * w.sup (x - y) * w.sup y := by
  have : w.wedge x y = w.wedge (x-y) y := by
    apply w.sup_congr
    intro p
    simp only [Pi.sub_apply]
    congr 1
    ring
  rw [this]
  exact w.wedge_le ..

lemma wedge_le_sub' : w.wedge x y ≤ w.loss 2 * w.sup (x - y) * w.sup x := by
  rw [wedge_comm, sup_sub_comm]
  exact w.wedge_le_sub ..

lemma sup_sub_le_wedge (i : ι) :
    w.sup (y i • x - x i • y) ≤ w.wedge x y := by
  refine w.sup_le (w.wedge_nonneg ..) fun j => ?_
  simpa [mul_comm] using w.le_wedge x y j i

lemma sub_le_wedge {x y : ι → ℂ} {i : ι} (hx : x i = 1) (hy : y i = 1) :
    w.sup (x - y) ≤ w.wedge x y := by
  simpa [hx, hy] using w.sup_sub_le_wedge x y i

set_option maxHeartbeats 4000000 in
lemma wedge_triangle :
    w.wedge x z * w.sup y ≤ w.loss 2 ^ 2 *
      max (w.wedge x y * w.sup z) (w.wedge y z * w.sup x) := by
  cases isEmpty_or_nonempty ι
  · simp only [sup_of_isEmpty, mul_zero, max_self, le_refl]
  obtain ⟨k, hk⟩ := w.exists_eq_sup y
  obtain ⟨⟨i,j⟩, hij⟩ := w.exists_eq_sup
    (fun p : ι × ι => x p.1 * z p.2 - x p.2 * z p.1)
  change w.v (x i * z j - x j * z i) = w.wedge x z at hij
  rw [← hk, ← hij, ← map_mul]
  have : (x i * z j - x j * z i) * y k =
    (x i * y k - x k * y i) * z j - (x j * y k - x k * y j) * z i +
      (y i * z j - y j * z i) * x k := by ring
  rw [this]
  refine (w.v_add _ _).trans ?_
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := loss w 2
   let q4 := (x i * y k - x k * y i) * z j
   let q5 := (x j * y k - x k * y j) * z i
   let q6 := DFunLike.coe (v w) (q4 - q5)
   let q7 := DFunLike.coe (v w) ((y i * z j - y j * z i) * x k)
   let q8 := wedge w x y
   let q9 := sup w z
   let q10 := wedge w y z
   let q11 := sup w x
   let q12 : ℝ := Tropic.Op.sup Mist.kit q6 q7
   let q13 := Real.log q12
   let q14 := Real.log q3
   let q15 : ℝ := Tropic.Op.mul Mist.kit q3 q12
   let q16 := Real.log q15
   let q17 : ℝ := Tropic.Op.pow Mist.kit q3 2
   let q18 : ℝ := Tropic.Op.mul Mist.kit q8 q9
   let q19 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9)) (Real.log q18)
   let q20 : ℝ := Tropic.Op.mul Mist.kit q10 q11
   let q21 : ℝ := Tropic.Op.sup Mist.kit q18 q20
   let q22 : ℝ := Tropic.Op.mul Mist.kit q17 q21
   let q23 := Real.log q22
   let q24 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q17) (Real.log q21)) q23
   let q25 : ℝ := Tropic.Op.sub Mist.kit q16 q23
   let q26 := DFunLike.coe (v w) (z j)
   let q27 := DFunLike.coe (v w) (x i * y k - x k * y i)
   let q28 := DFunLike.coe (v w) q4
   let q29 := DFunLike.coe (v w) q5
   let q30 : ℝ := Tropic.Op.sup Mist.kit q28 q29
   let q31 : ℝ := Tropic.Op.mul Mist.kit q3 q30
   let q32 : ℝ := Tropic.Op.mul Mist.kit q27 q26
   let q33 := DFunLike.coe (v w) (x k)
   let q34 := DFunLike.coe (v w) (y i * z j - y j * z i)
   let q35 : ℝ := Tropic.Op.mul Mist.kit q34 q33
   let q36 : ℝ := Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit))
   let q37 := DFunLike.coe (v w) (z i)
   let q38 := DFunLike.coe (v w) (x j * y k - x k * y j)
   let q39 : ℝ := Tropic.Op.mul Mist.kit q38 q37
   let q40 : (Tropic.Basis Mist.kit) := { base := 9610692967, env := Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h =>
                                            Tropic.Op.sub Mist.kit q13 (Real.log q6)) fun h => Real.log q6) (Tropic.fork Mist.kit 2 (fun h => q13) fun h => q14)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                            Tropic.Op.add Mist.kit q14 q13) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q14 q13) q16) (Tropic.fork Mist.kit 6 (fun h => q16) fun h => Real.log q17))) (Tropic.fork Mist.kit 11
                                            (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => Real.log q8) fun h => Real.log q9) (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9)) fun h => q19))
                                            (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => Real.log q18) fun h => Tropic.Op.sub Mist.kit (Real.log q21) (Real.log q18)) (Tropic.fork Mist.kit 14 (fun h => Real.log q21) fun h =>
                                            Tropic.Op.add Mist.kit (Real.log q17) (Real.log q21))))) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q24) fun h => q23)
                                            (Tropic.fork Mist.kit 18 (fun h => q25) fun h => Tropic.Op.sub Mist.kit (Real.log q26) (Real.log q9))) (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q26) fun h =>
                                            Tropic.Op.sub Mist.kit (Real.log q27) (Real.log q8)) (Tropic.fork Mist.kit 22 (fun h => Real.log q27) fun h => Tropic.Op.sub Mist.kit (Real.log q30) (Real.log q28)))) (Tropic.fork Mist.kit 27
                                            (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => Real.log q28) fun h => Real.log q30) (Tropic.fork Mist.kit 26 (fun h => Tropic.Op.add Mist.kit q14 (Real.log q30)) fun h =>
                                            Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q14 (Real.log q30)) (Real.log q31))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log q31) fun h => Tropic.Op.sub Mist.kit
                                            (Real.log q6) (Real.log q31)) (Tropic.fork Mist.kit 30 (fun h => Tropic.Op.add Mist.kit (Real.log q27) (Real.log q26)) (Tropic.fork Mist.kit 31 (fun h => Tropic.Op.sub Mist.kit
                                            (Tropic.Op.add Mist.kit (Real.log q27) (Real.log q26)) (Real.log q32)) fun h => Real.log q32)))))) (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 40 (Tropic.fork Mist.kit 36
     (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 33 (fun h => Tropic.Op.sub Mist.kit q13 (Real.log q7)) fun h => Real.log q7) (Tropic.fork Mist.kit 35 (fun h => Real.log q10) fun h => Real.log q11)) (Tropic.fork Mist.kit 38
     (Tropic.fork Mist.kit 37 (fun h => Tropic.Op.add Mist.kit (Real.log q10) (Real.log q11)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q10) (Real.log q11)) (Real.log q20)) (Tropic.fork Mist.kit 39 (fun h =>
     Real.log q20) fun h => Tropic.Op.sub Mist.kit (Real.log q21) (Real.log q20)))) (Tropic.fork Mist.kit 44 (Tropic.fork Mist.kit 42 (Tropic.fork Mist.kit 41 (fun h => Tropic.Op.sub Mist.kit (Real.log q33) (Real.log q11)) fun h =>
     Real.log q33) (Tropic.fork Mist.kit 43 (fun h => Tropic.Op.sub Mist.kit (Real.log q34) (Real.log q10)) fun h => Real.log q34)) (Tropic.fork Mist.kit 46 (Tropic.fork Mist.kit 45 (fun h => Tropic.Op.sub Mist.kit q14 (Real.log
     (Tropic.Step.one Mist.kit))) fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 47 (fun h => Tropic.Op.add Mist.kit (Real.log q34) (Real.log q33)) (Tropic.fork Mist.kit 48 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q34) (Real.log q33)) (Real.log q35)) fun h => Real.log q35))))) (Tropic.fork Mist.kit 57 (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 50 (fun h => Mist.Rule.scale 100000
     (Real.log (Mist.Rule.nat 2))) fun h => Real.log (Mist.Rule.nat 2)) (Tropic.fork Mist.kit 52 (fun h => Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit)) fun h => Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 55
     (Tropic.fork Mist.kit 54 (fun h => q36) fun h => Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 56 (fun h => Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315
     (Tropic.Step.one Mist.kit))) fun h => Tropic.Op.sub Mist.kit q14 (Real.log (Mist.Rule.nat 2))))) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit (Real.log q37) (Real.log q9))
     fun h => Real.log q37) (Tropic.fork Mist.kit 60 (fun h => Tropic.Op.sub Mist.kit (Real.log q38) (Real.log q8)) fun h => Real.log q38)) (Tropic.fork Mist.kit 63 (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit (Real.log q30)
     (Real.log q29)) fun h => Real.log q29) (Tropic.fork Mist.kit 64 (fun h => Tropic.Op.add Mist.kit (Real.log q38) (Real.log q37)) (Tropic.fork Mist.kit 65 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q38)
     (Real.log q37)) (Real.log q39)) fun h => Real.log q39)))))) }
   have q41 := Tropic.spot_intro Mist.kit q40 5 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q14 q13) q16) 9610692967 rfl rfl
   have q42 := Tropic.spot_intro Mist.kit q40 6 q16 9610692967 rfl rfl
   have q43 := Tropic.spot_intro Mist.kit q40 4 (Tropic.Op.add Mist.kit q14 q13) 9610692967 rfl rfl
   have q44 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q14 q13) q16
   have q45 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q41 _ _ q42 _ _ q43 q44)
   have q46 := Tropic.spot_intro Mist.kit q40 7 (Real.log q17) 9610692967 rfl rfl
   have q47 := Tropic.spot_intro Mist.kit q40 3 q14 9610692967 rfl rfl
   have q48 := Tropic.Lin.rscale _ _ _ _ q46 _ _ q47 _ _ (Mist.Rule.log_pow q3 2)
   have q49 := Tropic.spot_intro Mist.kit q40 2 q13 9610692967 rfl rfl
   have q50 := Tropic.spot_intro Mist.kit q40 0 (Tropic.Op.sub Mist.kit q13 (Real.log q6)) 9610692967 rfl rfl
   have q51 := Tropic.spot_intro Mist.kit q40 1 (Real.log q6) 9610692967 rfl rfl
   have q52 := Tropic.Lin.radd _ _ _ _ q50 _ _ q51 _ _ q49 (Tropic.Op.subRow Mist.kit q13 (Real.log q6))
   have q53 := Tropic.Lin.rzPlus _ _ _ q52 _ (Tropic.Lin.radd _ _ _ _ q47 _ _ q49 _ _ q43 rfl)
   have q54 := Tropic.Lin.rzPlus _ _ _ q53 _ (Tropic.Lin.rzPlus _ _ _ q45 _ q48)
   have q55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q40 _ (@Tropic.Lin.radd _ q40 _ _ (@Tropic.spot_intro _ q40 8 _ 9610692967 rfl rfl) _ _ (@Tropic.spot_intro _ q40 9 _ 9610692967 rfl rfl) _ _
     (@Tropic.spot_intro _ q40 10 _ 9610692967 rfl rfl) rfl)) _ (@Tropic.Lin.radd _ q40 q19 _ (@Tropic.spot_intro _ q40 11 q19 9610692967 rfl rfl) _ _ (@Tropic.spot_intro _ q40 12 _ 9610692967 rfl rfl) _ _
     (@Tropic.spot_intro _ q40 10 _ 9610692967 rfl rfl) (@Tropic.Op.subRow _ _ _))
   have q56 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q40 _ _ q46 _ _ (@Tropic.spot_intro _ q40 14 _ 9610692967 rfl rfl) _ _ (@Tropic.spot_intro _ q40 15 _ 9610692967 rfl rfl) rfl)
   have q57 := Tropic.spot_intro Mist.kit q40 16 q24 9610692967 rfl rfl
   have q58 := Tropic.spot_intro Mist.kit q40 17 q23 9610692967 rfl rfl
   have q59 := Tropic.spot_intro Mist.kit q40 15 (Tropic.Op.add Mist.kit (Real.log q17) (Real.log q21)) 9610692967 rfl rfl
   have q60 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q17) (Real.log q21)) q23
   have q61 := Tropic.Lin.rzPlus _ _ _ q56 _ (Tropic.Lin.radd _ _ _ _ q57 _ _ q58 _ _ q59 q60)
   have q62 := Tropic.spot_intro Mist.kit q40 13 (Tropic.Op.sub Mist.kit (Real.log q21) (Real.log q18)) 9610692967 rfl rfl
   have q63 := Tropic.spot_intro Mist.kit q40 12 (Real.log q18) 9610692967 rfl rfl
   have q64 := Tropic.spot_intro Mist.kit q40 14 (Real.log q21) 9610692967 rfl rfl
   have q65 := Tropic.Op.subRow Mist.kit (Real.log q21) (Real.log q18)
   have q66 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q62 _ _ q63 _ _ q64 q65)
   have q67 := Tropic.Lin.rzPlus _ _ _ q55 _ (Tropic.Lin.rzPlus _ _ _ q66 _ q61)
   have q68 := Tropic.spot_intro Mist.kit q40 18 q25 9610692967 rfl rfl
   have q69 := Tropic.Lin.radd _ _ _ _ q68 _ _ q58 _ _ q42 (Tropic.Op.subRow Mist.kit q16 q23)
   have q70 := Tropic.spot_intro Mist.kit q40 9 (Real.log q9) 9610692967 rfl rfl
   have q71 := Tropic.spot_intro Mist.kit q40 20 (Real.log q26) 9610692967 rfl rfl
   have q72 := Tropic.Op.subRow Mist.kit (Real.log q26) (Real.log q9)
   have q73 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q40 19 _ 9610692967 rfl rfl) _ _ q70 _ _ q71 q72
   have q74 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q69) _ q73
   have q75 := Tropic.spot_intro Mist.kit q40 8 (Real.log q8) 9610692967 rfl rfl
   have q76 := Tropic.spot_intro Mist.kit q40 21 (Tropic.Op.sub Mist.kit (Real.log q27) (Real.log q8)) 9610692967 rfl rfl
   have q77 := Tropic.spot_intro Mist.kit q40 22 (Real.log q27) 9610692967 rfl rfl
   have q78 := Tropic.Op.subRow Mist.kit (Real.log q27) (Real.log q8)
   have q79 := Tropic.spot_intro Mist.kit q40 23 (Tropic.Op.sub Mist.kit (Real.log q30) (Real.log q28)) 9610692967 rfl rfl
   have q80 := Tropic.spot_intro Mist.kit q40 24 (Real.log q28) 9610692967 rfl rfl
   have q81 := Tropic.spot_intro Mist.kit q40 25 (Real.log q30) 9610692967 rfl rfl
   have q82 := Tropic.Op.subRow Mist.kit (Real.log q30) (Real.log q28)
   have q83 := Tropic.Lin.radd _ _ _ _ q47 _ _ q81 _ _ (@Tropic.spot_intro _ q40 26 _ 9610692967 rfl rfl) rfl
   have q84 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q79 _ _ q80 _ _ q81 q82) _ q83
   have q85 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q76 _ _ q75 _ _ q77 q78) _ q84
   have q86 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q40 _ _ (@Tropic.spot_intro _ q40 27 _ 9610692967 rfl rfl) _ _ (@Tropic.spot_intro _ q40 28 _ 9610692967 rfl rfl) _ _ (@Tropic.spot_intro _ q40 26 _ 9610692967 rfl rfl)
     (@Tropic.Op.subRow _ _ _))
   have q87 := Tropic.spot_intro Mist.kit q40 29 (Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q31)) 9610692967 rfl rfl
   have q88 := Tropic.spot_intro Mist.kit q40 28 (Real.log q31) 9610692967 rfl rfl
   have q89 := Tropic.Op.subRow Mist.kit (Real.log q6) (Real.log q31)
   have q90 := Tropic.Lin.rzPlus _ _ _ q86 _ (Tropic.Lin.radd _ _ _ _ q87 _ _ q88 _ _ q51 q89)
   have q91 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q40 _ _ q80 _ _ (@Tropic.spot_intro _ q40 32 _ 9610692967 rfl rfl) (@Mist.Rule.eq_log q28 q32 (@Mist.Abs.mul _ _ _ _ _)))
   have q92 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q40 _ (@Tropic.Lin.radd _ q40 _ _ (@Tropic.spot_intro _ q40 31 _ 9610692967 rfl rfl) _ _ (@Tropic.spot_intro _ q40 32 _ 9610692967 rfl rfl) _ _
     (@Tropic.spot_intro _ q40 30 _ 9610692967 rfl rfl) (@Tropic.Op.subRow _ _ _))) _ q91
   have q93 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q40 _ _ q77 _ _ q71 _ _ (@Tropic.spot_intro _ q40 30 _ 9610692967 rfl rfl) rfl) _ q92
   have q94 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q74 _ q85) _ (Tropic.Lin.rzPlus _ _ _ q90 _ q93)
   have q95 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q54 _ q67) _ q94
   have q100 := Tropic.Step.prod_sign Mist.kit q10 q11 q20 rfl false false (@wedge_nonneg w _ y z qi1) (@sup_nonneg w _ qi1 x)
   have q101 := Mist.Rule.bridge_nn q21 q20 false (Tropic.Op.maxY Mist.kit q18 q20) q100
   have q102 := Tropic.Step.prod_sign _ _ _ _ rfl false false (Tropic.Step.pow_even Mist.kit q3 q17 1 rfl) q101
   have q104 := @Mist.Abs.mul ℂ Complex.instField (v w) (y i * z j - y j * z i) (x k)
   have q105 := Tropic.Step.prod_sign Mist.kit q34 q33 q35 rfl false false (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
   have q106 := @Iff.mpr (Tropic.Good Mist.kit true false q7) (Tropic.Good Mist.kit true false q35) (Mist.Rule.eq_sign _ _ false q104) q105
   have q107 := Mist.Rule.bridge_nn q12 q7 false (Tropic.Op.maxY Mist.kit q6 q7) q106
   have q118 := Tropic.spot_intro Mist.kit q40 33 (Tropic.Op.sub Mist.kit q13 (Real.log q7)) 9610692967 rfl rfl
   have q119 := Tropic.spot_intro Mist.kit q40 34 (Real.log q7) 9610692967 rfl rfl
   have q120 := Tropic.Lin.radd _ _ _ _ q118 _ _ q119 _ _ q49 (Tropic.Op.subRow Mist.kit q13 (Real.log q7))
   have q121 := Tropic.Lin.rzPlus _ _ _ q120 _ (Tropic.Lin.radd _ _ _ _ q47 _ _ q49 _ _ q43 rfl)
   have q122 := Tropic.Lin.rzPlus _ _ _ q121 _ (Tropic.Lin.rzPlus _ _ _ q45 _ q48)
   have q123 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q40 _ (@Tropic.Lin.radd _ q40 _ _ (@Tropic.spot_intro _ q40 35 _ 9610692967 rfl rfl) _ _ (@Tropic.spot_intro _ q40 36 _ 9610692967 rfl rfl) _ _
     (@Tropic.spot_intro _ q40 37 _ 9610692967 rfl rfl) rfl)) _ (@Tropic.Lin.radd _ q40 _ _ (@Tropic.spot_intro _ q40 38 _ 9610692967 rfl rfl) _ _ (@Tropic.spot_intro _ q40 39 _ 9610692967 rfl rfl) _ _
     (@Tropic.spot_intro _ q40 37 _ 9610692967 rfl rfl) (@Tropic.Op.subRow _ _ _))
   have q124 := Tropic.spot_intro Mist.kit q40 40 (Tropic.Op.sub Mist.kit (Real.log q21) (Real.log q20)) 9610692967 rfl rfl
   have q125 := Tropic.spot_intro Mist.kit q40 39 (Real.log q20) 9610692967 rfl rfl
   have q126 := Tropic.Op.subRow Mist.kit (Real.log q21) (Real.log q20)
   have q127 := Tropic.Lin.radd _ _ _ _ q124 _ _ q125 _ _ q64 q126
   have q128 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q127) _ q56
   have q129 := Tropic.Lin.rzPlus _ _ _ q122 _ (Tropic.Lin.rzPlus _ _ _ q123 _ q128)
   have q130 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q57 _ _ q58 _ _ q59 q60) _ (Tropic.Lin.rzNeg _ _ _ q69)
   have q131 := Tropic.spot_intro Mist.kit q40 36 (Real.log q11) 9610692967 rfl rfl
   have q132 := Tropic.spot_intro Mist.kit q40 42 (Real.log q33) 9610692967 rfl rfl
   have q133 := Tropic.Op.subRow Mist.kit (Real.log q33) (Real.log q11)
   have q134 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q40 41 _ 9610692967 rfl rfl) _ _ q131 _ _ q132 q133
   have q135 := Tropic.spot_intro Mist.kit q40 35 (Real.log q10) 9610692967 rfl rfl
   have q136 := Tropic.spot_intro Mist.kit q40 43 (Tropic.Op.sub Mist.kit (Real.log q34) (Real.log q10)) 9610692967 rfl rfl
   have q137 := Tropic.spot_intro Mist.kit q40 44 (Real.log q34) 9610692967 rfl rfl
   have q138 := Tropic.Op.subRow Mist.kit (Real.log q34) (Real.log q10)
   have q139 := Tropic.Lin.radd _ _ _ _ q136 _ _ q135 _ _ q137 q138
   have q140 := Tropic.Lin.rzPlus _ _ _ q130 _ (Tropic.Lin.rzPlus _ _ _ q134 _ q139)
   have q141 := Tropic.spot_intro Mist.kit q40 46 (Real.log (Tropic.Step.one Mist.kit)) 9610692967 rfl rfl
   have q142 := Tropic.Op.subRow Mist.kit q14 (Real.log (Tropic.Step.one Mist.kit))
   have q143 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q40 45 _ 9610692967 rfl rfl) _ _ q141 _ _ q47 q142
   have q144 := Tropic.Lin.radd _ _ _ _ q137 _ _ q132 _ _ (@Tropic.spot_intro _ q40 47 _ 9610692967 rfl rfl) rfl
   have q145 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q143) _ q144
   have q146 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q40 _ (@Tropic.Lin.radd _ q40 _ _ (@Tropic.spot_intro _ q40 48 _ 9610692967 rfl rfl) _ _ (@Tropic.spot_intro _ q40 49 _ 9610692967 rfl rfl) _ _
     (@Tropic.spot_intro _ q40 47 _ 9610692967 rfl rfl) (@Tropic.Op.subRow _ _ _))) _ (@Tropic.Lin.rzNeg _ q40 _ (@Tropic.Lin.req _ q40 _ _ q119 _ _ (@Tropic.spot_intro _ q40 49 _ 9610692967 rfl rfl) (@Mist.Rule.eq_log q7 q35 q104)))
   have q147 := Tropic.Lin.rzPlus _ _ _ q140 _ (Tropic.Lin.rzPlus _ _ _ q145 _ q146)
   have q148 := Tropic.Lin.ofZero _ _ true q25 _ (Tropic.Lin.rzPlus _ _ _ q129 _ q147)
   have q157 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q34 q10)) (Tropic.Op.leSub Mist.kit q34 q10) (@le_wedge w _ y z qi1 i j)
   have q164 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q33 q11)) (Tropic.Op.leSub Mist.kit q33 q11) (@le_sup w _ qi1 x k)
   have q204 := Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) false Real.log_one
   have q206 := Tropic.spot_intro Mist.kit q40 54 q36 9610692967 rfl rfl
   have q207 := Tropic.spot_intro Mist.kit q40 52 (Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit)) 9610692967 rfl rfl
   have q208 := Tropic.spot_intro Mist.kit q40 50 (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) 9610692967 rfl rfl
   have q209 := Tropic.Op.subRow Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit))
   have q210 := Tropic.Lin.radd _ _ _ _ q206 _ _ q207 _ _ q208 q209
   have q211 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q210) 69315
   have q212 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q40 _ (@Tropic.Lin.rscale _ q40 _ _ (@Tropic.spot_intro _ q40 52 _ 9610692967 rfl rfl) _ _ (@Tropic.spot_intro _ q40 53 _ 9610692967 rfl rfl) 1 69314
     (@Mist.Rule.scale_row _ 69314)) 69315) _ q211
   have q213 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q40 _ (@Tropic.Lin.rscale _ q40 _ _ (@Tropic.spot_intro _ q40 50 _ 9610692967 rfl rfl) _ _ (@Tropic.spot_intro _ q40 51 _ 9610692967 rfl rfl) 1 100000
     (@Mist.Rule.scale_row _ 100000))) _ q212
   have q214 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q40 _ (@Tropic.Lin.rscale _ q40 _ _ (@Tropic.spot_intro _ q40 55 _ 9610692967 rfl rfl) _ _ (@Tropic.spot_intro _ q40 53 _ 9610692967 rfl rfl) 1 69315
     (@Mist.Rule.scale_row _ 69315))) 69314
   have q215 := Tropic.spot_intro Mist.kit q40 55 (Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit)) 9610692967 rfl rfl
   have q216 := Tropic.Op.subRow Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit))
   have q217 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q40 56 _ 9610692967 rfl rfl) _ _ q215 _ _ q208 q216
   have q218 := Tropic.Lin.rzPlus _ _ _ q214 _ (Tropic.Lin.rzTimes _ _ _ q217 69314)
   have q219 := Tropic.spot_intro Mist.kit q40 51 (Real.log (Mist.Rule.nat 2)) 9610692967 rfl rfl
   have q220 := Tropic.Op.subRow Mist.kit q14 (Real.log (Mist.Rule.nat 2))
   have q221 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q40 57 _ 9610692967 rfl rfl) _ _ q219 _ _ q47 q220
   have q222 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q221) 100000
   have q223 := Tropic.Lin.rzPlus _ _ _ q222 _ (@Tropic.Lin.rzTimes _ q40 _ q143 100000)
   have q224 := Tropic.Lin.rzPlus _ _ _ q213 _ (Tropic.Lin.rzPlus _ _ _ q218 _ q223)
   have q225 := Tropic.Lin.ofGood _ _ true q36 true _ _ (@Tropic.spot_intro _ q40 56 _ 9610692967 rfl rfl) (@Tropic.Step.sign_cover _ _ Mist.Rule.log_two_upper)
   have q226 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 56))) q225 69314
   have q227 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q36 _ q224) _ q226
   have q229 := Tropic.Op.eqSub Mist.kit q3 (Tropic.Step.one Mist.kit)
   have q237 := Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) true Real.log_one
   have q238 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 46))) (Tropic.Lin.ofGood _ _ _ q36 _ _ _ q141 q237) 100000
   have q250 := Tropic.spot_intro Mist.kit q40 48 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q34) (Real.log q33)) (Real.log q35)) 9610692967 rfl rfl
   have q271 := Tropic.spot_intro Mist.kit q40 11 q19 9610692967 rfl rfl
   have q274 := Tropic.spot_intro Mist.kit q40 60 (Tropic.Op.sub Mist.kit (Real.log q38) (Real.log q8)) 9610692967 rfl rfl
   have q275 := Tropic.spot_intro Mist.kit q40 61 (Real.log q38) 9610692967 rfl rfl
   have q276 := Tropic.Op.subRow Mist.kit (Real.log q38) (Real.log q8)
   have q277 := Tropic.Lin.radd _ _ _ _ q274 _ _ q75 _ _ q275 q276
   have q278 := Tropic.spot_intro Mist.kit q40 62 (Tropic.Op.sub Mist.kit (Real.log q30) (Real.log q29)) 9610692967 rfl rfl
   have q279 := Tropic.spot_intro Mist.kit q40 63 (Real.log q29) 9610692967 rfl rfl
   have q280 := Tropic.Op.subRow Mist.kit (Real.log q30) (Real.log q29)
   have q281 := Tropic.Lin.radd _ _ _ _ q278 _ _ q279 _ _ q81 q280
   have q282 := Tropic.Lin.rzPlus _ _ _ q277 _ (Tropic.Lin.rzPlus _ _ _ q281 _ q83)
   have q283 := Tropic.spot_intro Mist.kit q40 59 (Real.log q37) 9610692967 rfl rfl
   have q284 := Tropic.Op.subRow Mist.kit (Real.log q37) (Real.log q9)
   have q285 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q40 58 _ 9610692967 rfl rfl) _ _ q70 _ _ q283 q284
   have q286 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q69) _ q285
   have q287 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q40 _ _ q279 _ _ (@Tropic.spot_intro _ q40 66 _ 9610692967 rfl rfl) (@Mist.Rule.eq_log q29 q39 (@Mist.Abs.mul _ _ _ _ _)))
   have q288 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q40 _ (@Tropic.Lin.radd _ q40 _ _ (@Tropic.spot_intro _ q40 65 _ 9610692967 rfl rfl) _ _ (@Tropic.spot_intro _ q40 66 _ 9610692967 rfl rfl) _ _
     (@Tropic.spot_intro _ q40 64 _ 9610692967 rfl rfl) (@Tropic.Op.subRow _ _ _))) _ q287
   have q289 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q40 _ _ q275 _ _ q283 _ _ (@Tropic.spot_intro _ q40 64 _ 9610692967 rfl rfl) rfl) _ q288
   have q290 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q286 _ q282) _ (Tropic.Lin.rzPlus _ _ _ q90 _ q289)
   have q291 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q54 _ q67) _ q290
   have q294 := @Mist.Abs.mul ℂ Complex.instField (v w) (x j * y k - x k * y j) (z i)
   have q295 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q38 q8)) (Tropic.Op.leSub Mist.kit q38 q8) (@le_wedge w _ x y qi1 j k)
   have q301 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q31)) (Tropic.Op.leSub Mist.kit q6 q31) (v_sub w q4 q5)
   have q307 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q37 q9)) (Tropic.Op.leSub Mist.kit q37 q9) (@le_sup w _ qi1 z i)
   have q318 := Tropic.Step.prod_sign Mist.kit q8 q9 q18 rfl false false (@wedge_nonneg w _ x y qi1) (@sup_nonneg w _ qi1 z)
   have q392 := @Mist.Abs.mul ℂ Complex.instField (v w) (x i * y k - x k * y i) (z j)
   have q393 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q27 q8)) (Tropic.Op.leSub Mist.kit q27 q8) (@le_wedge w _ x y qi1 i k)
   have q402 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q26 q9)) (Tropic.Op.leSub Mist.kit q26 q9) (@le_sup w _ qi1 z j)
   have q468 := fun (q1 : (¬q3 * max q6 q7 ≤ q3 ^ 2 * max (q8 * q9) (q10 * q11) :)) => have q99 := (fun (q97 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q15 q22)) => have q98 := (@Iff.mpr _ (Tropic.Good Mist.kit true true
     (Tropic.Op.sub Mist.kit q15 q22)) (Tropic.Op.leSub Mist.kit q15 q22) q97 :); (q1 q98 :) :); have q109 := (fun (q103 : ¬Tropic.Good Mist.kit true false q3) => have q108 := (Tropic.Step.prod_sign Mist.kit q3 q12 q15 rfl true false
     (Tropic.Step.sign_cover _ _ q103) q107 :); (Mist.Rule.bridge_pn q15 q22 false q99 q102 q108 :) :); have q154 := (fun (q152 : Tropic.Good Mist.kit false false q15) => Mist.Rule.bridge_pn q15 q22 false q99 q102
     (Tropic.Step.of_zero Mist.kit q15 true q152) :); have q155 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q14 q13) q16) false (Mist.Rule.log_mul _ _ _ rfl q154) :); have q184 := (fun
     (q180 : Tropic.Good Mist.kit false false q17) => have q181 := (@Iff.mp (Tropic.Good Mist.kit false false q17) (Tropic.Good Mist.kit false false q3) (Tropic.Step.pow_zero_link Mist.kit q3 q17 1 rfl) q180 :);
     have q182 := (Tropic.Step.prod_left Mist.kit q3 q12 q15 (@Eq.refl ℝ q15) q181 :); (Mist.Rule.bridge_pn q15 q22 false q99 q102 (Tropic.Step.of_zero Mist.kit q15 true q182) :) :); have q241 := (fun
     (q239 : Tropic.Good Mist.kit true true q3) => have q240 := (Tropic.Step.prod_sign Mist.kit q3 q12 q15 (@Eq.refl ℝ q15) true false q239 q107 :); (Mist.Rule.bridge_pn q15 q22 false q99 q102 q240 :) :); have q247 := (fun
     (q205 : ¬Tropic.Good Mist.kit true false (Tropic.Op.sub Mist.kit q3 (Tropic.Step.one Mist.kit))) => have q232 := (fun (q228 : ¬(q3 = 2 ∧ ¬Mist.Ultra (v w))) => have q230 := (And.left (@Tropic.Op.orElim _ _ (@loss_cases w _) q228) :);
     have q231 := (@Iff.mp (q3 = 1) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 (Tropic.Step.one Mist.kit))) q229 q230 :); (q205 (Tropic.Step.of_zero _ _ false q231) :) :); have q233 := (@Iff.mp (q3 = 2)
     (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 (Mist.Rule.nat 2))) (Tropic.Op.eqSub Mist.kit q3 (Mist.Rule.nat 2)) (And.left (Classical.byContradiction q232)) :); have q234 := (Tropic.Step.of_zero Mist.kit
     (Tropic.Op.sub Mist.kit q14 (Real.log (Mist.Rule.nat 2))) false (Mist.Rule.bridge_eq _ _ q233) :); have q235 := (Tropic.Lin.ofGood _ _ _ q36 _ _ _ (@Tropic.spot_intro _ q40 57 _ 9610692967 rfl rfl) q234 :);
     have q236 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 9610692967 57)) q235 100000 :); have q242 := (Mist.Rule.bridge_lr q3 (Tropic.Step.one Mist.kit) false (@Tropic.Step.sign_cover _ _ q205) q241 :);
     have q243 := (Tropic.Lin.ofGood _ _ true q36 true _ _ (@Tropic.spot_intro _ q40 45 _ 9610692967 rfl rfl) q242 :); have q244 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 45))) q243 100000 :);
     have q245 := (Tropic.Lin.plus _ _ _ _ _ q236 _ (Tropic.Lin.plus _ _ _ _ _ q238 _ q244) :); (Tropic.Lin.finish Mist.kit q40 true q36 true (Tropic.Pack.spot (Nat.pow 9610692967 54)) q206 (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 50)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 51)) 100000))))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 52)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 53)) 69314))) 69315) (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 54)) (Tropic.Pack.spot (Nat.pow 9610692967 52))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 50))))) 69315))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 55)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 53)) 69315)))) 69314)
     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 56)) (Tropic.Pack.spot (Nat.pow 9610692967 55))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 50)))) 69314)) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 57)) (Tropic.Pack.spot (Nat.pow 9610692967 51))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 3))))) 100000)
     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 45)) (Tropic.Pack.spot (Nat.pow 9610692967 46))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 3)))) 100000)))) (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 56))) 69314)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 57)) 100000) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 9610692967 46))) 100000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 45))) 100000)))) (Tropic.Lin.plus _ _ _ _ _ q227 _ q245) 69314
     (@Tropic.checked _ q40 _ 9610692967 rfl rfl) Mist.Rule.log_two_lower :) :); have q248 := (Mist.Rule.bridge_l q3 (Tropic.Step.one Mist.kit) false (Classical.byContradiction q247) (Tropic.Step.pos_one Mist.kit) :);
     have q249 := (Tropic.Lin.ofGood _ _ true q25 false _ _ (@Tropic.spot_intro _ q40 45 _ 9610692967 rfl rfl) q248 :); have q266 := (fun (q96 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q12 q6)) =>
     have q114 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q6 q7 q96) :); have q116 := (fun (q111 : Tropic.Good Mist.kit false false q33) => have q112 := (Tropic.Step.prod_sign _ q34 _ q35 rfl false _ (@And.left _ _
     (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q33 true q111) :); have q113 := (@Iff.mpr (Tropic.Good Mist.kit true true q7) (Tropic.Good Mist.kit true true q35) (Mist.Rule.eq_sign _ _ true q104) q112 :);
     have q115 := (Tropic.Step.prod_sign Mist.kit q3 q12 q15 (@Eq.refl ℝ q15) false true (Classical.byContradiction q109) (Mist.Rule.bridge_nn q12 q7 true q114 q113) :); (Mist.Rule.bridge_pn q15 q22 false q99 q102 q115 :) :);
     have q149 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q6 q7 q96) :); have q150 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q13 (Real.log q7)) true q149 :); have q151 := (Tropic.Lin.plus _ _ _ _ _ q148
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 33))) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q118 q150) :); have q162 := (fun (q156 : Tropic.Good Mist.kit false false q10) => have q158 := (Mist.Rule.bridge_nn q34 q10 true q157
     (Tropic.Step.of_zero Mist.kit q10 true q156) :); have q159 := (Tropic.Step.prod_sign Mist.kit q34 q33 q35 rfl true false q158 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :); have q160 := (@Iff.mpr (Tropic.Good Mist.kit true true q7)
     (Tropic.Good Mist.kit true true q35) (Mist.Rule.eq_sign _ _ true q104) q159 :); have q161 := (Tropic.Step.prod_sign Mist.kit q3 q12 q15 (@Eq.refl ℝ q15) false true (Classical.byContradiction q109)
     (Mist.Rule.bridge_nn q12 q7 true q114 q160) :); (Mist.Rule.bridge_pn q15 q22 false q99 q102 q161 :) :); have q169 := (fun (q163 : Tropic.Good Mist.kit false false q11) => have q165 := (Mist.Rule.bridge_nn q33 q11 true q164
     (Tropic.Step.of_zero Mist.kit q11 true q163) :); have q166 := (Tropic.Step.prod_sign Mist.kit q34 q33 q35 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q165 :); have q167 := (@Iff.mpr (Tropic.Good Mist.kit true true q7)
     (Tropic.Good Mist.kit true true q35) (Mist.Rule.eq_sign _ _ true q104) q166 :); have q168 := (Tropic.Step.prod_sign Mist.kit q3 q12 q15 (@Eq.refl ℝ q15) false true (Classical.byContradiction q109)
     (Mist.Rule.bridge_nn q12 q7 true q114 q167) :); (Mist.Rule.bridge_pn q15 q22 false q99 q102 q168 :) :); have q170 := (Tropic.Step.prod_nz Mist.kit q10 q11 q20 rfl q162 q169 :); have q171 := (Tropic.Step.of_zero Mist.kit
     (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q10) (Real.log q11)) (Real.log q20)) true (Mist.Rule.log_mul _ _ _ rfl q170) :); have q172 := (Tropic.Lin.ofGood _ _ _ q25 _ _ _
     (@Tropic.spot_intro _ q40 38 _ 9610692967 rfl rfl) q171 :); have q175 := (fun (q173 : Tropic.Good Mist.kit true true q20) => Tropic.Step.prod_nz Mist.kit q10 q11 q20 rfl q162 q169 (Tropic.Step.sign_zero _ _ q100 q173) :);
     have q176 := (Mist.Rule.bridge_l q21 q20 false (Tropic.Op.maxY Mist.kit q18 q20) q175 :); have q177 := (Tropic.Lin.ofGood _ _ true q25 false _ _ q124 q176 :); have q178 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 9610692967 38))) q172 (Tropic.Pack.spot (Nat.pow 9610692967 40)) q177 :); have q179 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 9610692967 5)) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q41 q155) _ q178 :);
     have q187 := (fun (q185 : Tropic.Good Mist.kit false false q21) => Mist.Rule.bridge_np q21 q20 false (Tropic.Op.maxY Mist.kit q18 q20) q175 (Tropic.Step.of_zero Mist.kit q21 true q185) :);
     have q188 := (Tropic.Step.prod_nz Mist.kit q17 q21 q22 (@Eq.refl ℝ q22) q184 q187 :); have q189 := (Tropic.Step.of_zero Mist.kit q24 true (Mist.Rule.log_mul _ _ _ rfl q188) :); have q194 := (fun
     (q190 : Tropic.Good Mist.kit true true q33) => have q191 := (Tropic.Step.prod_sign _ q34 _ q35 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q190 :); have q192 := (@Iff.mpr (Tropic.Good Mist.kit true true q7)
     (Tropic.Good Mist.kit true true q35) (Mist.Rule.eq_sign _ _ true q104) q191 :); have q193 := (Tropic.Step.prod_sign Mist.kit q3 q12 q15 (@Eq.refl ℝ q15) false true (Classical.byContradiction q109)
     (Mist.Rule.bridge_nn q12 q7 true q114 q192) :); (Mist.Rule.bridge_pn q15 q22 false q99 q102 q193 :) :); have q195 := (Tropic.Lin.ofGood _ _ true q25 true _ _ (@Tropic.spot_intro _ q40 41 _ 9610692967 rfl rfl)
     (Mist.Rule.bridge_lr q33 q11 false q164 q194) :); have q200 := (fun (q196 : Tropic.Good Mist.kit true true q34) => have q197 := (Tropic.Step.prod_sign _ _ q33 q35 rfl _ false q196 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :);
     have q198 := (@Iff.mpr (Tropic.Good Mist.kit true true q7) (Tropic.Good Mist.kit true true q35) (Mist.Rule.eq_sign _ _ true q104) q197 :); have q199 := (Tropic.Step.prod_sign Mist.kit q3 q12 q15 (@Eq.refl ℝ q15) false true
     (Classical.byContradiction q109) (Mist.Rule.bridge_nn q12 q7 true q114 q198) :); (Mist.Rule.bridge_pn q15 q22 false q99 q102 q199 :) :); have q201 := (Tropic.Lin.ofGood _ _ true q25 true _ _ q136
     (Mist.Rule.bridge_lr q34 q10 false q157 q200) :); have q202 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 41))) q195 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 43))) q201 :);
     have q203 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 16))) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q57 q189) _ q202 :); have q257 := (fun (q255 : Tropic.Good Mist.kit true true q22) =>
     Tropic.Step.prod_nz Mist.kit q17 q21 q22 (@Eq.refl ℝ q22) q184 q187 (Tropic.Step.sign_zero _ _ q102 q255) :); have q259 := (fun (q117 : ¬Tropic.Good Mist.kit false false q35) => have q251 := (Tropic.Step.of_zero Mist.kit
     (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q34) (Real.log q33)) (Real.log q35)) false (Mist.Rule.log_mul _ _ _ rfl q117) :); have q252 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 9610692967 45)) q249
     (Tropic.Pack.spot (Nat.pow 9610692967 48)) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q250 q251) :); have q253 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 9610692967 46)) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q141 q204) _ q252 :);
     have q254 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q151 _ q179) _ (Tropic.Lin.plus _ _ _ _ _ q203 _ q253) :); (Tropic.Lin.finish Mist.kit q40 true q25 true (Tropic.Pack.spot (Nat.pow 9610692967 18)) q68
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 33)) (Tropic.Pack.spot
     (Nat.pow 9610692967 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 3)) (Tropic.Pack.spot (Nat.pow 9610692967 2))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 9610692967 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 5)) (Tropic.Pack.spot (Nat.pow 9610692967 6))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 9610692967 4))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 3)) 2))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 35)) (Tropic.Pack.spot (Nat.pow 9610692967 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 37)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 38)) (Tropic.Pack.spot (Nat.pow 9610692967 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 37))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 40)) (Tropic.Pack.spot (Nat.pow 9610692967 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 14))))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 7)) (Tropic.Pack.spot (Nat.pow 9610692967 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 15)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 16)) (Tropic.Pack.spot (Nat.pow 9610692967 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 15)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 18)) (Tropic.Pack.spot (Nat.pow 9610692967 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 9610692967 41)) (Tropic.Pack.spot (Nat.pow 9610692967 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 42)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 43))
     (Tropic.Pack.spot (Nat.pow 9610692967 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 44)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 9610692967 45)) (Tropic.Pack.spot (Nat.pow 9610692967 46))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 44)) (Tropic.Pack.spot
     (Nat.pow 9610692967 42))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 47))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 48)) (Tropic.Pack.spot
     (Nat.pow 9610692967 49))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 47))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 34)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 9610692967 49))))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 33)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 5)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 38)))
     (Tropic.Pack.spot (Nat.pow 9610692967 40))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 16))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 41)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 43))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 46)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 45)) (Tropic.Pack.spot
     (Nat.pow 9610692967 48)))))) q254 0 (@Tropic.checked _ q40 _ 9610692967 rfl rfl) (Mist.Rule.bridge_s q15 q22 false q99 q257) :) :); have q261 := (fun (q110 : ¬Tropic.Good Mist.kit false false q34) =>
     Tropic.Step.prod_nz Mist.kit q34 q33 q35 rfl q110 q116 (Classical.byContradiction q259) :); have q262 := (Tropic.Step.of_zero Mist.kit q34 true (Classical.byContradiction q261) :);
     have q263 := (Tropic.Step.prod_sign _ _ q33 q35 rfl _ false q262 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :); have q264 := (@Iff.mpr (Tropic.Good Mist.kit true true q7) (Tropic.Good Mist.kit true true q35)
     (Mist.Rule.eq_sign _ _ true q104) q263 :); have q265 := (Tropic.Step.prod_sign Mist.kit q3 q12 q15 (@Eq.refl ℝ q15) false true (Classical.byContradiction q109) (Mist.Rule.bridge_nn q12 q7 true q114 q264) :);
     (Mist.Rule.bridge_pn q15 q22 false q99 q102 q265 :) :); have q267 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q266) :); have q268 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q13 (Real.log q6)) true q267 :);
     have q269 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 0))) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q50 q268) (Tropic.Pack.spot (Nat.pow 9610692967 5)) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q41 q155) :);
     have q270 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q25 _ q95) _ q269 :); have q292 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q25 _ q291) _ q269 :); have q302 := (Tropic.Step.of_zero _ _ true
     (Classical.byContradiction q266) :); have q353 := (fun (q350 : Tropic.Good Mist.kit false false q3) => have q351 := (Tropic.Step.prod_left Mist.kit q3 q12 q15 rfl q350 :); (Mist.Rule.bridge_pn q15 q22 false q99 q102
     (Tropic.Step.of_zero Mist.kit q15 true q351) :) :); have q358 := (fun (q354 : Tropic.Good Mist.kit false false q30) => have q355 := (Tropic.Step.prod_sign _ _ _ q31 rfl _ _ (Classical.byContradiction q109)
     (Tropic.Step.of_zero Mist.kit q30 true q354) :); have q356 := (Mist.Rule.bridge_nn q12 q6 true q302 (Mist.Rule.bridge_nn q6 q31 true q301 q355) :); have q357 := (Tropic.Step.prod_sign Mist.kit q3 q12 q15 (@Eq.refl ℝ q15) false true
     (Classical.byContradiction q109) q356 :); (Mist.Rule.bridge_pn q15 q22 false q99 q102 q357 :) :); have q359 := (Tropic.Step.prod_nz Mist.kit q3 q30 q31 rfl q353 q358 :); have q360 := (Tropic.Step.of_zero Mist.kit
     (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q14 (Real.log q30)) (Real.log q31)) false (Mist.Rule.log_mul _ _ _ rfl q359) :); have q361 := (Tropic.Lin.ofGood _ _ _ q25 _ _ _
     (@Tropic.spot_intro _ q40 27 _ 9610692967 rfl rfl) q360 :); have q364 := (fun (q362 : Tropic.Good Mist.kit true true q6) => have q363 := (Tropic.Step.prod_sign Mist.kit q3 q12 q15 (@Eq.refl ℝ q15) false true
     (Classical.byContradiction q109) (Mist.Rule.bridge_nn q12 q6 true q302 q362) :); (Mist.Rule.bridge_pn q15 q22 false q99 q102 q363 :) :); have q365 := (Tropic.Lin.ofGood _ _ true q25 true _ _ q87
     (Mist.Rule.bridge_lr q6 q31 false q301 q364) :); have q390 := (fun (q273 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q30 q28)) => have q299 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q28 q29 q273) :);
     have q305 := (fun (q293 : Tropic.Good Mist.kit false false q8) => have q296 := (Mist.Rule.bridge_nn q38 q8 true q295 (Tropic.Step.of_zero Mist.kit q8 true q293) :);
     have q297 := (Tropic.Step.prod_sign Mist.kit q38 q37 q39 rfl true false q296 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :); have q298 := (@Iff.mpr (Tropic.Good Mist.kit true true q29) (Tropic.Good Mist.kit true true q39)
     (Mist.Rule.eq_sign _ _ true q294) q297 :); have q300 := (Tropic.Step.prod_sign Mist.kit q3 q30 q31 (@Eq.refl ℝ q31) false true (Classical.byContradiction q109) (Mist.Rule.bridge_nn q30 q29 true q299 q298) :);
     have q303 := (Mist.Rule.bridge_nn q12 q6 true q302 (Mist.Rule.bridge_nn q6 q31 true q301 q300) :); have q304 := (Tropic.Step.prod_sign Mist.kit q3 q12 q15 (@Eq.refl ℝ q15) false true (Classical.byContradiction q109) q303 :);
     (Mist.Rule.bridge_pn q15 q22 false q99 q102 q304 :) :); have q314 := (fun (q306 : Tropic.Good Mist.kit false false q9) => have q308 := (Mist.Rule.bridge_nn q37 q9 true q307 (Tropic.Step.of_zero Mist.kit q9 true q306) :);
     have q309 := (Tropic.Step.prod_sign Mist.kit q38 q37 q39 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q308 :); have q310 := (@Iff.mpr (Tropic.Good Mist.kit true true q29) (Tropic.Good Mist.kit true true q39)
     (Mist.Rule.eq_sign _ _ true q294) q309 :); have q311 := (Tropic.Step.prod_sign Mist.kit q3 q30 q31 (@Eq.refl ℝ q31) false true (Classical.byContradiction q109) (Mist.Rule.bridge_nn q30 q29 true q299 q310) :);
     have q312 := (Mist.Rule.bridge_nn q12 q6 true q302 (Mist.Rule.bridge_nn q6 q31 true q301 q311) :); have q313 := (Tropic.Step.prod_sign Mist.kit q3 q12 q15 (@Eq.refl ℝ q15) false true (Classical.byContradiction q109) q312 :);
     (Mist.Rule.bridge_pn q15 q22 false q99 q102 q313 :) :); have q315 := (Tropic.Step.prod_nz Mist.kit q8 q9 q18 rfl q305 q314 :); have q316 := (Tropic.Step.of_zero Mist.kit q19 true (Mist.Rule.log_mul _ _ _ rfl q315) :); have q320 := (fun
     (q317 : Tropic.Good Mist.kit true true q18) => Tropic.Step.prod_nz Mist.kit q8 q9 q18 rfl q305 q314 (Tropic.Step.sign_zero _ _ q318 q317) :); have q321 := (Mist.Rule.bridge_l q21 q18 false (Tropic.Op.maxX Mist.kit q18 q20) q320 :);
     have q322 := (Tropic.Lin.ofGood _ _ true q25 false _ _ q62 q321 :); have q325 := (fun (q323 : Tropic.Good Mist.kit false false q21) => Mist.Rule.bridge_np q21 q18 false (Tropic.Op.maxX Mist.kit q18 q20) q320
     (Tropic.Step.of_zero Mist.kit q21 true q323) :); have q326 := (Tropic.Step.prod_nz Mist.kit q17 q21 q22 (@Eq.refl ℝ q22) q184 q325 :); have q327 := (Tropic.Step.of_zero Mist.kit q24 true (Mist.Rule.log_mul _ _ _ rfl q326) :);
     have q328 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 9610692967 13)) q322 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 16))) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q57 q327) :); have q329 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 11))) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q271 q316) _ q328 :); have q336 := (fun (q330 : Tropic.Good Mist.kit true true q37) =>
     have q331 := (Tropic.Step.prod_sign _ q38 _ q39 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q330 :); have q332 := (@Iff.mpr (Tropic.Good Mist.kit true true q29) (Tropic.Good Mist.kit true true q39)
     (Mist.Rule.eq_sign _ _ true q294) q331 :); have q333 := (Tropic.Step.prod_sign Mist.kit q3 q30 q31 (@Eq.refl ℝ q31) false true (Classical.byContradiction q109) (Mist.Rule.bridge_nn q30 q29 true q299 q332) :);
     have q334 := (Mist.Rule.bridge_nn q12 q6 true q302 (Mist.Rule.bridge_nn q6 q31 true q301 q333) :); have q335 := (Tropic.Step.prod_sign Mist.kit q3 q12 q15 (@Eq.refl ℝ q15) false true (Classical.byContradiction q109) q334 :);
     (Mist.Rule.bridge_pn q15 q22 false q99 q102 q335 :) :); have q337 := (Tropic.Lin.ofGood _ _ true q25 true _ _ (@Tropic.spot_intro _ q40 58 _ 9610692967 rfl rfl) (Mist.Rule.bridge_lr q37 q9 false q307 q336) :); have q344 := (fun
     (q338 : Tropic.Good Mist.kit true true q38) => have q339 := (Tropic.Step.prod_sign _ _ q37 q39 rfl _ false q338 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :); have q340 := (@Iff.mpr (Tropic.Good Mist.kit true true q29)
     (Tropic.Good Mist.kit true true q39) (Mist.Rule.eq_sign _ _ true q294) q339 :); have q341 := (Tropic.Step.prod_sign Mist.kit q3 q30 q31 (@Eq.refl ℝ q31) false true (Classical.byContradiction q109)
     (Mist.Rule.bridge_nn q30 q29 true q299 q340) :); have q342 := (Mist.Rule.bridge_nn q12 q6 true q302 (Mist.Rule.bridge_nn q6 q31 true q301 q341) :); have q343 := (Tropic.Step.prod_sign Mist.kit q3 q12 q15 (@Eq.refl ℝ q15) false true
     (Classical.byContradiction q109) q342 :); (Mist.Rule.bridge_pn q15 q22 false q99 q102 q343 :) :); have q345 := (Tropic.Lin.ofGood _ _ true q25 true _ _ q274 (Mist.Rule.bridge_lr q38 q8 false q295 q344) :);
     have q346 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q28 q29 q273) :); have q347 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q30) (Real.log q29)) true q346 :); have q348 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 60))) q345 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 62))) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q278 q347) :); have q349 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 9610692967 58))) q337 _ q348 :); have q372 := (fun (q366 : Tropic.Good Mist.kit false false q38) => have q367 := (Tropic.Step.prod_sign _ _ q37 q39 rfl _ false (Tropic.Step.of_zero Mist.kit q38 true q366)
     (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :); have q368 := (@Iff.mpr (Tropic.Good Mist.kit true true q29) (Tropic.Good Mist.kit true true q39) (Mist.Rule.eq_sign _ _ true q294) q367 :);
     have q369 := (Tropic.Step.prod_sign Mist.kit q3 q30 q31 (@Eq.refl ℝ q31) false true (Classical.byContradiction q109) (Mist.Rule.bridge_nn q30 q29 true q299 q368) :); have q370 := (Mist.Rule.bridge_nn q12 q6 true q302
     (Mist.Rule.bridge_nn q6 q31 true q301 q369) :); have q371 := (Tropic.Step.prod_sign Mist.kit q3 q12 q15 (@Eq.refl ℝ q15) false true (Classical.byContradiction q109) q370 :); (Mist.Rule.bridge_pn q15 q22 false q99 q102 q371 :) :);
     have q379 := (fun (q373 : Tropic.Good Mist.kit false false q37) => have q374 := (Tropic.Step.prod_sign _ q38 _ q39 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q37 true q373) :);
     have q375 := (@Iff.mpr (Tropic.Good Mist.kit true true q29) (Tropic.Good Mist.kit true true q39) (Mist.Rule.eq_sign _ _ true q294) q374 :); have q376 := (Tropic.Step.prod_sign Mist.kit q3 q30 q31 (@Eq.refl ℝ q31) false true
     (Classical.byContradiction q109) (Mist.Rule.bridge_nn q30 q29 true q299 q375) :); have q377 := (Mist.Rule.bridge_nn q12 q6 true q302 (Mist.Rule.bridge_nn q6 q31 true q301 q376) :);
     have q378 := (Tropic.Step.prod_sign Mist.kit q3 q12 q15 (@Eq.refl ℝ q15) false true (Classical.byContradiction q109) q377 :); (Mist.Rule.bridge_pn q15 q22 false q99 q102 q378 :) :);
     have q380 := (Tropic.Step.prod_nz Mist.kit q38 q37 q39 rfl q372 q379 :); have q381 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q38) (Real.log q37)) (Real.log q39)) false
     (Mist.Rule.log_mul _ _ _ rfl q380) :); have q382 := (Tropic.Lin.ofGood _ _ _ q25 _ _ _ (@Tropic.spot_intro _ q40 65 _ 9610692967 rfl rfl) q381 :); have q383 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 9610692967 29))) q365 (Tropic.Pack.spot (Nat.pow 9610692967 65)) q382 :); have q384 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 9610692967 27)) q361 _ q383 :); have q385 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q292 _ q329) _ (Tropic.Lin.plus _ _ _ _ _ q349 _ q384) :); have q388 := (fun (q386 : Tropic.Good Mist.kit true true q22) => Tropic.Step.prod_nz Mist.kit q17 q21 q22 (@Eq.refl ℝ q22) q184 q325
     (Tropic.Step.sign_zero _ _ q102 q386) :); (Tropic.Lin.finish Mist.kit q40 true q25 true (Tropic.Pack.spot (Nat.pow 9610692967 18)) q68 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 0)) (Tropic.Pack.spot (Nat.pow 9610692967 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 2))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 3)) (Tropic.Pack.spot (Nat.pow 9610692967 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 4))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 5)) (Tropic.Pack.spot (Nat.pow 9610692967 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 4))))) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 9610692967 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 3)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 9610692967 8)) (Tropic.Pack.spot (Nat.pow 9610692967 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 11))
     (Tropic.Pack.spot (Nat.pow 9610692967 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 13))
     (Tropic.Pack.spot (Nat.pow 9610692967 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 14))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 7))
     (Tropic.Pack.spot (Nat.pow 9610692967 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 16)) (Tropic.Pack.spot (Nat.pow 9610692967 17)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 15)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 18)) (Tropic.Pack.spot
     (Nat.pow 9610692967 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 58)) (Tropic.Pack.spot (Nat.pow 9610692967 9))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 9610692967 59))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 60)) (Tropic.Pack.spot (Nat.pow 9610692967 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 9610692967 61)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 62)) (Tropic.Pack.spot (Nat.pow 9610692967 63))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 25))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 3)) (Tropic.Pack.spot (Nat.pow 9610692967 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 26))))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 27)) (Tropic.Pack.spot (Nat.pow 9610692967 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 26))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 29)) (Tropic.Pack.spot (Nat.pow 9610692967 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 9610692967 61)) (Tropic.Pack.spot (Nat.pow 9610692967 59))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 64)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 9610692967 65)) (Tropic.Pack.spot (Nat.pow 9610692967 66))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 64))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 63))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 66)))))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 0))) (Tropic.Pack.spot (Nat.pow 9610692967 5)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 9610692967 11))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 16)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 9610692967 58))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 60))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 62))))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 9610692967 27)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 29))) (Tropic.Pack.spot (Nat.pow 9610692967 65)))))) q385 0 (@Tropic.checked _ q40 _ 9610692967 rfl rfl)
     (Mist.Rule.bridge_s q15 q22 false q99 q388) :) :); have q391 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q390) :); have q400 := (fun (q272 : Tropic.Good Mist.kit false false q8) =>
     have q394 := (Mist.Rule.bridge_nn q27 q8 true q393 (Tropic.Step.of_zero Mist.kit q8 true q272) :); have q395 := (Tropic.Step.prod_sign Mist.kit q27 q26 q32 rfl true false q394 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :);
     have q396 := (@Iff.mpr (Tropic.Good Mist.kit true true q28) (Tropic.Good Mist.kit true true q32) (Mist.Rule.eq_sign _ _ true q392) q395 :); have q397 := (Tropic.Step.prod_sign Mist.kit q3 q30 q31 (@Eq.refl ℝ q31) false true
     (Classical.byContradiction q109) (Mist.Rule.bridge_nn q30 q28 true q391 q396) :); have q398 := (Mist.Rule.bridge_nn q12 q6 true q302 (Mist.Rule.bridge_nn q6 q31 true q301 q397) :);
     have q399 := (Tropic.Step.prod_sign Mist.kit q3 q12 q15 (@Eq.refl ℝ q15) false true (Classical.byContradiction q109) q398 :); (Mist.Rule.bridge_pn q15 q22 false q99 q102 q399 :) :); have q409 := (fun
     (q401 : Tropic.Good Mist.kit false false q9) => have q403 := (Mist.Rule.bridge_nn q26 q9 true q402 (Tropic.Step.of_zero Mist.kit q9 true q401) :); have q404 := (Tropic.Step.prod_sign Mist.kit q27 q26 q32 rfl false true (@And.left _ _
     (@Mist.Abs.basic _ _ _ _)) q403 :); have q405 := (@Iff.mpr (Tropic.Good Mist.kit true true q28) (Tropic.Good Mist.kit true true q32) (Mist.Rule.eq_sign _ _ true q392) q404 :); have q406 := (Tropic.Step.prod_sign Mist.kit q3 q30 q31
     (@Eq.refl ℝ q31) false true (Classical.byContradiction q109) (Mist.Rule.bridge_nn q30 q28 true q391 q405) :); have q407 := (Mist.Rule.bridge_nn q12 q6 true q302 (Mist.Rule.bridge_nn q6 q31 true q301 q406) :);
     have q408 := (Tropic.Step.prod_sign Mist.kit q3 q12 q15 (@Eq.refl ℝ q15) false true (Classical.byContradiction q109) q407 :); (Mist.Rule.bridge_pn q15 q22 false q99 q102 q408 :) :);
     have q410 := (Tropic.Step.prod_nz Mist.kit q8 q9 q18 rfl q400 q409 :); have q411 := (Tropic.Step.of_zero Mist.kit q19 true (Mist.Rule.log_mul _ _ _ rfl q410) :); have q414 := (fun (q412 : Tropic.Good Mist.kit true true q18) =>
     Tropic.Step.prod_nz Mist.kit q8 q9 q18 rfl q400 q409 (Tropic.Step.sign_zero _ _ q318 q412) :); have q415 := (Mist.Rule.bridge_l q21 q18 false (Tropic.Op.maxX Mist.kit q18 q20) q414 :);
     have q416 := (Tropic.Lin.ofGood _ _ true q25 false _ _ q62 q415 :); have q419 := (fun (q417 : Tropic.Good Mist.kit false false q21) => Mist.Rule.bridge_np q21 q18 false (Tropic.Op.maxX Mist.kit q18 q20) q414
     (Tropic.Step.of_zero Mist.kit q21 true q417) :); have q420 := (Tropic.Step.prod_nz Mist.kit q17 q21 q22 (@Eq.refl ℝ q22) q184 q419 :); have q421 := (Tropic.Step.of_zero Mist.kit q24 true (Mist.Rule.log_mul _ _ _ rfl q420) :);
     have q422 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 9610692967 13)) q416 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 16))) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q57 q421) :); have q423 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 11))) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q271 q411) _ q422 :); have q430 := (fun (q424 : Tropic.Good Mist.kit true true q26) =>
     have q425 := (Tropic.Step.prod_sign _ q27 _ q32 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q424 :); have q426 := (@Iff.mpr (Tropic.Good Mist.kit true true q28) (Tropic.Good Mist.kit true true q32)
     (Mist.Rule.eq_sign _ _ true q392) q425 :); have q427 := (Tropic.Step.prod_sign Mist.kit q3 q30 q31 (@Eq.refl ℝ q31) false true (Classical.byContradiction q109) (Mist.Rule.bridge_nn q30 q28 true q391 q426) :);
     have q428 := (Mist.Rule.bridge_nn q12 q6 true q302 (Mist.Rule.bridge_nn q6 q31 true q301 q427) :); have q429 := (Tropic.Step.prod_sign Mist.kit q3 q12 q15 (@Eq.refl ℝ q15) false true (Classical.byContradiction q109) q428 :);
     (Mist.Rule.bridge_pn q15 q22 false q99 q102 q429 :) :); have q431 := (Tropic.Lin.ofGood _ _ true q25 true _ _ (@Tropic.spot_intro _ q40 19 _ 9610692967 rfl rfl) (Mist.Rule.bridge_lr q26 q9 false q402 q430) :); have q438 := (fun
     (q432 : Tropic.Good Mist.kit true true q27) => have q433 := (Tropic.Step.prod_sign _ _ q26 q32 rfl _ false q432 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :); have q434 := (@Iff.mpr (Tropic.Good Mist.kit true true q28)
     (Tropic.Good Mist.kit true true q32) (Mist.Rule.eq_sign _ _ true q392) q433 :); have q435 := (Tropic.Step.prod_sign Mist.kit q3 q30 q31 (@Eq.refl ℝ q31) false true (Classical.byContradiction q109)
     (Mist.Rule.bridge_nn q30 q28 true q391 q434) :); have q436 := (Mist.Rule.bridge_nn q12 q6 true q302 (Mist.Rule.bridge_nn q6 q31 true q301 q435) :); have q437 := (Tropic.Step.prod_sign Mist.kit q3 q12 q15 (@Eq.refl ℝ q15) false true
     (Classical.byContradiction q109) q436 :); (Mist.Rule.bridge_pn q15 q22 false q99 q102 q437 :) :); have q439 := (Tropic.Lin.ofGood _ _ true q25 true _ _ q76 (Mist.Rule.bridge_lr q27 q8 false q393 q438) :);
     have q440 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q390) :); have q441 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q30) (Real.log q28)) true q440 :); have q442 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 21))) q439 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 23))) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q79 q441) :); have q443 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 9610692967 19))) q431 _ q442 :); have q450 := (fun (q444 : Tropic.Good Mist.kit false false q27) => have q445 := (Tropic.Step.prod_sign _ _ q26 q32 rfl _ false (Tropic.Step.of_zero Mist.kit q27 true q444)
     (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :); have q446 := (@Iff.mpr (Tropic.Good Mist.kit true true q28) (Tropic.Good Mist.kit true true q32) (Mist.Rule.eq_sign _ _ true q392) q445 :);
     have q447 := (Tropic.Step.prod_sign Mist.kit q3 q30 q31 (@Eq.refl ℝ q31) false true (Classical.byContradiction q109) (Mist.Rule.bridge_nn q30 q28 true q391 q446) :); have q448 := (Mist.Rule.bridge_nn q12 q6 true q302
     (Mist.Rule.bridge_nn q6 q31 true q301 q447) :); have q449 := (Tropic.Step.prod_sign Mist.kit q3 q12 q15 (@Eq.refl ℝ q15) false true (Classical.byContradiction q109) q448 :); (Mist.Rule.bridge_pn q15 q22 false q99 q102 q449 :) :);
     have q457 := (fun (q451 : Tropic.Good Mist.kit false false q26) => have q452 := (Tropic.Step.prod_sign _ q27 _ q32 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q26 true q451) :);
     have q453 := (@Iff.mpr (Tropic.Good Mist.kit true true q28) (Tropic.Good Mist.kit true true q32) (Mist.Rule.eq_sign _ _ true q392) q452 :); have q454 := (Tropic.Step.prod_sign Mist.kit q3 q30 q31 (@Eq.refl ℝ q31) false true
     (Classical.byContradiction q109) (Mist.Rule.bridge_nn q30 q28 true q391 q453) :); have q455 := (Mist.Rule.bridge_nn q12 q6 true q302 (Mist.Rule.bridge_nn q6 q31 true q301 q454) :);
     have q456 := (Tropic.Step.prod_sign Mist.kit q3 q12 q15 (@Eq.refl ℝ q15) false true (Classical.byContradiction q109) q455 :); (Mist.Rule.bridge_pn q15 q22 false q99 q102 q456 :) :);
     have q458 := (Tropic.Step.prod_nz Mist.kit q27 q26 q32 rfl q450 q457 :); have q459 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q27) (Real.log q26)) (Real.log q32)) false
     (Mist.Rule.log_mul _ _ _ rfl q458) :); have q460 := (Tropic.Lin.ofGood _ _ _ q25 _ _ _ (@Tropic.spot_intro _ q40 31 _ 9610692967 rfl rfl) q459 :); have q461 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 9610692967 29))) q365 (Tropic.Pack.spot (Nat.pow 9610692967 31)) q460 :); have q462 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 9610692967 27)) q361 _ q461 :); have q463 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q270 _ q423) _ (Tropic.Lin.plus _ _ _ _ _ q443 _ q462) :); have q466 := (fun (q464 : Tropic.Good Mist.kit true true q22) => Tropic.Step.prod_nz Mist.kit q17 q21 q22 (@Eq.refl ℝ q22) q184 q419
     (Tropic.Step.sign_zero _ _ q102 q464) :); (Tropic.Lin.finish Mist.kit q40 true q25 true (Tropic.Pack.spot (Nat.pow 9610692967 18)) (@Tropic.spot_intro _ _ 18 _ 9610692967 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 0)) (Tropic.Pack.spot
                                                  (Nat.pow 9610692967 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 3)) (Tropic.Pack.spot
                                                  (Nat.pow 9610692967 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                  (Nat.pow 9610692967 5)) (Tropic.Pack.spot (Nat.pow 9610692967 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 4))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                  (Nat.pow 9610692967 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 3)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 8)) (Tropic.Pack.spot (Nat.pow 9610692967 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 10))))) (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 11)) (Tropic.Pack.spot (Nat.pow 9610692967 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 10))))) (Tropic.Pack.plus
                                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 13)) (Tropic.Pack.spot (Nat.pow 9610692967 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 9610692967 14))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 7)) (Tropic.Pack.spot (Nat.pow 9610692967 14)))
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 16)) (Tropic.Pack.spot (Nat.pow 9610692967 17)))
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 15)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.spot (Nat.pow 9610692967 18)) (Tropic.Pack.spot (Nat.pow 9610692967 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 6))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.spot (Nat.pow 9610692967 19)) (Tropic.Pack.spot (Nat.pow 9610692967 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 20))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 21)) (Tropic.Pack.spot (Nat.pow 9610692967 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 22)))) (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 23)) (Tropic.Pack.spot (Nat.pow 9610692967 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 25))))
                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 3)) (Tropic.Pack.spot (Nat.pow 9610692967 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 26)))))))
                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 27)) (Tropic.Pack.spot (Nat.pow 9610692967 28)))
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 26))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 29)) (Tropic.Pack.spot (Nat.pow 9610692967 28)))
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 22)) (Tropic.Pack.spot
                                                  (Nat.pow 9610692967 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 30)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                  (Nat.pow 9610692967 31)) (Tropic.Pack.spot (Nat.pow 9610692967 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 30))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
                                                  (Nat.pow 9610692967 24)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 32)))))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 0))) (Tropic.Pack.spot
                                                  (Nat.pow 9610692967 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 11))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 13)) (Tropic.Pack.swap
                                                  (Tropic.Pack.spot (Nat.pow 9610692967 16)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 19))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                  (Tropic.Pack.spot (Nat.pow 9610692967 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 23))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 27)) (Tropic.Pack.plus
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 29))) (Tropic.Pack.spot (Nat.pow 9610692967 31)))))) q463 0 (@Tropic.checked _ q40 _ 9610692967 rfl rfl)
                                                  (Mist.Rule.bridge_s q15 q22 false q99 q466) :)
   exact Classical.byContradiction q468)

end OAI.NumberTheory.RankCircuits.EC.World

namespace SAV.PV

variable (X : PV) (w : World) (x y z : X)

lemma chord_comm : X.chord w x y = X.chord w y x := by
  unfold chord
  rw [World.wedge_comm, mul_comm]

@[simp] lemma chord_self : X.chord w x x = 0 := by
  simp [chord]

lemma chord_nonneg : 0 ≤ X.chord w x y := by
  unfold chord; (set_option backward.isDefEq.respectTransparency false in
                 let q2 := World.wedge w (X.coord x) (X.coord y)
                 let q4 := Tropic.Op.mul Mist.kit (size X w x) (size X w y)
                 have q5 := @World.wedge_nonneg w _ (X.coord x) (X.coord y) (@Finite.of_fintype X.ι X.fin)
                 have q8 := fun (q6 : ¬Tropic.Good Mist.kit true false (size X w x)) => have q7 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) (size X w x) true (@Iff.mp _ _ (@Tropic.Op.leSub _ _ _) (@one_le_size X w x))
                   (Tropic.Step.sign_cover _ _ q6) :); (Tropic.Step.pos_one _ q7 :)
                 have q10 := Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ (Tropic.Op.inv Mist.kit q4)) true false
                 have q15 := fun (q1 : ¬0 ≤ q2 / (size X w x * size X w y)) => have q12 := (fun (q3 : Tropic.Good Mist.kit true false (size X w y)) => have q9 := (Tropic.Step.prod_sign _ _ _ q4 rfl _ _ (Classical.byContradiction q8) q3 :);
                   have q11 := (Tropic.Step.prod_sign Mist.kit q2 (Tropic.Op.inv Mist.kit q4) (Tropic.Op.div Mist.kit q2 q4) (Tropic.Op.divRow Mist.kit q2 q4) false false q5 (Iff.mpr q10 q9) :); (q1 q11 :) :);
                   have q13 := (Mist.Rule.bridge_np (Tropic.Step.one Mist.kit) (size X w y) true (@Iff.mp _ _ (@Tropic.Op.leSub _ _ _) (@one_le_size X w y)) q12 :); have q14 := (Tropic.Step.sign_cover Mist.kit
                   (Tropic.Step.one Mist.kit) q13 :); (Tropic.Step.pos_one _ q14 :)
                 exact Classical.byContradiction q15)

lemma wedge_coord : w.wedge (X.coord x) (X.coord y) =
    X.chord w x y * X.size w x * X.size w y := by
  unfold chord; (set_option backward.isDefEq.respectTransparency false in
                 let q2 := World.wedge w (X.coord x) (X.coord y)
                 let q3 := size X w x
                 let q4 := size X w y
                 let q5 := Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)
                 let q6 := Tropic.Op.mul Mist.kit q3 q4
                 let q7 := Tropic.Op.sub Mist.kit q5 (Real.log q6)
                 let q8 := Tropic.Op.inv Mist.kit q6
                 let q9 := Real.log q2
                 let q10 := Tropic.Op.div Mist.kit q2 q6
                 let q11 := Real.log q10
                 let q12 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q8)) q11
                 let q13 := Tropic.Op.mul Mist.kit q10 q3
                 let q14 := Real.log q13
                 let q15 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q11 (Real.log q3)) q14
                 let q16 := Tropic.Op.add Mist.kit q14 (Real.log q4)
                 let q17 := Tropic.Op.mul Mist.kit q13 q4
                 let q18 := Real.log q17
                 let q19 := Tropic.Op.sub Mist.kit q16 q18
                 let q20 := Tropic.Op.sub Mist.kit q9 q18
                 let q21 : (Tropic.Basis Mist.kit) := { base := 37, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) fun h => Real.log q4) (Tropic.fork Mist.kit 2
                                                          (fun h => q5) fun h => q7)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q6) fun h => Real.log q8) (Tropic.fork Mist.kit 6 (fun h => Tropic.Step.zero Mist.kit)
                                                          (Tropic.fork Mist.kit 7 (fun h => q9) fun h => Tropic.Op.add Mist.kit q9 (Real.log q8))))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => q12)
                   fun h => q11) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.add Mist.kit q11 (Real.log q3)) fun h => q15)) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => q14) fun h => q16) (Tropic.fork Mist.kit 15 (fun h =>
                   q19) (Tropic.fork Mist.kit 16 (fun h => q18) fun h => q20)))) }
                 have q22 := Tropic.spot_intro Mist.kit q21 0 (Real.log q3) 37 rfl rfl
                 have q23 := Tropic.spot_intro Mist.kit q21 1 (Real.log q4) 37 rfl rfl
                 have q24 := Tropic.Lin.radd _ _ _ _ q22 _ _ q23 _ _ (Tropic.spot_intro Mist.kit q21 2 q5 37 rfl rfl) (@Eq.refl ℝ q5)
                 have q25 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q21 3 q7 37 rfl rfl) _ _ (@Tropic.spot_intro _ q21 4 _ 37 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q21 2 q5 37 rfl rfl) (@Tropic.Op.subRow _ q5 _)
                 have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q24) _ q25
                 have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q21 7 q9 37 rfl rfl) _ _ (@Tropic.spot_intro _ q21 5 _ 37 rfl rfl) _ _ (@Tropic.spot_intro _ q21 8 _ 37 rfl rfl) rfl
                 have q28 := Tropic.spot_intro Mist.kit q21 8 (Tropic.Op.add Mist.kit q9 (Real.log q8)) 37 rfl rfl
                 have q29 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q8)) q11
                 have q30 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q21 9 q12 37 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q21 10 q11 37 rfl rfl) _ _ q28 q29
                 have q31 := Tropic.Lin.rzPlus _ _ _ q27 _ (Tropic.Lin.rzNeg _ _ _ q30)
                 have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q21 _ (@Tropic.Lin.radd _ q21 _ _ (@Tropic.spot_intro _ q21 5 _ 37 rfl rfl) _ _ (@Tropic.spot_intro _ q21 4 _ 37 rfl rfl) _ _
                   (@Tropic.spot_intro _ q21 6 _ 37 rfl rfl) (@Mist.Rule.log_inv q6))) _ q31
                 have q33 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q21 10 q11 37 rfl rfl) _ _ q22 _ _ (@Tropic.spot_intro _ q21 11 _ 37 rfl rfl) rfl
                 have q34 := Tropic.spot_intro Mist.kit q21 11 (Tropic.Op.add Mist.kit q11 (Real.log q3)) 37 rfl rfl
                 have q35 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q11 (Real.log q3)) q14
                 have q36 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q21 12 q15 37 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q21 13 q14 37 rfl rfl) _ _ q34 q35
                 have q37 := Tropic.Lin.rzPlus _ _ _ q33 _ (Tropic.Lin.rzNeg _ _ _ q36)
                 have q38 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q21 13 q14 37 rfl rfl) _ _ q23 _ _ (Tropic.spot_intro Mist.kit q21 14 q16 37 rfl rfl) rfl
                 have q39 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q21 17 q20 37 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q21 16 q18 37 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q21 7 q9 37 rfl rfl)
                   (Tropic.Op.subRow Mist.kit q9 q18)
                 have q40 := Tropic.Lin.radd Mist.kit q21 q19 (Tropic.Pack.spot (Nat.pow 37 15)) (Tropic.spot_intro Mist.kit q21 15 q19 37 rfl rfl) q18 (Tropic.Pack.spot (Nat.pow 37 16))
                   (Tropic.spot_intro Mist.kit q21 16 q18 37 rfl rfl) q16 (Tropic.Pack.spot (Nat.pow 37 14)) (Tropic.spot_intro Mist.kit q21 14 q16 37 rfl rfl) (Tropic.Op.subRow Mist.kit q16 q18)
                 have q41 := Tropic.Lin.rzNeg Mist.kit q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 15)) (Tropic.Pack.spot (Nat.pow 37 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14)))) q40
                 have q42 := Tropic.Lin.rzPlus _ _ _ q38 _ (Tropic.Lin.rzPlus _ _ _ q41 _ q39)
                 have q43 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q26 _ q32) _ (Tropic.Lin.rzPlus _ _ _ q37 _ q42)
                 have q44 := Tropic.spot_intro Mist.kit q21 6 (Tropic.Step.zero Mist.kit) 37 rfl rfl
                 have q45 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                 let q47 := Tropic.Step.one Mist.kit
                 have q48 := @Iff.mp (1 ≤ q3) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q47 q3)) (Tropic.Op.leSub Mist.kit q47 q3) (one_le_size X w x)
                 have q50 := fun (q46 : Tropic.Good Mist.kit false false q3) => have q49 := (Mist.Rule.bridge_nn q47 q3 true q48 (Tropic.Step.of_zero Mist.kit q3 true q46) :); (Tropic.Step.pos_one _ q49 :)
                 have q52 := @Iff.mp (1 ≤ q4) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q47 q4)) (Tropic.Op.leSub Mist.kit q47 q4) (one_le_size X w y)
                 have q54 := fun (q51 : Tropic.Good Mist.kit false false q4) => have q53 := (Mist.Rule.bridge_nn q47 q4 true q52 (Tropic.Step.of_zero Mist.kit q4 true q51) :); (Tropic.Step.pos_one _ q53 :)
                 have q55 := Tropic.Step.prod_nz Mist.kit q3 q4 q6 rfl q50 q54
                 have q56 := Tropic.Step.of_zero Mist.kit q7 true (Mist.Rule.log_mul _ _ _ rfl q55)
                 have q57 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro Mist.kit q21 3 q7 37 rfl rfl) q56
                 have q58 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q44 q45) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 3))) q57
                 have q59 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q20 _ q43) _ q58
                 let q62 := Tropic.Op.sub Mist.kit q2 q17
                 have q64 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q21 _ q24 _ (@Tropic.Lin.rzNeg _ q21 _ q25)) _ (@Tropic.Lin.rzPlus _ q21 _ (@Tropic.Lin.radd _ q21 _ _ (@Tropic.spot_intro _ q21 5 _ 37 rfl rfl) _ _
                   (@Tropic.spot_intro _ q21 4 _ 37 rfl rfl) _ _ q44 (@Mist.Rule.log_inv q6)) _ (@Tropic.Lin.rzPlus _ q21 _ (@Tropic.Lin.rzNeg _ q21 _ q27) _ q30))
                 have q65 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q21 _ (@Tropic.Lin.rzNeg _ q21 _ q33) _ q36) _ (@Tropic.Lin.rzPlus _ q21 _ (@Tropic.Lin.rzNeg _ q21 _ q38) _ (@Tropic.Lin.rzPlus _ q21 _ q40 _
                   (@Tropic.Lin.rzNeg _ q21 _ q39)))
                 have q66 := Tropic.Lin.ofZero _ _ true q20 _ (Tropic.Lin.rzPlus _ _ _ q64 _ q65)
                 have q67 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                 have q68 := Tropic.Step.of_zero Mist.kit q7 false (Mist.Rule.log_mul _ _ _ rfl q55)
                 have q69 := Tropic.Lin.ofGood Mist.kit q21 true q20 false q7 (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.spot_intro Mist.kit q21 3 q7 37 rfl rfl) q68
                 have q70 := Tropic.Lin.plus Mist.kit q21 true q20 (Tropic.Pack.spot (Nat.pow 37 6)) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q44 q67) (Tropic.Pack.spot (Nat.pow 37 3)) q69
                 have q72 := @World.wedge_nonneg w _ (X.coord x) (X.coord y) (@Finite.of_fintype X.ι X.fin)
                 have q73 := Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q8) true false
                 have q76 := fun (q74 : ¬Tropic.Good Mist.kit true false q3) => have q75 := (Mist.Rule.bridge_nn q47 q3 true q48 (Tropic.Step.sign_cover _ _ q74) :); (Tropic.Step.pos_one _ q75 :)
                 have q79 := fun (q77 : ¬Tropic.Good Mist.kit true false q4) => have q78 := (Mist.Rule.bridge_nn q47 q4 true q52 (Tropic.Step.sign_cover _ _ q77) :); (Tropic.Step.pos_one _ q78 :)
                 have q80 := Tropic.Step.prod_sign _ _ _ q6 rfl _ _ (Classical.byContradiction q76) (Classical.byContradiction q79)
                 have q81 := Tropic.Step.prod_sign Mist.kit q2 q8 q10 (Tropic.Op.divRow Mist.kit q2 q6) false false q72 (Iff.mpr q73 q80)
                 have q82 := Tropic.Step.prod_sign _ _ _ _ rfl false _ q81 (Classical.byContradiction q76)
                 have q83 := Tropic.Step.prod_sign _ _ _ _ rfl false _ q82 (Classical.byContradiction q79)
                 have q87 := Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q8) false false
                 have q89 := fun (q86 : Tropic.Good Mist.kit false false q8) => Tropic.Step.prod_nz Mist.kit q3 q4 q6 (@Eq.refl ℝ q6) q50 q54 (Iff.mp q87 q86)
                 have q105 := fun (q63 : ¬Tropic.Good Mist.kit true true q62) => have q85 := (fun (q71 : Tropic.Good Mist.kit false false q2) => Mist.Rule.bridge_pn q2 q17 false q63 q83 (Tropic.Step.of_zero Mist.kit q2 true q71) :);
                   have q90 := (Tropic.Step.prod_nz Mist.kit q2 q8 q10 (Tropic.Op.divRow Mist.kit q2 q6) q85 q89 :); have q91 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q2 q6) q90 :);
                   have q92 := (Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro Mist.kit q21 9 q12 37 rfl rfl) (Tropic.Step.of_zero Mist.kit q12 true q91) :); have q93 := (Mist.Rule.log_mul _ _ _ rfl
                   (Tropic.Step.prod_nz _ _ _ _ rfl q90 q50) :); have q94 := (Tropic.Lin.ofGood Mist.kit q21 true q20 true q15 (Tropic.Pack.spot (Nat.pow 37 12)) (Tropic.spot_intro Mist.kit q21 12 q15 37 rfl rfl)
                   (Tropic.Step.of_zero Mist.kit q15 true q93) :); have q95 := (Tropic.Step.prod_nz _ _ _ _ rfl (Tropic.Step.prod_nz _ _ _ _ rfl q90 q50) q54 :); have q96 := (Tropic.Step.of_zero Mist.kit q19 true
                   (Mist.Rule.log_mul _ _ _ rfl q95) :); have q97 := (Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro Mist.kit q21 15 q19 37 rfl rfl) q96 :); have q98 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 37 12))) q94 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15))) q97 :); have q99 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9))) q92 _ q98 :);
                   have q100 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q66 _ q70) _ q99 :); have q103 := (fun (q101 : Tropic.Good Mist.kit true true q17) => Tropic.Step.prod_nz _ _ _ _ rfl
                   (Tropic.Step.prod_nz _ _ _ _ rfl q90 q50) q54 (Tropic.Step.sign_zero _ _ q83 q101) :);
                   (Tropic.Lin.finish Mist.kit q21 true q20 true (Tropic.Pack.spot (Nat.pow 37 17)) (Tropic.spot_intro Mist.kit q21 17 q20 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                      (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.Pack.spot (Nat.pow 37 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 5))
                      (Tropic.Pack.spot (Nat.pow 37 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.spot
                      (Nat.pow 37 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Pack.spot (Nat.pow 37 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 37 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 10)) (Tropic.Pack.spot (Nat.pow 37 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 37 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 12)) (Tropic.Pack.spot (Nat.pow 37 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 11))))) (Tropic.Pack.plus (Tropic.Pack.swap
                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 13)) (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                      (Tropic.Pack.spot (Nat.pow 37 15)) (Tropic.Pack.spot (Nat.pow 37 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 17))
                      (Tropic.Pack.spot (Nat.pow 37 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 7))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 6)) (Tropic.Pack.spot (Nat.pow 37 3)))) (Tropic.Pack.plus (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 37 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15)))))) q100 0 (@Tropic.checked _ q21 _ 37 rfl rfl)
                      (Mist.Rule.bridge_s q2 q17 false q63 q103) :)
                 have q129 := fun (q1 : ¬q2 = q2 / (q3 * q4) * q3 * q4) => have q108 := (fun (q61 : Tropic.Good Mist.kit true false q62) => have q106 := (Tropic.Step.sign_zero _ _ q61 (Classical.byContradiction q105) :);
                   have q107 := (@Iff.mpr _ (Tropic.Good Mist.kit false false q62) (Tropic.Op.eqSub Mist.kit q2 q17) q106 :); (q1 q107 :) :); have q112 := (fun (q60 : Tropic.Good Mist.kit false false q2) =>
                   have q109 := (Tropic.Step.prod_sign _ _ _ q10 (Tropic.Op.divRow Mist.kit q2 q6) _ _ (Tropic.Step.of_zero Mist.kit q2 true q60) (Iff.mpr q73 q80) :); have q110 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ q109
                   (Classical.byContradiction q76) :); have q111 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ q110 (Classical.byContradiction q79) :); (Mist.Rule.bridge_pn q2 q17 true q108 q111 q72 :) :);
                   have q113 := (Tropic.Step.prod_nz Mist.kit q2 q8 q10 (Tropic.Op.divRow Mist.kit q2 q6) q112 q89 :); have q114 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q2 q6) q113 :);
                   have q115 := (Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro Mist.kit q21 9 q12 37 rfl rfl) (Tropic.Step.of_zero Mist.kit q12 false q114) :); have q116 := (Mist.Rule.log_mul _ _ _ rfl
                   (Tropic.Step.prod_nz _ _ _ _ rfl q113 q50) :); have q117 := (Tropic.Lin.ofGood Mist.kit q21 true q20 false q15 (Tropic.Pack.spot (Nat.pow 37 12)) (Tropic.spot_intro Mist.kit q21 12 q15 37 rfl rfl)
                   (Tropic.Step.of_zero Mist.kit q15 false q116) :); have q118 := (Tropic.Step.prod_nz _ _ _ _ rfl (Tropic.Step.prod_nz _ _ _ _ rfl q113 q50) q54 :); have q119 := (Tropic.Step.of_zero Mist.kit q19 false
                   (Mist.Rule.log_mul _ _ _ rfl q118) :); have q120 := (Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro Mist.kit q21 15 q19 37 rfl rfl) q119 :); have q121 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                   (Nat.pow 37 12)) q117 (Tropic.Pack.spot (Nat.pow 37 15)) q120 :); have q122 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 9)) q115 _ q121 :); have q127 := (fun (q123 : Tropic.Good Mist.kit true true q2) =>
                   have q124 := (Tropic.Step.prod_sign _ _ _ q10 (Tropic.Op.divRow Mist.kit q2 q6) _ _ q123 (Iff.mpr q73 q80) :); have q125 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ q124 (Classical.byContradiction q76) :);
                   have q126 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ q125 (Classical.byContradiction q79) :); (Mist.Rule.bridge_pn q2 q17 true q108 q126 q72 :) :);
                   (Tropic.Lin.finish Mist.kit q21 true q20 false (Tropic.Pack.spot (Nat.pow 37 17)) (@Tropic.spot_intro _ _ 17 _ 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                      (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                      (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.Pack.spot (Nat.pow 37 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                      (Nat.pow 37 5)) (Tropic.Pack.spot (Nat.pow 37 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.spot
                      (Nat.pow 37 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Pack.spot (Nat.pow 37 10))) (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 37 8)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 10)) (Tropic.Pack.spot (Nat.pow 37 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 37 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 12)) (Tropic.Pack.spot (Nat.pow 37 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 11)))))) (Tropic.Pack.plus
                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 13)) (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 15)) (Tropic.Pack.spot (Nat.pow 37 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 17))
                      (Tropic.Pack.spot (Nat.pow 37 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 7)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 37 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 12)) (Tropic.Pack.spot (Nat.pow 37 15))))) (Tropic.Lin.plus _ _ _ _ _ q59 _ q122) 0
                      (@Tropic.checked _ q21 _ 37 rfl rfl) (Mist.Rule.bridge_sr q2 q17 false q108 q127) :)
                 exact Classical.byContradiction q129)

@[simp] lemma chord_eq_zero {x y : X} : X.chord w x y = 0 ↔ x = y := by
  constructor
  · intro h
    have hw : w.wedge (X.coord x) (X.coord y) = 0 := by simp [X.wedge_coord, h]
    exact X.ext ((w.wedge_eq_zero ..).mp hw)
  · rintro rfl; exact X.chord_self ..

lemma chord_pos {x y : X} : 0 < X.chord w x y ↔ x ≠ y := by (set_option backward.isDefEq.respectTransparency false in
                                                             let q2 := chord X w x y
                                                             have q3 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q2
                                                             have q18 := fun (q1 : ¬(0 < q2 ↔ x ≠ y)) => have q12 := (fun (q6 : ¬x = y) => have q10 := (fun (q7 : ¬Tropic.Good Mist.kit true true q2) => have q8 := (@Iff.mpr (0 < q2)
                                                               (¬Tropic.Good Mist.kit true true q2) q3 q7 :); have q9 := (Tropic.Op.iffPos _ _ q8 (Iff.mpr (Iff.refl (¬x = y)) q6) :); (q1 q9 :) :);
                                                               have q11 := (Tropic.Step.sign_zero Mist.kit q2 (chord_nonneg X w x y) (Classical.byContradiction q10) :); (q6 (Iff.mp (@chord_eq_zero X w x y) q11) :) :); have q14 := (fun
                                                               (q5 : ¬x = y) => Iff.mp (Iff.refl (¬x = y)) q5 (Classical.byContradiction q12) :); have q15 := (fun (q4 : ¬0 < q2) => q1 (Tropic.Op.iffNeg _ _ q4 q14) :); have q16 := (Iff.mpr
                                                               (@chord_eq_zero X w x y) (Classical.byContradiction q12) :);
                                                               (@Iff.mp (0 < q2) (¬Tropic.Good Mist.kit true true q2) q3 (Classical.byContradiction q15) (Tropic.Step.of_zero Mist.kit q2 true q16) :)
                                                             exact Classical.byContradiction q18)

lemma chord_le : X.chord w x y ≤ w.loss 2 := by
  have h : w.wedge (X.coord x) (X.coord y) ≤ w.loss 2 * X.size w x * X.size w y :=
    w.wedge_le ..
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := chord X w x y
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q4 := World.loss w 2
   let q6 := Tropic.Op.sub Mist.kit q2 q4
   let q11 := size X w x
   let q12 := Tropic.Step.one Mist.kit
   have q13 := @Iff.mp (1 ≤ q11) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q12 q11)) (Tropic.Op.leSub Mist.kit q12 q11) (one_le_size X w x)
   have q15 := fun (q10 : Tropic.Good Mist.kit false false q11) => have q14 := (Mist.Rule.bridge_nn q12 q11 true q13 (Tropic.Step.of_zero Mist.kit q11 true q10) :); (Tropic.Step.pos_one _ q14 :)
   let q17 := Tropic.Op.mul Mist.kit q4 q11
   let q19 := size X w y
   have q20 := @Iff.mp (1 ≤ q19) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q12 q19)) (Tropic.Op.leSub Mist.kit q12 q19) (one_le_size X w y)
   have q22 := fun (q18 : Tropic.Good Mist.kit false false q19) => have q21 := (Mist.Rule.bridge_nn q12 q19 true q20 (Tropic.Step.of_zero Mist.kit q19 true q18) :); (Tropic.Step.pos_one _ q21 :)
   let q24 := Tropic.Op.mul Mist.kit q17 q19
   have q25 := @World.wedge_nonneg w _ (X.coord x) (X.coord y) (@Finite.of_fintype X.ι X.fin)
   let q26 := World.wedge w (X.coord x) (X.coord y)
   have q28 := fun (q23 : ¬Tropic.Good Mist.kit true false q24) => Mist.Rule.bridge_np q26 q24 true (@Iff.mp _ _ (@Tropic.Op.leSub _ _ q24) h) q23 q25
   let q35 := Tropic.Op.mul Mist.kit q2 q11
   let q36 := Real.log q2
   let q37 := Real.log q4
   let q38 := Tropic.Op.sub Mist.kit q36 q37
   let q39 := Real.log q17
   let q40 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q37 (Real.log q11)) q39
   let q41 := Tropic.Op.add Mist.kit q39 (Real.log q19)
   let q42 := Real.log q24
   let q43 := Tropic.Op.sub Mist.kit q41 q42
   let q44 := Real.log q26
   let q45 := Real.log q35
   let q46 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q36 (Real.log q11)) q45
   let q47 := Tropic.Op.mul Mist.kit q35 q19
   let q48 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q45 (Real.log q19)) (Real.log q47)
   let q49 : (Tropic.Basis Mist.kit) := { base := 39, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q38) fun h => q37) (Tropic.fork Mist.kit 2 (fun h => q36) fun h =>
                                            Real.log q11)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit q37 (Real.log q11)) fun h => q40) (Tropic.fork Mist.kit 6 (fun h => q39) (Tropic.fork Mist.kit 7
                                            (fun h => Real.log q19) fun h => q41)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => q43) fun h => q42) (Tropic.fork Mist.kit 11 (fun h =>
     Tropic.Op.sub Mist.kit q44 q42) (Tropic.fork Mist.kit 12 (fun h => q44) fun h => Tropic.Op.add Mist.kit q36 (Real.log q11)))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => q46) fun h => q45) (Tropic.fork Mist.kit 16
     (fun h => Tropic.Op.add Mist.kit q45 (Real.log q19)) (Tropic.fork Mist.kit 17 (fun h => q48) fun h => Real.log q47)))) }
   have q50 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q49 0 q38 39 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q49 1 q37 39 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q49 2 q36 39 rfl rfl) (Tropic.Op.subRow Mist.kit q36 q37)
   have q51 := Tropic.spot_intro Mist.kit q49 3 (Real.log q11) 39 rfl rfl
   have q52 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q49 1 q37 39 rfl rfl) _ _ q51 _ _ (@Tropic.spot_intro _ q49 4 _ 39 rfl rfl) rfl
   have q53 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q50) _ q52
   have q54 := Tropic.spot_intro Mist.kit q49 7 (Real.log q19) 39 rfl rfl
   have q55 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q49 6 q39 39 rfl rfl) _ _ q54 _ _ (Tropic.spot_intro Mist.kit q49 8 q41 39 rfl rfl) (@Eq.refl ℝ q41)
   have q56 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q49 9 q43 39 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q49 10 q42 39 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q49 8 q41 39 rfl rfl) (Tropic.Op.subRow Mist.kit q41 q42)
   have q57 := Tropic.Lin.rzPlus _ _ _ q55 _ (Tropic.Lin.rzNeg _ _ _ q56)
   have q58 := Tropic.spot_intro Mist.kit q49 4 (Tropic.Op.add Mist.kit q37 (Real.log q11)) 39 rfl rfl
   have q59 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q37 (Real.log q11)) q39
   have q60 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q49 5 q40 39 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q49 6 q39 39 rfl rfl) _ _ q58 q59
   have q61 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q60) _ q57
   have q62 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q49 q36 _ (Tropic.spot_intro Mist.kit q49 2 q36 39 rfl rfl) _ _ q51 _ _ (@Tropic.spot_intro _ q49 13 _ 39 rfl rfl) rfl)
   have q63 := Tropic.spot_intro Mist.kit q49 13 (Tropic.Op.add Mist.kit q36 (Real.log q11)) 39 rfl rfl
   have q64 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q36 (Real.log q11)) q45
   have q65 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q49 14 q46 39 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q49 15 q45 39 rfl rfl) _ _ q63 q64
   have q66 := Tropic.spot_intro Mist.kit q49 11 (Tropic.Op.sub Mist.kit q44 q42) 39 rfl rfl
   have q67 := Tropic.Lin.radd _ _ _ _ q66 _ _ (Tropic.spot_intro Mist.kit q49 10 q42 39 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q49 12 q44 39 rfl rfl) (Tropic.Op.subRow Mist.kit q44 q42)
   have q68 := Tropic.Lin.rzPlus _ _ _ q67 _ (Tropic.Lin.rzPlus _ _ _ q62 _ q65)
   have q69 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q49 q48 _ (@Tropic.spot_intro _ q49 17 q48 39 rfl rfl) _ _ (@Tropic.spot_intro _ q49 18 _ 39 rfl rfl) _ _ (@Tropic.spot_intro _ q49 16 _ 39 rfl rfl) (@Tropic.Op.subRow _ _ _)) _
     (@Tropic.Lin.req _ q49 q44 _ (Tropic.spot_intro Mist.kit q49 12 q44 39 rfl rfl) _ _ (@Tropic.spot_intro _ q49 18 _ 39 rfl rfl) (@Mist.Rule.eq_log q26 q47 (@wedge_coord X w x y)))
   have q70 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q49 _ (@Tropic.Lin.radd _ q49 q45 _ (Tropic.spot_intro Mist.kit q49 15 q45 39 rfl rfl) _ _ q54 _ _ (@Tropic.spot_intro _ q49 16 _ 39 rfl rfl) rfl)) _ q69
   have q71 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q53 _ q61) _ (Tropic.Lin.rzPlus _ _ _ q68 _ q70)
   have q75 := fun (q73 : ¬Tropic.Good Mist.kit true false q11) => have q74 := (Mist.Rule.bridge_nn q12 q11 true q13 (Tropic.Step.sign_cover _ _ q73) :); (Tropic.Step.pos_one _ q74 :)
   have q79 := fun (q77 : ¬Tropic.Good Mist.kit true false q19) => have q78 := (Mist.Rule.bridge_nn q12 q19 true q20 (Tropic.Step.sign_cover _ _ q77) :); (Tropic.Step.pos_one _ q78 :)
   have q83 := Mist.Rule.eq_sign _ _ false (wedge_coord X w x y)
   have q84 := @Iff.mp (Tropic.Good Mist.kit true false q26) (Tropic.Good Mist.kit true false q47) q83 q25
   have q125 := fun (q1 : ¬q2 ≤ q4) => have q8 := (fun (q5 : Tropic.Good Mist.kit true true q6) => have q7 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q6) (Tropic.Op.leSub Mist.kit q2 q4) q5 :); (q1 q7 :) :); have q32 := (fun
     (q30 : ¬Tropic.Good Mist.kit true false q6) => q1 (@Iff.mpr _ _ (Tropic.Op.leSub Mist.kit q2 q4) (@Tropic.Step.sign_cover _ q6 q30)) :); have q112 := (fun (q34 : ¬Tropic.Good Mist.kit false false q35) => have q86 := (fun
     (q72 : Tropic.Good Mist.kit false false q4) => have q76 := (Tropic.Step.prod_sign _ _ _ q17 rfl _ _ (Tropic.Step.of_zero Mist.kit q4 true q72) (Classical.byContradiction q75) :);
     have q80 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ q76 (Classical.byContradiction q79) :); have q81 := (Mist.Rule.bridge_nn q26 q24 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q26 q24) h) q80 :); have q82 := (@Iff.mp
     (Tropic.Good Mist.kit true true q26) (Tropic.Good Mist.kit true true q47) (Mist.Rule.eq_sign _ _ true (wedge_coord X w x y)) q81 :); (Tropic.Step.prod_nz _ _ _ _ rfl q34 q22 (Tropic.Step.sign_zero _ _ q84 q82) :) :);
     have q87 := (Tropic.Step.prod_nz Mist.kit q4 q11 q17 rfl q86 q15 :); have q88 := (Tropic.Step.of_zero Mist.kit q40 false (Mist.Rule.log_mul _ _ _ rfl q87) :); have q89 := (Tropic.Lin.ofGood Mist.kit q49 true q38 false q40
     (Tropic.Pack.spot (Nat.pow 39 5)) (Tropic.spot_intro Mist.kit q49 5 q40 39 rfl rfl) q88 :); have q90 := (Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz _ _ _ _ rfl q87 q22) :);
     have q91 := (Tropic.Lin.ofGood Mist.kit q49 true q38 false q43 (Tropic.Pack.spot (Nat.pow 39 9)) (Tropic.spot_intro Mist.kit q49 9 q43 39 rfl rfl) (Tropic.Step.of_zero Mist.kit q43 false q90) :); have q92 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 39 5)) q89 (Tropic.Pack.spot (Nat.pow 39 9)) q91 :); have q93 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q38 _ q71) _ q92 :); have q96 := (fun (q94 : Tropic.Good Mist.kit true true q26) =>
     have q95 := (Tropic.Step.sign_zero _ _ q84 (@Iff.mp _ _ (Mist.Rule.eq_sign _ _ true (wedge_coord X w x y)) q94) :); (Tropic.Step.prod_nz _ _ _ _ rfl q34 q22 q95 :) :); have q97 := (Mist.Rule.bridge_lr q26 q24 false (@Iff.mp _ _
     (@Tropic.Op.leSub _ q26 q24) h) q96 :); have q98 := (Tropic.Step.of_zero Mist.kit q46 true (Mist.Rule.log_mul _ _ _ rfl q34) :); have q99 := (Tropic.Lin.ofGood Mist.kit q49 true q38 true q46 (Tropic.Pack.spot (Nat.pow 39 14))
     (Tropic.spot_intro Mist.kit q49 14 q46 39 rfl rfl) q98 :); have q100 := (Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz _ _ _ _ rfl q34 q22) :); have q101 := (Tropic.Lin.ofGood Mist.kit q49 true q38 true q48 (Tropic.Pack.spot
     (Nat.pow 39 17)) (Tropic.spot_intro Mist.kit q49 17 q48 39 rfl rfl) (Tropic.Step.of_zero Mist.kit q48 true q100) :); have q102 := (Tropic.Lin.plus Mist.kit q49 true q38 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 14))) q99
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 17))) q101 :); have q103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11))) (Tropic.Lin.ofGood _ _ true q38 true _ _ q66 q97) _ q102 :); have q110 := (fun
     (q104 : Tropic.Good Mist.kit true true q4) => have q105 := (Tropic.Step.prod_sign _ _ _ q17 rfl _ _ q104 (Classical.byContradiction q75) :); have q106 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ q105
     (Classical.byContradiction q79) :); have q107 := (Mist.Rule.bridge_nn q26 q24 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q26 q24) h) q106 :); have q108 := (@Iff.mp (Tropic.Good Mist.kit true true q26) (Tropic.Good Mist.kit true true q47)
     (Mist.Rule.eq_sign _ _ true (wedge_coord X w x y)) q107 :); (Tropic.Step.prod_nz _ _ _ _ rfl q34 q22 (Tropic.Step.sign_zero _ _ q84 q108) :) :); (Tropic.Lin.finish Mist.kit q49 true q38 true (Tropic.Pack.spot (Nat.pow 39 0))
     (@Tropic.spot_intro _ _ 0 _ 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.Pack.spot
     (Nat.pow 39 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.Pack.spot (Nat.pow 39 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 5)) (Tropic.Pack.spot (Nat.pow 39 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 6)) (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 9))
     (Tropic.Pack.spot (Nat.pow 39 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 11)) (Tropic.Pack.spot
     (Nat.pow 39 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.Pack.spot (Nat.pow 39 3))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 39 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 14)) (Tropic.Pack.spot (Nat.pow 39 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13)))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 15)) (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 39 17)) (Tropic.Pack.spot (Nat.pow 39 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 16)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 12)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 39 18)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 5)) (Tropic.Pack.spot (Nat.pow 39 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 39 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 17)))))) (Tropic.Lin.plus _ _ _ _ _ q93 _ q103) 0 (@Tropic.checked _ q49 _ 39 rfl rfl) (Mist.Rule.bridge_s q2 q4 false q8 q110) :) :);
     have q114 := (fun (q33 : ¬Tropic.Good Mist.kit false false q2) => Tropic.Step.prod_nz Mist.kit q2 q11 q35 (@Eq.refl ℝ q35) q33 q15 (Classical.byContradiction q112) :); have q115 := (Tropic.Step.of_zero Mist.kit q2 true
     (Classical.byContradiction q114) :); have q117 := (fun (q29 : ¬Tropic.Good Mist.kit true true q4) => Mist.Rule.bridge_np q2 q4 false (Classical.byContradiction q32) q29 q115 :); have q118 := (Tropic.Step.prod_sign _ _ _ q17 rfl _ _
     (Classical.byContradiction q117) (Classical.byContradiction q75) :); have q119 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ q118 (Classical.byContradiction q79) :); have q120 := (Tropic.Step.sign_zero _ _
     (Classical.byContradiction q28) q119 :); have q121 := (fun (q16 : ¬Tropic.Good Mist.kit false false q17) => Tropic.Step.prod_nz _ _ _ _ rfl q16 q22 q120 :); have q123 := (fun (q9 : ¬Tropic.Good Mist.kit false false q4) =>
     Tropic.Step.prod_nz Mist.kit q4 q11 q17 (@Eq.refl ℝ q17) q9 q15 (Classical.byContradiction q121) :); have q124 := (Tropic.Step.of_zero Mist.kit q4 false (Classical.byContradiction q123) :);
     (Mist.Rule.bridge_pn q2 q4 false q8 q124 q115 :)
   exact Classical.byContradiction q125)

lemma sup_coord : w.sup (X.coord x) = X.size w x := rfl

lemma chord_triangle :
    X.chord w x z ≤ w.loss 2 ^ 2 * max (X.chord w x y) (X.chord w y z) := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := chord X w x z
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q4 := World.loss w 2
   let q5 := chord X w x y
   let q6 := chord X w y z
   let q7 : ℝ := Tropic.Op.sup Mist.kit q5 q6
   let q8 := Real.log q7
   let q9 := Real.log q5
   let q10 : ℝ := Tropic.Op.pow Mist.kit q4 2
   let q11 := Real.log q10
   let q12 : ℝ := Tropic.Op.add Mist.kit q11 q8
   let q13 : ℝ := Tropic.Op.mul Mist.kit q10 q7
   let q14 := Real.log q13
   let q15 : ℝ := Tropic.Op.sub Mist.kit q12 q14
   let q16 := Real.log q2
   let q17 : ℝ := Tropic.Op.sub Mist.kit q16 q14
   let q18 := World.wedge w (X.coord x) (X.coord z)
   let q19 := World.sup w (X.coord y)
   let q20 : ℝ := Tropic.Op.mul Mist.kit q18 q19
   let q21 := Real.log q20
   let q22 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19)) q21
   let q23 := World.wedge w (X.coord x) (X.coord y)
   let q24 := World.sup w (X.coord z)
   let q25 : ℝ := Tropic.Op.mul Mist.kit q23 q24
   let q26 := Real.log q25
   let q27 := World.wedge w (X.coord y) (X.coord z)
   let q28 := World.sup w (X.coord x)
   let q29 : ℝ := Tropic.Op.mul Mist.kit q27 q28
   let q30 : ℝ := Tropic.Op.sup Mist.kit q25 q29
   let q31 := Real.log q30
   let q32 : ℝ := Tropic.Op.sub Mist.kit q31 q26
   let q33 : ℝ := Tropic.Op.mul Mist.kit q10 q30
   let q34 := Real.log q33
   let q35 := size X w x
   let q36 : ℝ := Tropic.Op.mul Mist.kit q2 q35
   let q37 := Real.log q36
   let q38 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q16 (Real.log q35)) q37
   let q39 := size X w z
   let q40 : ℝ := Tropic.Op.mul Mist.kit q36 q39
   let q41 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q37 (Real.log q39)) (Real.log q40)
   let q42 := size X w y
   let q43 : ℝ := Tropic.Op.mul Mist.kit q5 q35
   let q44 := Real.log q43
   let q45 : ℝ := Tropic.Op.mul Mist.kit q43 q42
   let q46 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q44 (Real.log q42)) (Real.log q45)
   let q47 := Real.log q6
   let q48 := Real.log q29
   let q49 : ℝ := Tropic.Op.sub Mist.kit q31 q48
   let q50 : ℝ := Tropic.Op.mul Mist.kit q6 q42
   let q51 := Real.log q50
   let q52 : ℝ := Tropic.Op.mul Mist.kit q50 q39
   let q53 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q51 (Real.log q39)) (Real.log q52)
   let q54 : (Tropic.Basis Mist.kit) := { base := 81, env := Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit q8 q9)
                                            (Tropic.fork Mist.kit 1 (fun h => q9) fun h => q8)) (Tropic.fork Mist.kit 3 (fun h => q11) (Tropic.fork Mist.kit 4 (fun h => q12) fun h => q15))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6
                                            (fun h => q14) (Tropic.fork Mist.kit 7 (fun h => q17) fun h => q16)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Real.log q18) fun h => Real.log q19) (Tropic.fork Mist.kit 11
                                            (fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19)) fun h => q22)))) (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 13 (fun h => q21) (Tropic.fork Mist.kit 14
                                            (fun h => Real.log q23) fun h => Real.log q24)) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log q23) (Real.log q24)) fun h => Tropic.Op.sub Mist.kit
                                            (Tropic.Op.add Mist.kit (Real.log q23) (Real.log q24)) q26) (Tropic.fork Mist.kit 18 (fun h => q26) fun h => q32))) (Tropic.fork Mist.kit 22 (Tropic.fork Mist.kit 20 (fun h => q31)
                                            (Tropic.fork Mist.kit 21 (fun h => Tropic.Op.add Mist.kit q11 q31) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q11 q31) q34)) (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 23
                                            (fun h => q34) fun h => Tropic.Op.sub Mist.kit q21 q34) (Tropic.fork Mist.kit 25 (fun h => Real.log q35) fun h => Tropic.Op.add Mist.kit q16 (Real.log q35)))))) (Tropic.fork Mist.kit 39
     (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 27 (fun h => q38) (Tropic.fork Mist.kit 28 (fun h => q37) fun h => Real.log q39)) (Tropic.fork Mist.kit 30 (fun h => Tropic.Op.add Mist.kit q37 (Real.log q39))
     (Tropic.fork Mist.kit 31 (fun h => q41) fun h => Real.log q40))) (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 33 (fun h => Real.log q42) (Tropic.fork Mist.kit 34 (fun h => Tropic.Op.add Mist.kit q9 (Real.log q35)) fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q35)) q44)) (Tropic.fork Mist.kit 37 (Tropic.fork Mist.kit 36 (fun h => q44) fun h => Tropic.Op.add Mist.kit q44 (Real.log q42)) (Tropic.fork Mist.kit 38 (fun h => q46)
     fun h => Real.log q45)))) (Tropic.fork Mist.kit 46 (Tropic.fork Mist.kit 42 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q8 q47) (Tropic.fork Mist.kit 41 (fun h => q47) fun h => Real.log q27)) (Tropic.fork Mist.kit 44
     (Tropic.fork Mist.kit 43 (fun h => Real.log q28) fun h => Tropic.Op.add Mist.kit (Real.log q27) (Real.log q28)) (Tropic.fork Mist.kit 45 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q27) (Real.log q28)) q48)
     fun h => q48))) (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 47 (fun h => q49) (Tropic.fork Mist.kit 48 (fun h => Tropic.Op.add Mist.kit q47 (Real.log q42)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q47
     (Real.log q42)) q51)) (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 50 (fun h => q51) fun h => Tropic.Op.add Mist.kit q51 (Real.log q39)) (Tropic.fork Mist.kit 52 (fun h => q53) fun h => Real.log q52))))) }
   have q55 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q54 3 q11 81 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q54 2 q8 81 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q54 4 q12 81 rfl rfl) (@Eq.refl ℝ q12)
   have q56 := Tropic.Lin.radd Mist.kit q54 q15 (Tropic.Pack.spot (Nat.pow 81 5)) (Tropic.spot_intro Mist.kit q54 5 q15 81 rfl rfl) q14 (Tropic.Pack.spot (Nat.pow 81 6)) (Tropic.spot_intro Mist.kit q54 6 q14 81 rfl rfl) q12
     (Tropic.Pack.spot (Nat.pow 81 4)) (Tropic.spot_intro Mist.kit q54 4 q12 81 rfl rfl) (Tropic.Op.subRow Mist.kit q12 q14)
   have q57 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q55) _ q56
   have q58 := Tropic.spot_intro Mist.kit q54 0 (Tropic.Op.sub Mist.kit q8 q9) 81 rfl rfl
   have q59 := Tropic.Lin.radd _ _ _ _ q58 _ _ (Tropic.spot_intro Mist.kit q54 1 q9 81 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q54 2 q8 81 rfl rfl) (Tropic.Op.subRow Mist.kit q8 q9)
   have q60 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q59) _ q57
   have q61 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q54 _ _ (@Tropic.spot_intro _ q54 9 _ 81 rfl rfl) _ _ (@Tropic.spot_intro _ q54 10 _ 81 rfl rfl) _ _ (@Tropic.spot_intro _ q54 11 _ 81 rfl rfl) rfl)
   have q62 := Tropic.spot_intro Mist.kit q54 11 (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19)) 81 rfl rfl
   have q63 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19)) q21
   have q64 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q54 12 q22 81 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q54 13 q21 81 rfl rfl) _ _ q62 q63
   have q65 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q54 7 q17 81 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q54 6 q14 81 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q54 8 q16 81 rfl rfl) (Tropic.Op.subRow Mist.kit q16 q14)
   have q66 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q65) _ (Tropic.Lin.rzPlus _ _ _ q61 _ q64)
   have q67 := Tropic.Lin.radd Mist.kit q54 q32 (Tropic.Pack.spot (Nat.pow 81 19)) (Tropic.spot_intro Mist.kit q54 19 q32 81 rfl rfl) q26 (Tropic.Pack.spot (Nat.pow 81 18)) (Tropic.spot_intro Mist.kit q54 18 q26 81 rfl rfl) q31
     (Tropic.Pack.spot (Nat.pow 81 20)) (Tropic.spot_intro Mist.kit q54 20 q31 81 rfl rfl) (Tropic.Op.subRow Mist.kit q31 q26)
   have q68 := Tropic.spot_intro Mist.kit q54 17 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q23) (Real.log q24)) q26) 81 rfl rfl
   have q69 := Tropic.spot_intro Mist.kit q54 16 (Tropic.Op.add Mist.kit (Real.log q23) (Real.log q24)) 81 rfl rfl
   have q70 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q23) (Real.log q24)) q26
   have q71 := Tropic.Lin.radd _ _ _ _ q68 _ _ (Tropic.spot_intro Mist.kit q54 18 q26 81 rfl rfl) _ _ q69 q70
   have q72 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q71) _ q67
   have q73 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q54 _ _ (@Tropic.spot_intro _ q54 14 _ 81 rfl rfl) _ _ (@Tropic.spot_intro _ q54 15 _ 81 rfl rfl) _ _ (@Tropic.spot_intro _ q54 16 _ 81 rfl rfl) rfl) _ q72
   have q74 := Tropic.spot_intro Mist.kit q54 22 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q11 q31) q34) 81 rfl rfl
   have q75 := Tropic.spot_intro Mist.kit q54 21 (Tropic.Op.add Mist.kit q11 q31) 81 rfl rfl
   have q76 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q11 q31) q34
   have q77 := Tropic.Lin.radd _ _ _ _ q74 _ _ (Tropic.spot_intro Mist.kit q54 23 q34 81 rfl rfl) _ _ q75 q76
   have q78 := Tropic.spot_intro Mist.kit q54 24 (Tropic.Op.sub Mist.kit q21 q34) 81 rfl rfl
   have q79 := Tropic.Lin.radd _ _ _ _ q78 _ _ (Tropic.spot_intro Mist.kit q54 23 q34 81 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q54 13 q21 81 rfl rfl) (Tropic.Op.subRow Mist.kit q21 q34)
   have q80 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q77) _ q79
   have q81 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q54 q11 _ (Tropic.spot_intro Mist.kit q54 3 q11 81 rfl rfl) q31 _ (Tropic.spot_intro Mist.kit q54 20 q31 81 rfl rfl) _ _ (@Tropic.spot_intro _ q54 21 _ 81 rfl rfl) rfl) _ q80
   have q82 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q60 _ q66) _ (Tropic.Lin.rzPlus _ _ _ q73 _ q81)
   have q83 := Tropic.spot_intro Mist.kit q54 26 (Tropic.Op.add Mist.kit q16 (Real.log q35)) 81 rfl rfl
   have q84 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q16 (Real.log q35)) q37
   have q85 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q54 27 q38 81 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q54 28 q37 81 rfl rfl) _ _ q83 q84
   have q86 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q54 q37 _ (Tropic.spot_intro Mist.kit q54 28 q37 81 rfl rfl) _ _ (@Tropic.spot_intro _ q54 29 _ 81 rfl rfl) _ _ (@Tropic.spot_intro _ q54 30 _ 81 rfl rfl) rfl)
   have q87 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q54 _ (@Tropic.Lin.radd _ q54 q16 _ (Tropic.spot_intro Mist.kit q54 8 q16 81 rfl rfl) _ _ (@Tropic.spot_intro _ q54 25 _ 81 rfl rfl) _ _
     (@Tropic.spot_intro _ q54 26 _ 81 rfl rfl) rfl)) _ (Tropic.Lin.rzPlus _ _ _ q85 _ q86)
   have q88 := Tropic.spot_intro Mist.kit q54 10 (Real.log q19) 81 rfl rfl
   have q89 := Tropic.spot_intro Mist.kit q54 33 (Real.log q42) 81 rfl rfl
   have q90 := Tropic.Lin.req _ _ _ _ q88 _ _ q89 (Mist.Rule.eq_log _ _ (sup_coord X w y))
   have q91 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req _ q54 _ _ (@Tropic.spot_intro _ q54 9 _ 81 rfl rfl) _ _ (@Tropic.spot_intro _ q54 32 _ 81 rfl rfl) (@Mist.Rule.eq_log q18 q40 (@wedge_coord X w x z))) _ q90
   have q92 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q54 q41 _ (@Tropic.spot_intro _ q54 31 q41 81 rfl rfl) _ _ (@Tropic.spot_intro _ q54 32 _ 81 rfl rfl) _ _ (@Tropic.spot_intro _ q54 30 _ 81 rfl rfl) (@Tropic.Op.subRow _ _ _)) _ q91
   have q93 := Tropic.spot_intro Mist.kit q54 35 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q35)) q44) 81 rfl rfl
   have q94 := Tropic.spot_intro Mist.kit q54 34 (Tropic.Op.add Mist.kit q9 (Real.log q35)) 81 rfl rfl
   have q95 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q35)) q44
   have q96 := Tropic.Lin.radd _ _ _ _ q93 _ _ (Tropic.spot_intro Mist.kit q54 36 q44 81 rfl rfl) _ _ q94 q95
   have q97 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q54 36 q44 81 rfl rfl) _ _ q89 _ _ (@Tropic.spot_intro _ q54 37 _ 81 rfl rfl) rfl
   have q98 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q96) _ q97
   have q99 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q54 q9 _ (Tropic.spot_intro Mist.kit q54 1 q9 81 rfl rfl) _ _ (@Tropic.spot_intro _ q54 25 _ 81 rfl rfl) _ _ (@Tropic.spot_intro _ q54 34 _ 81 rfl rfl) rfl) _ q98
   have q100 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q54 _ _ (@Tropic.spot_intro _ q54 14 _ 81 rfl rfl) _ _ (@Tropic.spot_intro _ q54 39 _ 81 rfl rfl) (@Mist.Rule.eq_log q23 q45 (@wedge_coord X w x y)))
   have q101 := Tropic.spot_intro Mist.kit q54 15 (Real.log q24) 81 rfl rfl
   have q102 := Tropic.spot_intro Mist.kit q54 29 (Real.log q39) 81 rfl rfl
   have q103 := Tropic.Lin.req _ _ _ _ q101 _ _ q102 (Mist.Rule.eq_log _ _ (sup_coord X w z))
   have q104 := Tropic.Lin.rzPlus _ _ _ q100 _ (Tropic.Lin.rzNeg _ _ _ q103)
   have q105 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q54 _ (@Tropic.Lin.radd _ q54 q46 _ (@Tropic.spot_intro _ q54 38 q46 81 rfl rfl) _ _ (@Tropic.spot_intro _ q54 39 _ 81 rfl rfl) _ _ (@Tropic.spot_intro _ q54 37 _ 81 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) _ q104
   have q106 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q87 _ q92) _ (Tropic.Lin.rzPlus _ _ _ q99 _ q105)
   have q107 := Tropic.Lin.ofZero _ _ true q17 _ (Tropic.Lin.rzPlus _ _ _ q82 _ q106)
   let q112 : ℝ := Tropic.Op.sub Mist.kit q2 q13
   have q115 := Mist.Rule.bridge_nn q7 q6 false (Tropic.Op.maxY Mist.kit q5 q6) (chord_nonneg X w y z)
   have q116 := Tropic.Step.prod_sign _ _ _ _ rfl false false (Tropic.Step.pow_even Mist.kit q4 q10 1 rfl) q115
   let q120 : ℝ := Tropic.Step.one Mist.kit
   have q121 := @Iff.mp (1 ≤ q35) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q120 q35)) (Tropic.Op.leSub Mist.kit q120 q35) (one_le_size X w x)
   have q123 := fun (q119 : Tropic.Good Mist.kit false false q35) => have q122 := (Mist.Rule.bridge_nn q120 q35 true q121 (Tropic.Step.of_zero Mist.kit q35 true q119) :); (Tropic.Step.pos_one _ q122 :)
   have q126 := @Iff.mp (1 ≤ q39) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q120 q39)) (Tropic.Op.leSub Mist.kit q120 q39) (one_le_size X w z)
   have q128 := fun (q125 : Tropic.Good Mist.kit false false q39) => have q127 := (Mist.Rule.bridge_nn q120 q39 true q126 (Tropic.Step.of_zero Mist.kit q39 true q125) :); (Tropic.Step.pos_one _ q127 :)
   have q129 := Mist.Rule.eq_sign _ _ false (wedge_coord X w x z)
   have q130 := @World.wedge_nonneg w _ (X.coord x) (X.coord z) (@Finite.of_fintype X.ι X.fin)
   have q131 := @Iff.mp (Tropic.Good Mist.kit true false q18) (Tropic.Good Mist.kit true false q40) q129 q130
   have q136 := @Iff.mp (1 ≤ q42) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q120 q42)) (Tropic.Op.leSub Mist.kit q120 q42) (one_le_size X w y)
   have q139 := fun (q135 : Tropic.Good Mist.kit false false q19) => have q137 := (@Iff.mp (Tropic.Good Mist.kit true true q19) (Tropic.Good Mist.kit true true q42) (Mist.Rule.eq_sign _ _ true (sup_coord X w y))
     (Tropic.Step.of_zero Mist.kit q19 true q135) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q120 q42 true q136 q137) :)
   have q140 := @World.sup_nonneg w _ (@Finite.of_fintype X.ι X.fin) (X.coord y)
   have q141 := Tropic.Step.prod_sign Mist.kit q18 q19 q20 rfl false false q130 q140
   have q143 := Tropic.spot_intro Mist.kit q54 40 (Tropic.Op.sub Mist.kit q8 q47) 81 rfl rfl
   have q144 := Tropic.Lin.radd _ _ _ _ q143 _ _ (Tropic.spot_intro Mist.kit q54 41 q47 81 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q54 2 q8 81 rfl rfl) (Tropic.Op.subRow Mist.kit q8 q47)
   have q145 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q144) _ q57
   have q146 := Tropic.Lin.radd Mist.kit q54 q49 (Tropic.Pack.spot (Nat.pow 81 47)) (Tropic.spot_intro Mist.kit q54 47 q49 81 rfl rfl) q48 (Tropic.Pack.spot (Nat.pow 81 46)) (Tropic.spot_intro Mist.kit q54 46 q48 81 rfl rfl) q31
     (Tropic.Pack.spot (Nat.pow 81 20)) (Tropic.spot_intro Mist.kit q54 20 q31 81 rfl rfl) (Tropic.Op.subRow Mist.kit q31 q48)
   have q147 := Tropic.spot_intro Mist.kit q54 45 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q27) (Real.log q28)) q48) 81 rfl rfl
   have q148 := Tropic.spot_intro Mist.kit q54 44 (Tropic.Op.add Mist.kit (Real.log q27) (Real.log q28)) 81 rfl rfl
   have q149 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q27) (Real.log q28)) q48
   have q150 := Tropic.Lin.radd _ _ _ _ q147 _ _ (Tropic.spot_intro Mist.kit q54 46 q48 81 rfl rfl) _ _ q148 q149
   have q151 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q150) _ q146
   have q152 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q54 _ _ (@Tropic.spot_intro _ q54 42 _ 81 rfl rfl) _ _ (@Tropic.spot_intro _ q54 43 _ 81 rfl rfl) _ _ (@Tropic.spot_intro _ q54 44 _ 81 rfl rfl) rfl) _ q151
   have q153 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q145 _ q66) _ (Tropic.Lin.rzPlus _ _ _ q152 _ q81)
   have q154 := Tropic.spot_intro Mist.kit q54 49 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q47 (Real.log q42)) q51) 81 rfl rfl
   have q155 := Tropic.spot_intro Mist.kit q54 48 (Tropic.Op.add Mist.kit q47 (Real.log q42)) 81 rfl rfl
   have q156 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q47 (Real.log q42)) q51
   have q157 := Tropic.Lin.radd _ _ _ _ q154 _ _ (Tropic.spot_intro Mist.kit q54 50 q51 81 rfl rfl) _ _ q155 q156
   have q158 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q54 50 q51 81 rfl rfl) _ _ q102 _ _ (@Tropic.spot_intro _ q54 51 _ 81 rfl rfl) rfl
   have q159 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q157) _ q158
   have q160 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q54 q47 _ (Tropic.spot_intro Mist.kit q54 41 q47 81 rfl rfl) _ _ q89 _ _ (@Tropic.spot_intro _ q54 48 _ 81 rfl rfl) rfl) _ q159
   have q161 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q54 _ _ (@Tropic.spot_intro _ q54 42 _ 81 rfl rfl) _ _ (@Tropic.spot_intro _ q54 53 _ 81 rfl rfl) (@Mist.Rule.eq_log q27 q52 (@wedge_coord X w y z)))
   have q162 := Tropic.spot_intro Mist.kit q54 43 (Real.log q28) 81 rfl rfl
   have q163 := Tropic.spot_intro Mist.kit q54 25 (Real.log q35) 81 rfl rfl
   have q164 := Tropic.Lin.req _ _ _ _ q162 _ _ q163 (Mist.Rule.eq_log _ _ (sup_coord X w x))
   have q165 := Tropic.Lin.rzPlus _ _ _ q161 _ (Tropic.Lin.rzNeg _ _ _ q164)
   have q166 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q54 _ (@Tropic.Lin.radd _ q54 q53 _ (@Tropic.spot_intro _ q54 52 q53 81 rfl rfl) _ _ (@Tropic.spot_intro _ q54 53 _ 81 rfl rfl) _ _ (@Tropic.spot_intro _ q54 51 _ 81 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) _ q165
   have q167 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q87 _ q92) _ (Tropic.Lin.rzPlus _ _ _ q160 _ q166)
   have q168 := Tropic.Lin.ofZero _ _ true q17 _ (Tropic.Lin.rzPlus _ _ _ q153 _ q167)
   have q170 := @Iff.mp (Tropic.Good Mist.kit true false q19) (Tropic.Good Mist.kit true false q42) (Mist.Rule.eq_sign _ _ false (sup_coord X w y)) q140
   have q172 := @World.sup_nonneg w _ (@Finite.of_fintype X.ι X.fin) (X.coord z)
   have q173 := @Iff.mp (Tropic.Good Mist.kit true false q24) (Tropic.Good Mist.kit true false q39) (Mist.Rule.eq_sign _ _ false (sup_coord X w z)) q172
   have q176 := @World.sup_nonneg w _ (@Finite.of_fintype X.ι X.fin) (X.coord x)
   have q180 := @World.wedge_triangle w _ (X.coord x) (X.coord y) (X.coord z) (@Finite.of_fintype X.ι X.fin)
   have q181 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q20 q33)) (Tropic.Op.leSub Mist.kit q20 q33) q180
   have q189 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q4)) (Tropic.Op.leSub Mist.kit q2 q4) (chord_le X w x z)
   have q211 := fun (q208 : Tropic.Good Mist.kit false false q28) => have q209 := (@Iff.mp (Tropic.Good Mist.kit true true q28) (Tropic.Good Mist.kit true true q35) (Mist.Rule.eq_sign _ _ true (sup_coord X w x))
     (Tropic.Step.of_zero Mist.kit q28 true q208) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q120 q35 true q121 q209) :)
   have q248 := fun (q246 : Tropic.Good Mist.kit false false q42) => have q247 := (Mist.Rule.bridge_nn q120 q42 true q136 (Tropic.Step.of_zero Mist.kit q42 true q246) :); (Tropic.Step.pos_one _ q247 :)
   have q263 := @Iff.mp (Tropic.Good Mist.kit true false q28) (Tropic.Good Mist.kit true false q35) (Mist.Rule.eq_sign _ _ false (sup_coord X w x)) q176
   have q290 := fun (q287 : Tropic.Good Mist.kit false false q24) => have q288 := (@Iff.mp (Tropic.Good Mist.kit true true q24) (Tropic.Good Mist.kit true true q39) (Mist.Rule.eq_sign _ _ true (sup_coord X w z))
     (Tropic.Step.of_zero Mist.kit q24 true q287) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q120 q39 true q126 q288) :)
   have q319 := fun (q1 : (¬q2 ≤ q4 ^ 2 * max q5 q6 :)) => have q114 := (fun (q111 : Tropic.Good Mist.kit true true q112) => have q113 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q112) (Tropic.Op.leSub Mist.kit q2 q13) q111 :);
     (q1 q113 :) :); have q118 := (fun (q110 : Tropic.Good Mist.kit false false q2) => Mist.Rule.bridge_pn q2 q13 false q114 q116 (Tropic.Step.of_zero Mist.kit q2 true q110) :);
     have q124 := (Tropic.Step.prod_nz Mist.kit q2 q35 q36 rfl q118 q123 :); have q134 := (fun (q109 : Tropic.Good Mist.kit false false q18) => have q132 := (@Iff.mp (Tropic.Good Mist.kit true true q18) (Tropic.Good Mist.kit true true q40)
     (Mist.Rule.eq_sign _ _ true (wedge_coord X w x z)) (Tropic.Step.of_zero Mist.kit q18 true q109) :); (Tropic.Step.prod_nz Mist.kit q36 q39 q40 (@Eq.refl ℝ q40) q124 q128 (Tropic.Step.sign_zero _ _ q131 q132) :) :); have q191 := (fun
     (q187 : Tropic.Good Mist.kit false false q10) => have q188 := (@Iff.mp (Tropic.Good Mist.kit false false q10) (Tropic.Good Mist.kit false false q4) (Tropic.Step.pow_zero_link Mist.kit q4 q10 1 rfl) q187 :);
     have q190 := (Mist.Rule.bridge_nn q2 q4 true q189 (Tropic.Step.of_zero Mist.kit q4 true q188) :); (Mist.Rule.bridge_pn q2 q13 false q114 q116 q190 :) :); have q199 := (Tropic.Step.prod_nz Mist.kit q18 q19 q20 rfl q134 q139 :);
     have q200 := (Tropic.Step.of_zero Mist.kit q22 true (Mist.Rule.log_mul _ _ _ rfl q199) :); have q201 := (Tropic.Lin.ofGood Mist.kit q54 true q17 true q22 (Tropic.Pack.spot (Nat.pow 81 12))
     (Tropic.spot_intro Mist.kit q54 12 q22 81 rfl rfl) q200 :); have q223 := (fun (q219 : Tropic.Good Mist.kit false false q30) => have q220 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ (Tropic.Step.pow_even Mist.kit q4 q10 1 rfl)
     (Tropic.Step.of_zero Mist.kit q30 true q219) :); have q221 := (Tropic.Step.sign_zero _ _ q141 (Mist.Rule.bridge_nn q20 q33 true q181 q220) :); (Tropic.Step.prod_nz Mist.kit q18 q19 q20 rfl q134 q139 q221 :) :);
     have q224 := (Tropic.Step.prod_nz Mist.kit q10 q30 q33 (@Eq.refl ℝ q33) q191 q223 :); have q225 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q11 q31) q34) false (Mist.Rule.log_mul _ _ _ rfl q224) :);
     have q228 := (fun (q226 : Tropic.Good Mist.kit true true q20) => Tropic.Step.prod_nz Mist.kit q18 q19 q20 rfl q134 q139 (Tropic.Step.sign_zero _ _ q141 q226) :); have q229 := (Tropic.Lin.ofGood _ _ true q17 true _ _ q78
     (Mist.Rule.bridge_lr q20 q33 false q181 q228) :); have q230 := (Tropic.Step.of_zero Mist.kit q38 true (Mist.Rule.log_mul _ _ _ rfl q124) :); have q231 := (Tropic.Lin.ofGood Mist.kit q54 true q17 true q38 (Tropic.Pack.spot
     (Nat.pow 81 27)) (Tropic.spot_intro Mist.kit q54 27 q38 81 rfl rfl) q230 :); have q232 := (Tropic.Lin.plus Mist.kit q54 true q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 24))) q229 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 81 27))) q231 :); have q233 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 81 22)) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q74 q225) _ q232 :); have q234 := (Tropic.Step.prod_nz Mist.kit q36 q39 q40
     (@Eq.refl ℝ q40) q124 q128 :); have q235 := (Tropic.Step.of_zero Mist.kit q41 true (Mist.Rule.log_mul _ _ _ rfl q234) :); have q236 := (Tropic.Lin.ofGood Mist.kit q54 true q17 true q41 (Tropic.Pack.spot (Nat.pow 81 31))
     (Tropic.spot_intro Mist.kit q54 31 q41 81 rfl rfl) q235 :); have q261 := (fun (q142 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q30 q25)) => have q178 := (Tropic.Step.of_zero _ _ true
     (Tropic.Op.maxComp Mist.kit q25 q29 q142) :); have q184 := (fun (q169 : Tropic.Good Mist.kit true true q6) => have q171 := (Tropic.Step.prod_sign _ _ _ q50 (@Eq.refl ℝ q50) _ _ q169 q170 :); have q174 := (Tropic.Step.prod_sign _ _ _ _
     (@Eq.refl ℝ q52) true _ q171 q173 :); have q175 := (@Iff.mpr (Tropic.Good Mist.kit true true q27) (Tropic.Good Mist.kit true true q52) (Mist.Rule.eq_sign _ _ true (wedge_coord X w y z)) q174 :);
     have q177 := (Tropic.Step.prod_sign Mist.kit q27 q28 q29 (@Eq.refl ℝ q29) true false q175 q176 :); have q179 := (Tropic.Step.prod_sign _ _ _ _ rfl false true (Tropic.Step.pow_even Mist.kit q4 q10 1 rfl)
     (Mist.Rule.bridge_nn q30 q29 true q178 q177) :); have q182 := (Tropic.Step.sign_zero _ _ q141 (Mist.Rule.bridge_nn q20 q33 true q181 q179) :); (Tropic.Step.prod_nz Mist.kit q18 q19 q20 rfl q134 q139 q182 :) :);
     have q185 := (Mist.Rule.bridge_l q7 q6 false (Tropic.Op.maxY Mist.kit q5 q6) q184 :); have q186 := (Tropic.Lin.ofGood _ _ true q17 false _ _ q143 q185 :); have q194 := (fun (q192 : Tropic.Good Mist.kit false false q7) =>
     Mist.Rule.bridge_np q7 q6 false (Tropic.Op.maxY Mist.kit q5 q6) q184 (Tropic.Step.of_zero Mist.kit q7 true q192) :); have q195 := (Tropic.Step.prod_nz Mist.kit q10 q7 q13 (@Eq.refl ℝ q13) q191 q194 :);
     have q196 := (Tropic.Step.of_zero Mist.kit q15 true (Mist.Rule.log_mul _ _ _ rfl q195) :); have q197 := (Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro Mist.kit q54 5 q15 81 rfl rfl) q196 :); have q198 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 81 40)) q186 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 5))) q197 :); have q207 := (fun (q202 : Tropic.Good Mist.kit false false q27) => have q203 := (Tropic.Step.prod_sign Mist.kit q27 q28 q29
     (@Eq.refl ℝ q29) true false (Tropic.Step.of_zero Mist.kit q27 true q202) q176 :); have q204 := (Tropic.Step.prod_sign _ _ _ _ rfl false true (Tropic.Step.pow_even Mist.kit q4 q10 1 rfl) (Mist.Rule.bridge_nn q30 q29 true q178 q203) :);
     have q205 := (Tropic.Step.sign_zero _ _ q141 (Mist.Rule.bridge_nn q20 q33 true q181 q204) :); (Tropic.Step.prod_nz Mist.kit q18 q19 q20 rfl q134 q139 q205 :) :); have q212 := (Tropic.Step.prod_nz Mist.kit q27 q28 q29 rfl q207 q211 :);
     have q213 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q27) (Real.log q28)) q48) false (Mist.Rule.log_mul _ _ _ rfl q212) :); have q214 := (Mist.Rule.bridge_eq _ _
     (Tropic.Op.maxComp Mist.kit q25 q29 q142) :); have q215 := (Tropic.Lin.ofGood Mist.kit q54 true q17 true q49 (Tropic.Pack.spot (Nat.pow 81 47)) (Tropic.spot_intro Mist.kit q54 47 q49 81 rfl rfl)
     (Tropic.Step.of_zero Mist.kit q49 true q214) :); have q216 := (Tropic.Lin.plus Mist.kit q54 true q17 (Tropic.Pack.spot (Nat.pow 81 45)) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q147 q213) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 81 47))) q215 :); have q217 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 12))) q201 _ q216 :); have q218 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q168 _ q198) _ q217 :);
     have q245 := (fun (q237 : Tropic.Good Mist.kit false false q6) => have q238 := (Tropic.Step.prod_sign _ _ _ q50 rfl _ _ (Tropic.Step.of_zero Mist.kit q6 true q237) q170 :);
     have q239 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ q238 q173 :); have q240 := (@Iff.mpr (Tropic.Good Mist.kit true true q27) (Tropic.Good Mist.kit true true q52) (Mist.Rule.eq_sign _ _ true (wedge_coord X w y z)) q239 :);
     have q241 := (Tropic.Step.prod_sign Mist.kit q27 q28 q29 (@Eq.refl ℝ q29) true false q240 q176 :); have q242 := (Tropic.Step.prod_sign _ _ _ _ rfl false true (Tropic.Step.pow_even Mist.kit q4 q10 1 rfl)
     (Mist.Rule.bridge_nn q30 q29 true q178 q241) :); have q243 := (Tropic.Step.sign_zero _ _ q141 (Mist.Rule.bridge_nn q20 q33 true q181 q242) :); (Tropic.Step.prod_nz Mist.kit q18 q19 q20 rfl q134 q139 q243 :) :);
     have q249 := (Tropic.Step.prod_nz Mist.kit q6 q42 q50 rfl q245 q248 :); have q250 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q47 (Real.log q42)) q51) false (Mist.Rule.log_mul _ _ _ rfl q249) :);
     have q251 := (Tropic.Step.prod_nz Mist.kit q50 q39 q52 (@Eq.refl ℝ q52) q249 q128 :); have q252 := (Tropic.Step.of_zero Mist.kit q53 false (Mist.Rule.log_mul _ _ _ rfl q251) :);
     have q253 := (Tropic.Lin.ofGood Mist.kit q54 true q17 false q53 (Tropic.Pack.spot (Nat.pow 81 52)) (Tropic.spot_intro Mist.kit q54 52 q53 81 rfl rfl) q252 :); have q254 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 81 49))
     (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q154 q250) (Tropic.Pack.spot (Nat.pow 81 52)) q253 :); have q255 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 31))) q236 _ q254 :);
     have q256 := (Tropic.Lin.plus _ _ _ _ _ q218 _ (Tropic.Lin.plus _ _ _ _ _ q233 _ q255) :); have q259 := (fun (q257 : Tropic.Good Mist.kit true true q13) => Tropic.Step.prod_nz Mist.kit q10 q7 q13 (@Eq.refl ℝ q13) q191 q194
     (Tropic.Step.sign_zero _ _ q116 q257) :); (Tropic.Lin.finish Mist.kit q54 true q17 true (Tropic.Pack.spot (Nat.pow 81 7)) (Tropic.spot_intro Mist.kit q54 7 q17 81 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 40)) (Tropic.Pack.spot (Nat.pow 81 41))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 81 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 3)) (Tropic.Pack.spot (Nat.pow 81 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 4))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 5)) (Tropic.Pack.spot (Nat.pow 81 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 81 7)) (Tropic.Pack.spot (Nat.pow 81 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 9)) (Tropic.Pack.spot
     (Nat.pow 81 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 12)) (Tropic.Pack.spot (Nat.pow 81 13))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 81 11))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 42)) (Tropic.Pack.spot (Nat.pow 81 43))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 44))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 45)) (Tropic.Pack.spot (Nat.pow 81 46))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 44))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 81 47)) (Tropic.Pack.spot (Nat.pow 81 46))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 20)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 3)) (Tropic.Pack.spot
     (Nat.pow 81 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 21)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 22)) (Tropic.Pack.spot (Nat.pow 81 23))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 81 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 24)) (Tropic.Pack.spot (Nat.pow 81 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 13)))))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 8)) (Tropic.Pack.spot (Nat.pow 81 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 26))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 27)) (Tropic.Pack.spot (Nat.pow 81 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 26)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 81 28)) (Tropic.Pack.spot (Nat.pow 81 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 30))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 31)) (Tropic.Pack.spot (Nat.pow 81 32)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 30)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 32)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 10))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 33))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 41)) (Tropic.Pack.spot (Nat.pow 81 33))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 81 48)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 49)) (Tropic.Pack.spot (Nat.pow 81 50))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 48)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 50)) (Tropic.Pack.spot (Nat.pow 81 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 51)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 81 52)) (Tropic.Pack.spot (Nat.pow 81 53))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 51))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 42)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 81 53))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 43)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 25)))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 40))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 12))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 45)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 81 47)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 22)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 27)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 31))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 49)) (Tropic.Pack.spot (Nat.pow 81 52)))))) q256 0 (@Tropic.checked _ q54 _ 81 rfl rfl)
     (Mist.Rule.bridge_s q2 q13 false q114 q259) :) :); have q262 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q261) :); have q271 := (fun (q108 : Tropic.Good Mist.kit true true q5) =>
     have q264 := (Tropic.Step.prod_sign _ _ _ q43 (@Eq.refl ℝ q43) _ _ q108 q263 :); have q265 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ q264 q170 :); have q266 := (@Iff.mpr (Tropic.Good Mist.kit true true q23)
     (Tropic.Good Mist.kit true true q45) (Mist.Rule.eq_sign _ _ true (wedge_coord X w x y)) q265 :); have q267 := (Tropic.Step.prod_sign Mist.kit q23 q24 q25 (@Eq.refl ℝ q25) true false q266 q172 :);
     have q268 := (Tropic.Step.prod_sign _ _ _ _ rfl false true (Tropic.Step.pow_even Mist.kit q4 q10 1 rfl) (Mist.Rule.bridge_nn q30 q25 true q262 q267) :); have q269 := (Tropic.Step.sign_zero _ _ q141
     (Mist.Rule.bridge_nn q20 q33 true q181 q268) :); (Tropic.Step.prod_nz Mist.kit q18 q19 q20 rfl q134 q139 q269 :) :); have q272 := (Mist.Rule.bridge_l q7 q5 false (Tropic.Op.maxX Mist.kit q5 q6) q271 :);
     have q273 := (Tropic.Lin.ofGood _ _ true q17 false _ _ q58 q272 :); have q276 := (fun (q274 : Tropic.Good Mist.kit false false q7) => Mist.Rule.bridge_np q7 q5 false (Tropic.Op.maxX Mist.kit q5 q6) q271
     (Tropic.Step.of_zero Mist.kit q7 true q274) :); have q277 := (Tropic.Step.prod_nz Mist.kit q10 q7 q13 (@Eq.refl ℝ q13) q191 q276 :); have q278 := (Tropic.Step.of_zero Mist.kit q15 true (Mist.Rule.log_mul _ _ _ rfl q277) :);
     have q279 := (Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro Mist.kit q54 5 q15 81 rfl rfl) q278 :); have q280 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 81 0)) q273 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 81 5))) q279 :); have q286 := (fun (q281 : Tropic.Good Mist.kit false false q23) => have q282 := (Tropic.Step.prod_sign Mist.kit q23 q24 q25 (@Eq.refl ℝ q25) true false (Tropic.Step.of_zero Mist.kit q23 true q281) q172 :);
     have q283 := (Tropic.Step.prod_sign _ _ _ _ rfl false true (Tropic.Step.pow_even Mist.kit q4 q10 1 rfl) (Mist.Rule.bridge_nn q30 q25 true q262 q282) :); have q284 := (Tropic.Step.sign_zero _ _ q141
     (Mist.Rule.bridge_nn q20 q33 true q181 q283) :); (Tropic.Step.prod_nz Mist.kit q18 q19 q20 rfl q134 q139 q284 :) :); have q291 := (Tropic.Step.prod_nz Mist.kit q23 q24 q25 rfl q286 q290 :); have q292 := (Tropic.Step.of_zero Mist.kit
     (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q23) (Real.log q24)) q26) false (Mist.Rule.log_mul _ _ _ rfl q291) :); have q293 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q261) :);
     have q294 := (Tropic.Lin.ofGood Mist.kit q54 true q17 true q32 (Tropic.Pack.spot (Nat.pow 81 19)) (Tropic.spot_intro Mist.kit q54 19 q32 81 rfl rfl) (Tropic.Step.of_zero Mist.kit q32 true q293) :);
     have q295 := (Tropic.Lin.plus Mist.kit q54 true q17 (Tropic.Pack.spot (Nat.pow 81 17)) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q68 q292) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 19))) q294 :); have q296 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 12))) q201 _ q295 :); have q297 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q107 _ q280) _ q296 :); have q306 := (fun (q298 : Tropic.Good Mist.kit false false q5) =>
     have q299 := (Tropic.Step.prod_sign _ _ _ q43 rfl _ _ (Tropic.Step.of_zero Mist.kit q5 true q298) q263 :); have q300 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ q299 q170 :); have q301 := (@Iff.mpr (Tropic.Good Mist.kit true true q23)
     (Tropic.Good Mist.kit true true q45) (Mist.Rule.eq_sign _ _ true (wedge_coord X w x y)) q300 :); have q302 := (Tropic.Step.prod_sign Mist.kit q23 q24 q25 (@Eq.refl ℝ q25) true false q301 q172 :);
     have q303 := (Tropic.Step.prod_sign _ _ _ _ rfl false true (Tropic.Step.pow_even Mist.kit q4 q10 1 rfl) (Mist.Rule.bridge_nn q30 q25 true q262 q302) :); have q304 := (Tropic.Step.sign_zero _ _ q141
     (Mist.Rule.bridge_nn q20 q33 true q181 q303) :); (Tropic.Step.prod_nz Mist.kit q18 q19 q20 rfl q134 q139 q304 :) :); have q307 := (Tropic.Step.prod_nz Mist.kit q5 q35 q43 rfl q306 q123 :); have q308 := (Tropic.Step.of_zero Mist.kit
     (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q35)) q44) false (Mist.Rule.log_mul _ _ _ rfl q307) :); have q309 := (Tropic.Step.prod_nz Mist.kit q43 q42 q45 (@Eq.refl ℝ q45) q307 q248 :);
     have q310 := (Tropic.Step.of_zero Mist.kit q46 false (Mist.Rule.log_mul _ _ _ rfl q309) :); have q311 := (Tropic.Lin.ofGood Mist.kit q54 true q17 false q46 (Tropic.Pack.spot (Nat.pow 81 38))
     (Tropic.spot_intro Mist.kit q54 38 q46 81 rfl rfl) q310 :); have q312 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 81 35)) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q93 q308) (Tropic.Pack.spot (Nat.pow 81 38)) q311 :);
     have q313 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 31))) q236 _ q312 :); have q314 := (Tropic.Lin.plus _ _ _ _ _ q297 _ (Tropic.Lin.plus _ _ _ _ _ q233 _ q313) :); have q317 := (fun
     (q315 : Tropic.Good Mist.kit true true q13) => Tropic.Step.prod_nz Mist.kit q10 q7 q13 (@Eq.refl ℝ q13) q191 q276 (Tropic.Step.sign_zero _ _ q116 q315) :);
     (Tropic.Lin.finish Mist.kit q54 true q17 true (Tropic.Pack.spot (Nat.pow 81 7)) (@Tropic.spot_intro _ _ 7 _ 81 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 0)) (Tropic.Pack.spot (Nat.pow 81 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 2))))) (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 3)) (Tropic.Pack.spot (Nat.pow 81 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 5))
        (Tropic.Pack.spot (Nat.pow 81 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 7)) (Tropic.Pack.spot (Nat.pow 81 6)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 9)) (Tropic.Pack.spot (Nat.pow 81 10))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 81 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 12)) (Tropic.Pack.spot (Nat.pow 81 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 11))))))) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 14)) (Tropic.Pack.spot (Nat.pow 81 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 17)) (Tropic.Pack.spot (Nat.pow 81 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 19))
        (Tropic.Pack.spot (Nat.pow 81 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 20)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 3)) (Tropic.Pack.spot (Nat.pow 81 20)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 21)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 22)) (Tropic.Pack.spot (Nat.pow 81 23))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 81 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 24)) (Tropic.Pack.spot (Nat.pow 81 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 13)))))))) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 8)) (Tropic.Pack.spot (Nat.pow 81 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 26)))))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 27)) (Tropic.Pack.spot (Nat.pow 81 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 26)))) (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 28)) (Tropic.Pack.spot (Nat.pow 81 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 30))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 81 31)) (Tropic.Pack.spot (Nat.pow 81 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 30)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 32))))
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 33))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 1))
        (Tropic.Pack.spot (Nat.pow 81 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 34)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 35)) (Tropic.Pack.spot
        (Nat.pow 81 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 34))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 36)) (Tropic.Pack.spot (Nat.pow 81 33))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 81 37)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 38)) (Tropic.Pack.spot (Nat.pow 81 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 37)))))
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 39))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 15))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 29)))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 81 12))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 19)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 22)) (Tropic.Pack.plus
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 27))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 31))) (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 81 35)) (Tropic.Pack.spot (Nat.pow 81 38)))))) q314 0 (@Tropic.checked _ q54 _ 81 rfl rfl) (Mist.Rule.bridge_s q2 q13 false q114 q317) :)
   exact Classical.byContradiction q319)

lemma chord_triangle_ultra [Mist.Ultra w.v] :
    X.chord w x z ≤ max (X.chord w x y) (X.chord w y z) := by
  simpa [w.loss_ultra] using X.chord_triangle w x y z

lemma minor_le_chord (i j : X.ι) :
    w.v (X.coord x i * X.coord y j - X.coord x j * X.coord y i) ≤
      X.chord w x y * X.size w x * X.size w y := by
  rw [← X.wedge_coord]; exact w.le_wedge ..

lemma wedge_rep (a b : ℂ) :
    w.wedge (a • X.coord x) (b • X.coord y) =
      X.chord w x y * w.sup (a • X.coord x) * w.sup (b • X.coord y) := by
  rw [w.wedge_smul_left, w.wedge_smul_right, X.wedge_coord,
    w.sup_smul, w.sup_smul, X.sup_coord, X.sup_coord]
  ring

lemma chord_le_sub (a b : ℂ) :
    X.chord w x y * w.sup (a • X.coord x) ≤
      w.loss 2 * w.sup (a • X.coord x - b • X.coord y) := by
  rcases eq_or_ne b 0 with rfl | hb
  · rw [zero_smul, sub_zero]; (set_option backward.isDefEq.respectTransparency false in
                               let q2 := chord X w x y
                               let q3 := World.sup w (a • X.coord x)
                               have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                               let q5 := World.loss w 2
                               let q6 := Real.log q3
                               let q7 := Tropic.Op.add Mist.kit (Real.log q2) q6
                               let q8 := Tropic.Op.mul Mist.kit q2 q3
                               let q9 := Real.log q8
                               let q10 := Tropic.Op.sub Mist.kit q7 q9
                               let q11 := Real.log q5
                               let q12 := Tropic.Op.add Mist.kit q11 q6
                               let q13 := Tropic.Op.mul Mist.kit q5 q3
                               let q14 := Real.log q13
                               let q15 := Tropic.Op.sub Mist.kit q12 q14
                               let q16 := Tropic.Op.sub Mist.kit q9 q14
                               let q17 : (Tropic.Basis Mist.kit) := { base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => q6) (Tropic.fork Mist.kit 2 (fun h => q7)
                                                                        (Tropic.fork Mist.kit 3 (fun h => q10) fun h => q9))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => q11) (Tropic.fork Mist.kit 6 (fun h => q12) fun h =>
                                 q15)) (Tropic.fork Mist.kit 8 (fun h => q14) (Tropic.fork Mist.kit 9 (fun h => q16) fun h => Tropic.Op.sub Mist.kit (Real.log q2) q11))) }
                               have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q17 3 q10 23 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q17 4 q9 23 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q17 2 q7 23 rfl rfl)
                                 (Tropic.Op.subRow Mist.kit q7 q9)
                               have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q17 5 q11 23 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q17 1 q6 23 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q17 6 q12 23 rfl rfl) (@Eq.refl ℝ q12)
                               have q20 := Tropic.Lin.rzNeg Mist.kit q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) q19
                               have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q18) _ q20
                               have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 23 rfl rfl) rfl) _ q21
                               have q23 := Tropic.Lin.radd Mist.kit q17 q15 (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.spot_intro Mist.kit q17 7 q15 23 rfl rfl) q14 (Tropic.Pack.spot (Nat.pow 23 8))
                                 (Tropic.spot_intro Mist.kit q17 8 q14 23 rfl rfl) q12 (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.spot_intro Mist.kit q17 6 q12 23 rfl rfl) (Tropic.Op.subRow Mist.kit q12 q14)
                               have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q17 9 q16 23 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q17 8 q14 23 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q17 4 q9 23 rfl rfl)
                                 (Tropic.Op.subRow Mist.kit q9 q14)
                               have q25 := Tropic.Lin.rzNeg Mist.kit q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) q24
                               have q26 := Tropic.spot_intro Mist.kit q17 0 (Real.log q2) 23 rfl rfl
                               have q27 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q17 10 _ 23 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q17 5 q11 23 rfl rfl) _ _ q26 (Tropic.Op.subRow Mist.kit (Real.log q2) q11)
                               have q28 := Tropic.Lin.rzPlus Mist.kit q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) q23
                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))
                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) (Tropic.Lin.rzPlus _ _ _ q25 _ q27)
                               have q29 := Tropic.Lin.ofZero _ _ true q16 _ (Tropic.Lin.rzPlus _ _ _ q22 _ q28)
                               have q35 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q5)) (Tropic.Op.leSub Mist.kit q2 q5) (chord_le X w x y)
                               have q37 := fun (q34 : ¬Tropic.Good Mist.kit true false q5) => Mist.Rule.bridge_np q2 q5 true q35 q34 (chord_nonneg X w x y)
                               have q38 := @World.sup_smul w _ (@Finite.of_fintype X.ι X.fin) a (X.coord x)
                               have q39 := @World.sup_nonneg w _ (@Finite.of_fintype X.ι X.fin) (X.coord x)
                               let q40 := Tropic.Op.mul Mist.kit (DFunLike.coe (World.v w) a) (World.sup w (X.coord x))
                               have q41 := Tropic.Step.prod_sign Mist.kit (DFunLike.coe (World.v w) a) (World.sup w (X.coord x)) q40 rfl false false (@And.left _ _ (@Mist.Abs.basic _ _ _ a)) q39
                               have q42 := @Iff.mpr (Tropic.Good Mist.kit true false q3) (Tropic.Good Mist.kit true false q40) (Mist.Rule.eq_sign _ _ false q38) q41
                               have q43 := Tropic.Step.prod_sign _ _ _ q13 rfl _ _ (Classical.byContradiction q37) q42
                               have q63 := Tropic.spot_intro Mist.kit q17 10 (Tropic.Op.sub Mist.kit (Real.log q2) q11) 23 rfl rfl
                               have q70 := fun (q1 : ¬q2 * q3 ≤ q5 * q3) => have q33 := (fun (q31 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 q13)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub _ q8 q13) q31) :); have q45 := (fun
                                 (q30 : Tropic.Good Mist.kit false false q2) => have q44 := (Tropic.Step.prod_sign _ _ _ q8 rfl _ _ (Tropic.Step.of_zero Mist.kit q2 true q30) q42 :); (Mist.Rule.bridge_pn q8 q13 false q33 q43 q44 :) :);
                                 have q48 := (fun (q46 : Tropic.Good Mist.kit false false q3) => have q47 := (Tropic.Step.prod_sign Mist.kit q2 q3 q8 (@Eq.refl ℝ q8) false true (chord_nonneg X w x y)
                                 (Tropic.Step.of_zero Mist.kit q3 true q46) :); (Mist.Rule.bridge_pn q8 q13 false q33 q43 q47 :) :); have q49 := (Tropic.Step.prod_nz Mist.kit q2 q3 q8 rfl q45 q48 :);
                                 have q50 := (Tropic.Step.of_zero Mist.kit q10 false (Mist.Rule.log_mul _ _ _ rfl q49) :); have q51 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro Mist.kit q17 3 q10 23 rfl rfl) q50 :);
                                 have q52 := (Tropic.Lin.plus _ _ _ _ _ q29 (Tropic.Pack.spot (Nat.pow 23 3)) q51 :); have q56 := (fun (q53 : Tropic.Good Mist.kit false false q5) => have q54 := (Mist.Rule.bridge_nn q2 q5 true q35
                                 (Tropic.Step.of_zero Mist.kit q5 true q53) :); have q55 := (Tropic.Step.prod_sign Mist.kit q2 q3 q8 (@Eq.refl ℝ q8) true false q54 q42 :); (Mist.Rule.bridge_pn q8 q13 false q33 q43 q55 :) :);
                                 have q57 := (Tropic.Step.prod_nz Mist.kit q5 q3 q13 rfl q56 q48 :); have q58 := (Tropic.Step.of_zero Mist.kit q15 true (Mist.Rule.log_mul _ _ _ rfl q57) :); have q59 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _
                                 (Tropic.spot_intro Mist.kit q17 7 q15 23 rfl rfl) q58 :); have q62 := (fun (q60 : Tropic.Good Mist.kit true true q2) => Mist.Rule.bridge_pn q8 q13 false q33 q43
                                 (Tropic.Step.prod_sign _ _ _ q8 rfl _ _ q60 q42) :); have q64 := (Tropic.Lin.ofGood _ _ true q16 true _ _ q63 (Mist.Rule.bridge_lr q2 q5 false q35 q62) :); have q65 := (Tropic.Lin.plus _ _ _ _
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q59 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q64 :); have q68 := (fun (q66 : Tropic.Good Mist.kit true true q13) =>
                                 Tropic.Step.prod_nz Mist.kit q5 q3 q13 (@Eq.refl ℝ q13) q56 q48 (Tropic.Step.sign_zero _ _ q43 q66) :);
                                 (Tropic.Lin.finish Mist.kit q17 true q16 true (Tropic.Pack.spot (Nat.pow 23 9)) (@Tropic.spot_intro _ _ 9 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10))
                                    (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))))) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) (Tropic.Lin.plus _ _ _ _ _ q52 _ q65) 0 (@Tropic.checked _ q17 _ 23 rfl rfl) (Mist.Rule.bridge_s q8 q13 false q33 q68) :)
                               exact Classical.byContradiction q70)
  exact le_of_mul_le_mul_right (by rw [← X.wedge_rep]; exact w.wedge_le_sub ..)
    (show 0 < w.sup (b • X.coord y) by (set_option backward.isDefEq.respectTransparency false in
                                        let q2 := World.sup w (b • X.coord y)
                                        let q4 := World.sup w (X.coord y)
                                        have q7 := fun (q5 : Tropic.Good Mist.kit false false (DFunLike.coe (World.v w) b)) => have q6 := (Iff.mp (@And.right _ _ (@Mist.Abs.basic _ _ _ b)) q5 :); (Iff.mp (Iff.refl (¬b = 0)) hb q6 :)
                                        have q9 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q2
                                        have q12 := @World.sup_smul w _ (@Finite.of_fintype X.ι X.fin) b (X.coord y)
                                        have q14 := @World.sup_nonneg w _ (@Finite.of_fintype X.ι X.fin) (X.coord y)
                                        have q15 := Tropic.Step.prod_sign Mist.kit (DFunLike.coe (World.v w) b) q4 (Tropic.Op.mul Mist.kit (DFunLike.coe (World.v w) b) q4) rfl false false (@And.left _ _ (@Mist.Abs.basic _ _ _ b)) q14
                                        have q16 := @Eq.refl ℝ (Tropic.Op.mul Mist.kit (DFunLike.coe (World.v w) b) q4)
                                        have q22 := fun (q1 : ¬0 < q2) => have q11 := (fun (q8 : ¬Tropic.Good Mist.kit true true q2) => have q10 := (@Iff.mpr (0 < q2) (¬Tropic.Good Mist.kit true true q2) q9 q8 :); (q1 q10 :) :);
                                          have q13 := (@Iff.mp (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true (Tropic.Op.mul Mist.kit (DFunLike.coe (World.v w) b) q4)) (Mist.Rule.eq_sign _ _ true q12)
                                          (Classical.byContradiction q11) :); have q18 := (fun (q3 : ¬Tropic.Good Mist.kit false false q4) => Tropic.Step.prod_nz Mist.kit (DFunLike.coe (World.v w) b) q4 (Tropic.Op.mul Mist.kit (DFunLike.coe
                                          (World.v w) b) q4) q16 q7 q3 (Tropic.Step.sign_zero _ _ q15 q13) :); have q19 := (Tropic.Step.of_zero Mist.kit q4 true (Classical.byContradiction q18) :); have q20 := (@Iff.mp
                                          (Tropic.Good Mist.kit true true q4) (Tropic.Good Mist.kit true true (size X w y)) (Mist.Rule.eq_sign _ _ true (sup_coord X w y)) q19 :); have q21 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit)
                                          (size X w y) true (@Iff.mp _ _ (@Tropic.Op.leSub _ _ _) (@one_le_size X w y)) q20 :); (Tropic.Step.pos_one _ q21 :)
                                        exact Classical.byContradiction q22))

lemma coord_le_chord (i : X.ι) :
    w.v (X.coord x i) / X.size w x ≤
      w.loss 2 * max (X.chord w x y) (w.v (X.coord y i) / X.size w y) := by
  obtain ⟨j, hj⟩ := X.exists_peak w y
  have h := w.v_add
    (X.coord x i * X.coord y j - X.coord x j * X.coord y i)
    (X.coord x j * X.coord y i)
  rw [sub_add_cancel] at h
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := DFunLike.coe (World.v w) (X.coord x i)
   let q3 := size X w x
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q5 := World.loss w 2
   let q6 := chord X w x y
   let q7 := DFunLike.coe (World.v w) (X.coord y i)
   let q8 := size X w y
   let q9 := Tropic.Op.inv Mist.kit q3
   let q10 := Tropic.Op.div Mist.kit q2 q3
   let q11 := Real.log q10
   let q12 := Tropic.Op.div Mist.kit q7 q8
   let q13 := Tropic.Op.sup Mist.kit q6 q12
   let q14 := Tropic.Op.mul Mist.kit q5 q13
   let q15 := Real.log q14
   let q16 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q13)) q15
   let q17 := Tropic.Op.sub Mist.kit q11 q15
   let q18 := DFunLike.coe (World.v w) (X.coord x i * X.coord y j - X.coord x j * X.coord y i)
   let q19 := DFunLike.coe (World.v w) (X.coord x j * X.coord y i)
   let q20 := Tropic.Op.sup Mist.kit q18 q19
   let q21 := Tropic.Op.mul Mist.kit q5 q20
   let q22 := DFunLike.coe (World.v w) (X.coord x i * X.coord y j)
   let q23 := DFunLike.coe (World.v w) (X.coord y j)
   let q24 := Tropic.Op.mul Mist.kit q6 q3
   let q25 := Real.log q24
   let q26 := Tropic.Op.mul Mist.kit q24 q8
   let q27 := Tropic.Op.mul Mist.kit q2 q23
   let q28 := Tropic.Op.inv Mist.kit q8
   let q29 := DFunLike.coe (World.v w) (X.coord x j)
   let q30 := Tropic.Op.mul Mist.kit q29 q7
   let q31 : (Tropic.Basis Mist.kit) := { base := 75, env := Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q9) (Tropic.fork Mist.kit 1 (fun h =>
                                            Real.log q3) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 3 (fun h => Real.log q2) (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q9)) fun h =>
                                            Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q9)) q11))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => q11) (Tropic.fork Mist.kit 7 (fun h =>
                                            Tropic.Op.sub Mist.kit (Real.log q13) (Real.log q6)) fun h => Real.log q6)) (Tropic.fork Mist.kit 9 (fun h => Real.log q13) (Tropic.fork Mist.kit 10 (fun h => Real.log q5) fun h =>
                                            Tropic.Op.add Mist.kit (Real.log q5) (Real.log q13))))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 12 (fun h => q16) (Tropic.fork Mist.kit 13 (fun h => q15) fun h =>
                                            q17)) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Real.log q20) (Real.log q18)) (Tropic.fork Mist.kit 16 (fun h => Real.log q18) fun h => Real.log q20))) (Tropic.fork Mist.kit 20
                                            (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q20)) (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5)
                                            (Real.log q20)) (Real.log q21)) fun h => Real.log q21)) (Tropic.fork Mist.kit 21 (fun h => Tropic.Op.sub Mist.kit (Real.log q22) (Real.log q21)) (Tropic.fork Mist.kit 22 (fun h => Real.log q22)
                                            fun h => Real.log q23))))) (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 24 (fun h => Real.log q8) (Tropic.fork Mist.kit 25 (fun h =>
     Tropic.Op.add Mist.kit (Real.log q6) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q3)) q25)) (Tropic.fork Mist.kit 27 (fun h => q25) (Tropic.fork Mist.kit 28 (fun h =>
     Tropic.Op.add Mist.kit q25 (Real.log q8)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q25 (Real.log q8)) (Real.log q26)))) (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 30 (fun h => Real.log q26) (Tropic.fork Mist.kit 31
     (fun h => Tropic.Op.sub Mist.kit (Real.log q18) (Real.log q26)) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q23))) (Tropic.fork Mist.kit 33 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2)
     (Real.log q23)) (Real.log q27)) (Tropic.fork Mist.kit 34 (fun h => Real.log q27) fun h => Real.log q28)))) (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 38 (Tropic.fork Mist.kit 36 (fun h => Real.log q7) (Tropic.fork Mist.kit 37
     (fun h => Tropic.Op.add Mist.kit (Real.log q7) (Real.log q28)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q7) (Real.log q28)) (Real.log q12))) (Tropic.fork Mist.kit 39 (fun h => Real.log q12)
     (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit (Real.log q13) (Real.log q12)) fun h => Tropic.Op.sub Mist.kit (Real.log q20) (Real.log q19)))) (Tropic.fork Mist.kit 44 (Tropic.fork Mist.kit 42 (fun h => Real.log q19)
     (Tropic.fork Mist.kit 43 (fun h => Real.log q29) fun h => Tropic.Op.add Mist.kit (Real.log q29) (Real.log q7))) (Tropic.fork Mist.kit 45 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q29) (Real.log q7))
     (Real.log q30)) (Tropic.fork Mist.kit 46 (fun h => Real.log q30) fun h => Tropic.Op.sub Mist.kit (Real.log q29) (Real.log q3)))))) }
   have q32 := Tropic.spot_intro Mist.kit q31 0 (Real.log q9) 75 rfl rfl
   have q33 := Tropic.spot_intro Mist.kit q31 1 (Real.log q3) 75 rfl rfl
   have q34 := Tropic.spot_intro Mist.kit q31 2 (Tropic.Step.zero Mist.kit) 75 rfl rfl
   have q35 := Tropic.Lin.radd _ _ _ _ q32 _ _ q33 _ _ q34 (Mist.Rule.log_inv q3)
   have q36 := Tropic.spot_intro Mist.kit q31 3 (Real.log q2) 75 rfl rfl
   have q37 := Tropic.Lin.radd _ _ _ _ q36 _ _ q32 _ _ (@Tropic.spot_intro _ q31 4 _ 75 rfl rfl) rfl
   have q38 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q35) _ q37
   have q39 := Tropic.spot_intro Mist.kit q31 8 (Real.log q6) 75 rfl rfl
   have q40 := Tropic.spot_intro Mist.kit q31 7 (Tropic.Op.sub Mist.kit (Real.log q13) (Real.log q6)) 75 rfl rfl
   have q41 := Tropic.spot_intro Mist.kit q31 9 (Real.log q13) 75 rfl rfl
   have q42 := Tropic.Op.subRow Mist.kit (Real.log q13) (Real.log q6)
   have q43 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q40 _ _ q39 _ _ q41 q42)
   have q44 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q31 _ _ (@Tropic.spot_intro _ q31 10 _ 75 rfl rfl) _ _ q41 _ _ (@Tropic.spot_intro _ q31 11 _ 75 rfl rfl) rfl)
   have q45 := Tropic.spot_intro Mist.kit q31 5 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q9)) q11) 75 rfl rfl
   have q46 := Tropic.spot_intro Mist.kit q31 4 (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q9)) 75 rfl rfl
   have q47 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q9)) q11
   have q48 := Tropic.Lin.radd _ _ _ _ q45 _ _ (Tropic.spot_intro Mist.kit q31 6 q11 75 rfl rfl) _ _ q46 q47
   have q49 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q48) _ (Tropic.Lin.rzPlus _ _ _ q43 _ q44)
   have q50 := Tropic.spot_intro Mist.kit q31 11 (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q13)) 75 rfl rfl
   have q51 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q13)) q15
   have q52 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q31 12 q16 75 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q31 13 q15 75 rfl rfl) _ _ q50 q51
   have q53 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q31 14 q17 75 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q31 13 q15 75 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q31 6 q11 75 rfl rfl) (Tropic.Op.subRow Mist.kit q11 q15)
   have q54 := Tropic.Lin.rzPlus _ _ _ q52 _ (Tropic.Lin.rzNeg _ _ _ q53)
   have q55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q31 _ _ (@Tropic.spot_intro _ q31 10 _ 75 rfl rfl) _ _ (@Tropic.spot_intro _ q31 17 _ 75 rfl rfl) _ _ (@Tropic.spot_intro _ q31 18 _ 75 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg _ q31 _
     (@Tropic.Lin.radd _ q31 _ _ (@Tropic.spot_intro _ q31 19 _ 75 rfl rfl) _ _ (@Tropic.spot_intro _ q31 20 _ 75 rfl rfl) _ _ (@Tropic.spot_intro _ q31 18 _ 75 rfl rfl) (@Tropic.Op.subRow _ _ _)))
   have q56 := Tropic.spot_intro Mist.kit q31 15 (Tropic.Op.sub Mist.kit (Real.log q20) (Real.log q18)) 75 rfl rfl
   have q57 := Tropic.spot_intro Mist.kit q31 16 (Real.log q18) 75 rfl rfl
   have q58 := Tropic.spot_intro Mist.kit q31 17 (Real.log q20) 75 rfl rfl
   have q59 := Tropic.Op.subRow Mist.kit (Real.log q20) (Real.log q18)
   have q60 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q56 _ _ q57 _ _ q58 q59) _ q55
   have q61 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q38 _ q49) _ (Tropic.Lin.rzPlus _ _ _ q54 _ q60)
   have q62 := Tropic.spot_intro Mist.kit q31 23 (Real.log q23) 75 rfl rfl
   have q63 := Tropic.spot_intro Mist.kit q31 24 (Real.log q8) 75 rfl rfl
   have q64 := Tropic.Lin.req _ _ _ _ q62 _ _ q63 (Mist.Rule.eq_log _ _ (Peak.eq hj))
   have q65 := Tropic.spot_intro Mist.kit q31 21 (Tropic.Op.sub Mist.kit (Real.log q22) (Real.log q21)) 75 rfl rfl
   have q66 := Tropic.spot_intro Mist.kit q31 20 (Real.log q21) 75 rfl rfl
   have q67 := Tropic.spot_intro Mist.kit q31 22 (Real.log q22) 75 rfl rfl
   have q68 := Tropic.Op.subRow Mist.kit (Real.log q22) (Real.log q21)
   have q69 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q65 _ _ q66 _ _ q67 q68) _ q64
   have q70 := Tropic.spot_intro Mist.kit q31 26 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q3)) q25) 75 rfl rfl
   have q71 := Tropic.spot_intro Mist.kit q31 25 (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q3)) 75 rfl rfl
   have q72 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q3)) q25
   have q73 := Tropic.Lin.radd _ _ _ _ q70 _ _ (Tropic.spot_intro Mist.kit q31 27 q25 75 rfl rfl) _ _ q71 q72
   have q74 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q31 27 q25 75 rfl rfl) _ _ q63 _ _ (@Tropic.spot_intro _ q31 28 _ 75 rfl rfl) rfl
   have q75 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q73) _ q74
   have q76 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q31 _ _ q39 _ _ q33 _ _ (@Tropic.spot_intro _ q31 25 _ 75 rfl rfl) rfl) _ q75
   have q77 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q31 _ _ (@Tropic.spot_intro _ q31 29 _ 75 rfl rfl) _ _ (@Tropic.spot_intro _ q31 30 _ 75 rfl rfl) _ _ (@Tropic.spot_intro _ q31 28 _ 75 rfl rfl) (@Tropic.Op.subRow _ _ _))
   have q78 := Tropic.spot_intro Mist.kit q31 31 (Tropic.Op.sub Mist.kit (Real.log q18) (Real.log q26)) 75 rfl rfl
   have q79 := Tropic.spot_intro Mist.kit q31 30 (Real.log q26) 75 rfl rfl
   have q80 := Tropic.Op.subRow Mist.kit (Real.log q18) (Real.log q26)
   have q81 := Tropic.Lin.rzPlus _ _ _ q77 _ (Tropic.Lin.radd _ _ _ _ q78 _ _ q79 _ _ q57 q80)
   have q82 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q31 _ _ (@Tropic.spot_intro _ q31 33 _ 75 rfl rfl) _ _ (@Tropic.spot_intro _ q31 34 _ 75 rfl rfl) _ _ (@Tropic.spot_intro _ q31 32 _ 75 rfl rfl) (@Tropic.Op.subRow _ _ _)) _
     (@Tropic.Lin.req _ q31 _ _ q67 _ _ (@Tropic.spot_intro _ q31 34 _ 75 rfl rfl) (@Mist.Rule.eq_log q22 q27 (@Mist.Abs.mul _ _ _ _ _)))
   have q83 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q31 _ (@Tropic.Lin.radd _ q31 _ _ q36 _ _ q62 _ _ (@Tropic.spot_intro _ q31 32 _ 75 rfl rfl) rfl)) _ q82
   have q84 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q69 _ q76) _ (Tropic.Lin.rzPlus _ _ _ q81 _ q83)
   have q85 := Tropic.Lin.ofZero _ _ true q17 _ (Tropic.Lin.rzPlus _ _ _ q61 _ q84)
   have q86 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
   have q92 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q5)) (Tropic.Op.leSub Mist.kit q6 q5) (chord_le X w x y)
   have q94 := fun (q91 : ¬Tropic.Good Mist.kit true false q5) => Mist.Rule.bridge_np q6 q5 true q92 q91 (chord_nonneg X w x y)
   have q95 := Tropic.Step.inv_good Mist.kit q8 q28 rfl true false
   have q96 := @Iff.mp (Tropic.Good Mist.kit true false q23) (Tropic.Good Mist.kit true false q8) (Mist.Rule.eq_sign _ _ false (Peak.eq hj)) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
   have q97 := Tropic.Step.prod_sign _ q7 _ q12 (Tropic.Op.divRow Mist.kit q7 q8) false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Iff.mpr q95 q96)
   have q98 := Mist.Rule.bridge_nn q13 q12 false (Tropic.Op.maxY Mist.kit q6 q12) q97
   have q99 := Tropic.Step.prod_sign _ _ q13 q14 rfl _ false (Classical.byContradiction q94) q98
   have q100 := Tropic.Step.inv_good Mist.kit q3 q9 rfl true false
   have q102 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q29 q3)) (Tropic.Op.leSub Mist.kit q29 q3) (@And.left _ _ (@le_size' X w x j))
   have q103 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (X.coord x j)
   have q105 := fun (q101 : ¬Tropic.Good Mist.kit true false q3) => Mist.Rule.bridge_np q29 q3 true q102 q101 (And.left q103)
   have q109 := Tropic.Step.inv_good Mist.kit q3 q9 rfl true true
   have q119 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q8
   have q120 := @Iff.mp (1 ≤ q8) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q8)) q119 (one_le_size X w y)
   have q123 := fun (q118 : Tropic.Good Mist.kit false false q23) => have q121 := (@Iff.mp (Tropic.Good Mist.kit true true q23) (Tropic.Good Mist.kit true true q8) (Mist.Rule.eq_sign _ _ true (Peak.eq hj))
     (Tropic.Step.of_zero Mist.kit q23 true q118) :); have q122 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q8 true q120 q121 :); (Tropic.Step.pos_one _ q122 :)
   have q124 := @Mist.Abs.mul ℂ Complex.instField (World.v w) (X.coord x i) (X.coord y j)
   have q126 := Tropic.spot_intro Mist.kit q31 35 (Real.log q28) 75 rfl rfl
   have q127 := Tropic.Lin.radd _ _ _ _ q126 _ _ q63 _ _ q34 (Mist.Rule.log_inv q8)
   have q128 := Tropic.Lin.rzPlus _ _ _ q127 _ (@Tropic.Lin.rzNeg _ q31 _ (@Tropic.Lin.radd _ q31 _ _ (@Tropic.spot_intro _ q31 36 _ 75 rfl rfl) _ _ q126 _ _ (@Tropic.spot_intro _ q31 37 _ 75 rfl rfl) rfl))
   have q129 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q48) _ q128
   have q130 := Tropic.spot_intro Mist.kit q31 40 (Tropic.Op.sub Mist.kit (Real.log q13) (Real.log q12)) 75 rfl rfl
   have q131 := Tropic.spot_intro Mist.kit q31 39 (Real.log q12) 75 rfl rfl
   have q132 := Tropic.Op.subRow Mist.kit (Real.log q13) (Real.log q12)
   have q133 := Tropic.Lin.radd _ _ _ _ q130 _ _ q131 _ _ q41 q132
   have q134 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q133) _ q44
   have q135 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q31 _ _ (@Tropic.spot_intro _ q31 38 _ 75 rfl rfl) _ _ (@Tropic.spot_intro _ q31 39 _ 75 rfl rfl) _ _ (@Tropic.spot_intro _ q31 37 _ 75 rfl rfl) (@Tropic.Op.subRow _ _ _)) _ q134
   have q136 := Tropic.spot_intro Mist.kit q31 41 (Tropic.Op.sub Mist.kit (Real.log q20) (Real.log q19)) 75 rfl rfl
   have q137 := Tropic.spot_intro Mist.kit q31 42 (Real.log q19) 75 rfl rfl
   have q138 := Tropic.Op.subRow Mist.kit (Real.log q20) (Real.log q19)
   have q139 := Tropic.Lin.radd _ _ _ _ q136 _ _ q137 _ _ q58 q138
   have q140 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q53) _ q139
   have q141 := Tropic.Lin.rzPlus _ _ _ q135 _ (Tropic.Lin.rzPlus _ _ _ q52 _ q140)
   have q142 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q38 _ q129) _ q141
   have q143 := Tropic.Lin.rzPlus _ _ _ q64 _ (@Tropic.Lin.rzNeg _ q31 _ (@Tropic.Lin.radd _ q31 _ _ q36 _ _ q62 _ _ (@Tropic.spot_intro _ q31 32 _ 75 rfl rfl) rfl))
   have q144 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q65 _ _ q66 _ _ q67 q68) _ q143
   have q145 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q31 _ _ (@Tropic.spot_intro _ q31 33 _ 75 rfl rfl) _ _ (@Tropic.spot_intro _ q31 34 _ 75 rfl rfl) _ _ (@Tropic.spot_intro _ q31 32 _ 75 rfl rfl) (@Tropic.Op.subRow _ _ _)) _
     (@Tropic.Lin.rzPlus _ q31 _ (@Tropic.Lin.req _ q31 _ _ q67 _ _ (@Tropic.spot_intro _ q31 34 _ 75 rfl rfl) (@Mist.Rule.eq_log q22 q27 q124)) _ (@Tropic.Lin.radd _ q31 _ _ (@Tropic.spot_intro _ q31 43 _ 75 rfl rfl) _ _
     (@Tropic.spot_intro _ q31 36 _ 75 rfl rfl) _ _ (@Tropic.spot_intro _ q31 44 _ 75 rfl rfl) rfl))
   have q146 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q31 _ _ q137 _ _ (@Tropic.spot_intro _ q31 46 _ 75 rfl rfl) (@Mist.Rule.eq_log q19 q30 (@Mist.Abs.mul _ _ _ _ _)))
   have q147 := Tropic.spot_intro Mist.kit q31 43 (Real.log q29) 75 rfl rfl
   have q148 := Tropic.Op.subRow Mist.kit (Real.log q29) (Real.log q3)
   have q149 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q31 47 _ 75 rfl rfl) _ _ q33 _ _ q147 q148
   have q150 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q31 _ (@Tropic.Lin.radd _ q31 _ _ (@Tropic.spot_intro _ q31 45 _ 75 rfl rfl) _ _ (@Tropic.spot_intro _ q31 46 _ 75 rfl rfl) _ _ (@Tropic.spot_intro _ q31 44 _ 75 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) _ (Tropic.Lin.rzPlus _ _ _ q146 _ q149)
   have q151 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q55 _ q144) _ (Tropic.Lin.rzPlus _ _ _ q145 _ q150)
   have q152 := Tropic.Lin.ofZero _ _ true q17 _ (Tropic.Lin.rzPlus _ _ _ q142 _ q151)
   have q156 := @Mist.Abs.mul ℂ Complex.instField (World.v w) (X.coord x j) (X.coord y i)
   have q162 := @Iff.mp (Tropic.Good Mist.kit true false q22) (Tropic.Good Mist.kit true false q27) (Mist.Rule.eq_sign _ _ false q124) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
   have q166 := Tropic.Step.inv_good Mist.kit q8 q28 rfl true true
   have q168 := fun (q165 : Tropic.Good Mist.kit false false q28) => have q167 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q8 true q120 (Iff.mp q166 (Tropic.Step.of_zero _ _ true q165)) :); (Tropic.Step.pos_one _ q167 :)
   have q179 := Mist.Rule.bridge_nn q20 q19 false (Tropic.Op.maxY Mist.kit q18 q19) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
   have q211 := Tropic.spot_intro Mist.kit q31 33 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q23)) (Real.log q27)) 75 rfl rfl
   have q274 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (X.coord x i)
   have q283 := Tropic.Step.inv_good Mist.kit q8 q28 rfl false false
   have q286 := fun (q282 : Tropic.Good Mist.kit false false q8) => have q284 := (Iff.mp q166 (Tropic.Step.of_zero _ _ true (Iff.mpr q283 q282)) :); have q285 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q8 true q120 q284 :);
     (Tropic.Step.pos_one _ q285 :)
   have q304 := fun (q1 : ¬q2 / q3 ≤ q5 * max q6 (q7 / q8)) => have q90 := (fun (q88 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 q14)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub _ q10 q14) q88) :); have q107 := (fun
     (q87 : Tropic.Good Mist.kit false false q2) => have q106 := (Tropic.Step.prod_sign _ _ _ q10 (Tropic.Op.divRow Mist.kit q2 q3) _ _ (Tropic.Step.of_zero Mist.kit q2 true q87) (Iff.mpr q100 (Classical.byContradiction q105)) :);
     (Mist.Rule.bridge_pn q10 q14 false q90 q99 q106 :) :); have q112 := (fun (q108 : Tropic.Good Mist.kit false false q9) => have q110 := (Tropic.Step.of_zero Mist.kit q3 true (@Iff.mp _ _ (@Tropic.Step.inv_good _ q3 q9 rfl _ _) q108) :);
     have q111 := (Tropic.Step.prod_sign _ q2 _ q10 (Tropic.Op.divRow Mist.kit q2 q3) false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Iff.mpr q109 q110) :); (Mist.Rule.bridge_pn q10 q14 false q90 q99 q111 :) :);
     have q113 := (Tropic.Step.prod_nz Mist.kit q2 q9 q10 (Tropic.Op.divRow Mist.kit q2 q3) q107 q112 :); have q114 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q2 q3) q113 :); have q115 := (Tropic.Step.of_zero Mist.kit
     (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q9)) q11) false q114 :); have q116 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 2))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q34 q86)
     (Tropic.Pack.spot (Nat.pow 75 5)) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q45 q115) :); have q153 := (Tropic.Lin.plus _ _ _ _ _ q152 (Tropic.Pack.spot (Nat.pow 75 5)) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q45 q115) :); have q184 := (fun
     (q178 : Tropic.Good Mist.kit false false q5) => have q180 := (Tropic.Step.prod_sign _ _ q20 q21 rfl _ false (Tropic.Step.of_zero Mist.kit q5 true q178) q179 :); have q181 := (Mist.Rule.bridge_nn q22 q21 true (@Iff.mp _ _
     (@Tropic.Op.leSub _ q22 q21) h) q180 :); have q182 := (@Iff.mp (Tropic.Good Mist.kit true true q22) (Tropic.Good Mist.kit true true q27) (Mist.Rule.eq_sign _ _ true q124) q181 :); (Tropic.Step.prod_nz Mist.kit q2 q23 q27
     (@Eq.refl ℝ q27) q107 q123 (Tropic.Step.sign_zero _ _ q162 q182) :) :); have q198 := (fun (q193 : Tropic.Good Mist.kit false false q20) => have q194 := (Tropic.Step.prod_sign _ _ _ q21 rfl _ _ (Classical.byContradiction q94)
     (Tropic.Step.of_zero _ _ true q193) :); have q195 := (Mist.Rule.bridge_nn q22 q21 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q22 q21) h) q194 :); have q196 := (@Iff.mp (Tropic.Good Mist.kit true true q22)
     (Tropic.Good Mist.kit true true q27) (Mist.Rule.eq_sign _ _ true q124) q195 :); (Tropic.Step.prod_nz Mist.kit q2 q23 q27 (@Eq.refl ℝ q27) q107 q123 (Tropic.Step.sign_zero _ _ q162 q196) :) :);
     have q199 := (Tropic.Step.prod_nz Mist.kit q5 q20 q21 (@Eq.refl ℝ q21) q184 q198 :); have q200 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q20)) (Real.log q21)) false
     (Mist.Rule.log_mul _ _ _ rfl q199) :); have q201 := (Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro _ q31 19 _ 75 rfl rfl) q200 :); have q205 := (fun (q202 : Tropic.Good Mist.kit true true q22) =>
     have q203 := (Tropic.Step.sign_zero _ _ q162 (@Iff.mp _ _ (Mist.Rule.eq_sign _ _ true q124) q202) :); (Tropic.Step.prod_nz Mist.kit q2 q23 q27 (@Eq.refl ℝ q27) q107 q123 q203 :) :); have q206 := (Mist.Rule.bridge_lr q22 q21 false
     (@Iff.mp _ _ (@Tropic.Op.leSub _ q22 q21) h) q205 :); have q207 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 75 19)) q201 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 21)))
     (Tropic.Lin.ofGood _ _ true q17 true _ _ q65 q206) :); have q212 := (Tropic.Step.prod_nz Mist.kit q2 q23 q27 rfl q107 q123 :); have q213 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2)
     (Real.log q23)) (Real.log q27)) true (Mist.Rule.log_mul _ _ _ rfl q212) :); have q241 := (fun (q125 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q20 q18)) => have q155 := (Tropic.Step.of_zero _ _ true
     (Tropic.Op.maxComp Mist.kit q18 q19 q125) :); have q164 := (fun (q154 : Tropic.Good Mist.kit false false q7) => have q157 := (Tropic.Step.prod_sign Mist.kit q29 q7 q30 (@Eq.refl ℝ q30) false true (And.left q103)
     (Tropic.Step.of_zero Mist.kit q7 true q154) :); have q158 := (@Iff.mpr (Tropic.Good Mist.kit true true q19) (Tropic.Good Mist.kit true true q30) (Mist.Rule.eq_sign _ _ true q156) q157 :);
     have q159 := (Tropic.Step.prod_sign _ _ q20 q21 rfl _ true (Classical.byContradiction q94) (Mist.Rule.bridge_nn q20 q19 true q155 q158) :); have q160 := (Mist.Rule.bridge_nn q22 q21 true (@Iff.mp _ _
     (@Tropic.Op.leSub _ q22 q21) h) q159 :); have q161 := (@Iff.mp (Tropic.Good Mist.kit true true q22) (Tropic.Good Mist.kit true true q27) (Mist.Rule.eq_sign _ _ true q124) q160 :); (Tropic.Step.prod_nz Mist.kit q2 q23 q27
     (@Eq.refl ℝ q27) q107 q123 (Tropic.Step.sign_zero _ _ q162 q161) :) :); have q169 := (Tropic.Step.prod_nz Mist.kit q7 q28 q12 (Tropic.Op.divRow Mist.kit q7 q8) q164 q168 :); have q170 := (Mist.Rule.log_mul _ _ _
     (Tropic.Op.divRow Mist.kit q7 q8) q169 :); have q171 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q7) (Real.log q28)) (Real.log q12)) true q170 :);
     have q172 := (Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro _ q31 38 _ 75 rfl rfl) q171 :); have q175 := (fun (q173 : Tropic.Good Mist.kit true true q12) => Tropic.Step.prod_nz Mist.kit q7 q28 q12
     (Tropic.Op.divRow Mist.kit q7 q8) q164 q168 (Tropic.Step.sign_zero _ _ q97 q173) :); have q176 := (Mist.Rule.bridge_l q13 q12 false (Tropic.Op.maxY Mist.kit q6 q12) q175 :);
     have q177 := (Tropic.Lin.ofGood _ _ true q17 false _ _ q130 q176 :); have q187 := (fun (q185 : Tropic.Good Mist.kit false false q13) => Mist.Rule.bridge_np q13 q12 false (Tropic.Op.maxY Mist.kit q6 q12) q175
     (Tropic.Step.of_zero _ _ true q185) :); have q188 := (Tropic.Step.prod_nz Mist.kit q5 q13 q14 (@Eq.refl ℝ q14) q184 q187 :); have q189 := (Tropic.Step.of_zero Mist.kit q16 true (Mist.Rule.log_mul _ _ _ rfl q188) :);
     have q190 := (Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro Mist.kit q31 12 q16 75 rfl rfl) q189 :); have q191 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 75 40)) q177 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 75 12))) q190 :); have q192 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 38))) q172 _ q191 :); have q208 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q18 q19 q125) :);
     have q209 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q20) (Real.log q19)) true q208 :); have q210 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 41)))
     (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q136 q209) _ q207 :); have q221 := (fun (q214 : Tropic.Good Mist.kit false false q29) => have q215 := (Tropic.Step.prod_sign _ _ q7 q30 rfl _ false (Tropic.Step.of_zero Mist.kit q29 true q214)
     (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :); have q216 := (@Iff.mpr (Tropic.Good Mist.kit true true q19) (Tropic.Good Mist.kit true true q30) (Mist.Rule.eq_sign _ _ true q156) q215 :);
     have q217 := (Tropic.Step.prod_sign _ _ q20 q21 rfl _ true (Classical.byContradiction q94) (Mist.Rule.bridge_nn q20 q19 true q155 q216) :); have q218 := (Mist.Rule.bridge_nn q22 q21 true (@Iff.mp _ _
     (@Tropic.Op.leSub _ q22 q21) h) q217 :); have q219 := (@Iff.mp (Tropic.Good Mist.kit true true q22) (Tropic.Good Mist.kit true true q27) (Mist.Rule.eq_sign _ _ true q124) q218 :); (Tropic.Step.prod_nz Mist.kit q2 q23 q27
     (@Eq.refl ℝ q27) q107 q123 (Tropic.Step.sign_zero _ _ q162 q219) :) :); have q222 := (Tropic.Step.prod_nz Mist.kit q29 q7 q30 rfl q221 q164 :); have q223 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
     (Real.log q29) (Real.log q7)) (Real.log q30)) false (Mist.Rule.log_mul _ _ _ rfl q222) :); have q224 := (Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro _ q31 45 _ 75 rfl rfl) q223 :); have q232 := (fun
     (q225 : Tropic.Good Mist.kit true true q29) => have q226 := (Tropic.Step.prod_sign _ _ q7 q30 rfl _ false q225 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :); have q227 := (@Iff.mpr (Tropic.Good Mist.kit true true q19)
     (Tropic.Good Mist.kit true true q30) (Mist.Rule.eq_sign _ _ true q156) q226 :); have q228 := (Tropic.Step.prod_sign _ _ q20 q21 rfl _ true (Classical.byContradiction q94) (Mist.Rule.bridge_nn q20 q19 true q155 q227) :);
     have q229 := (Mist.Rule.bridge_nn q22 q21 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q22 q21) h) q228 :); have q230 := (@Iff.mp (Tropic.Good Mist.kit true true q22) (Tropic.Good Mist.kit true true q27)
     (Mist.Rule.eq_sign _ _ true q124) q229 :); (Tropic.Step.prod_nz Mist.kit q2 q23 q27 (@Eq.refl ℝ q27) q107 q123 (Tropic.Step.sign_zero _ _ q162 q230) :) :); have q233 := (Tropic.Lin.ofGood _ _ true q17 true _ _
     (@Tropic.spot_intro _ q31 47 _ 75 rfl rfl) (Mist.Rule.bridge_lr q29 q3 false q102 q232) :); have q234 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 75 45)) q224 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 47))) q233 :);
     have q235 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 33))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q211 q213) _ q234 :); have q236 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q153 _ q192) _
     (Tropic.Lin.plus _ _ _ _ _ q210 _ q235) :); have q239 := (fun (q237 : Tropic.Good Mist.kit true true q14) => Tropic.Step.prod_nz Mist.kit q5 q13 q14 (@Eq.refl ℝ q14) q184 q187 (Tropic.Step.sign_zero _ _ q99 q237) :);
     (Tropic.Lin.finish Mist.kit q31 true q17 true (Tropic.Pack.spot (Nat.pow 75 14)) (Tropic.spot_intro Mist.kit q31 14 q17 75 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 0)) (Tropic.Pack.spot (Nat.pow 75 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 2))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 3)) (Tropic.Pack.spot (Nat.pow 75 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 75 5)) (Tropic.Pack.spot (Nat.pow 75 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 35)) (Tropic.Pack.spot (Nat.pow 75 24)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 36)) (Tropic.Pack.spot (Nat.pow 75 35))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 75 37)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 38)) (Tropic.Pack.spot (Nat.pow 75 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 37))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 40)) (Tropic.Pack.spot (Nat.pow 75 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 9))))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 10)) (Tropic.Pack.spot (Nat.pow 75 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 11))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 12))
     (Tropic.Pack.spot (Nat.pow 75 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 14)) (Tropic.Pack.spot (Nat.pow 75 13)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 41)) (Tropic.Pack.spot (Nat.pow 75 42))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 17))))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 10)) (Tropic.Pack.spot (Nat.pow 75 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 18)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 19)) (Tropic.Pack.spot (Nat.pow 75 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 18)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 75 21)) (Tropic.Pack.spot (Nat.pow 75 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 22)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 24))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 3)) (Tropic.Pack.spot (Nat.pow 75 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 32)))))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 33)) (Tropic.Pack.spot (Nat.pow 75 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 32)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 22))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 34)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 43)) (Tropic.Pack.spot (Nat.pow 75 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 44))))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 45)) (Tropic.Pack.spot (Nat.pow 75 46))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 44))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 42)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 46))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 47)) (Tropic.Pack.spot (Nat.pow 75 1))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 75 43))))))))) (Tropic.Pack.spot (Nat.pow 75 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 38))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 40)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 75 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 41))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 19)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 75 21))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 33))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 45)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 47))))))) q236 0
     (@Tropic.checked _ q31 _ 75 rfl rfl) (Mist.Rule.bridge_s q10 q14 false q90 q239) :) :); have q242 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q241) :); have q250 := (fun (q117 : Tropic.Good Mist.kit true true q6) =>
     have q243 := (Tropic.Step.prod_sign _ _ _ q24 rfl _ _ q117 (Classical.byContradiction q105) :); have q244 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ q243 q96 :); have q245 := (Mist.Rule.bridge_nn q18 q26 true (@Iff.mp _ _
     (@Tropic.Op.leSub _ q18 q26) (@minor_le_chord X w x y i j)) q244 :); have q246 := (Tropic.Step.prod_sign _ _ q20 q21 rfl _ true (Classical.byContradiction q94) (Mist.Rule.bridge_nn q20 q18 true q242 q245) :);
     have q247 := (Mist.Rule.bridge_nn q22 q21 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q22 q21) h) q246 :); have q248 := (@Iff.mp (Tropic.Good Mist.kit true true q22) (Tropic.Good Mist.kit true true q27)
     (Mist.Rule.eq_sign _ _ true q124) q247 :); (Tropic.Step.prod_nz Mist.kit q2 q23 q27 (@Eq.refl ℝ q27) q107 q123 (Tropic.Step.sign_zero _ _ q162 q248) :) :); have q251 := (Mist.Rule.bridge_l q13 q6 false
     (Tropic.Op.maxX Mist.kit q6 q12) q250 :); have q252 := (Tropic.Lin.ofGood _ _ true q17 false _ _ q40 q251 :); have q255 := (fun (q253 : Tropic.Good Mist.kit false false q13) => Mist.Rule.bridge_np q13 q6 false
     (Tropic.Op.maxX Mist.kit q6 q12) q250 (Tropic.Step.of_zero _ _ true q253) :); have q256 := (Tropic.Step.prod_nz Mist.kit q5 q13 q14 (@Eq.refl ℝ q14) q184 q255 :); have q257 := (Tropic.Step.of_zero Mist.kit q16 true
     (Mist.Rule.log_mul _ _ _ rfl q256) :); have q258 := (Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro Mist.kit q31 12 q16 75 rfl rfl) q257 :); have q259 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q241) :);
     have q260 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q20) (Real.log q18)) true q259 :); have q261 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 12))) q258 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 75 15))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q56 q260) :); have q262 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 75 7)) q252 _ q261 :); have q263 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q85 _ q116) _ q262 :); have q272 := (fun (q264 : Tropic.Good Mist.kit false false q6) => have q265 := (Tropic.Step.prod_sign _ _ _ q24 rfl _ _ (Tropic.Step.of_zero Mist.kit q6 true q264)
     (Classical.byContradiction q105) :); have q266 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ q265 q96 :); have q267 := (Mist.Rule.bridge_nn q18 q26 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q18 q26) (@minor_le_chord X w x y i j)) q266 :);
     have q268 := (Tropic.Step.prod_sign _ _ q20 q21 rfl _ true (Classical.byContradiction q94) (Mist.Rule.bridge_nn q20 q18 true q242 q267) :); have q269 := (Mist.Rule.bridge_nn q22 q21 true (@Iff.mp _ _
     (@Tropic.Op.leSub _ q22 q21) h) q268 :); have q270 := (@Iff.mp (Tropic.Good Mist.kit true true q22) (Tropic.Good Mist.kit true true q27) (Mist.Rule.eq_sign _ _ true q124) q269 :); (Tropic.Step.prod_nz Mist.kit q2 q23 q27
     (@Eq.refl ℝ q27) q107 q123 (Tropic.Step.sign_zero _ _ q162 q270) :) :); have q277 := (fun (q273 : Tropic.Good Mist.kit false false q3) => have q275 := (Iff.mpr q109 (Tropic.Step.of_zero Mist.kit q3 true q273) :);
     have q276 := (Tropic.Step.prod_sign Mist.kit q2 q9 q10 (Tropic.Op.divRow Mist.kit q2 q3) false true (And.left q274) q275 :); (Mist.Rule.bridge_pn q10 q14 false q90 q99 q276 :) :);
     have q278 := (Tropic.Step.prod_nz Mist.kit q6 q3 q24 rfl q272 q277 :); have q279 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q3)) q25) false
     (Mist.Rule.log_mul _ _ _ rfl q278) :); have q280 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 21))) (Tropic.Lin.ofGood _ _ true q17 true _ _ q65 q206) (Tropic.Pack.spot (Nat.pow 75 26))
     (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q70 q279) :); have q281 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 75 19)) q201 _ q280 :); have q287 := (Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz _ _ _ _ rfl q278 q286) :);
     have q288 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q25 (Real.log q8)) (Real.log q26)) false q287 :); have q289 := (Tropic.Lin.ofGood _ _ _ q17 _ _ _
     (@Tropic.spot_intro _ q31 29 _ 75 rfl rfl) q288 :); have q295 := (fun (q290 : Tropic.Good Mist.kit true true q18) => have q291 := (Tropic.Step.prod_sign _ _ q20 q21 rfl _ true (Classical.byContradiction q94)
     (Mist.Rule.bridge_nn q20 q18 true q242 q290) :); have q292 := (Mist.Rule.bridge_nn q22 q21 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q22 q21) h) q291 :); have q293 := (@Iff.mp (Tropic.Good Mist.kit true true q22)
     (Tropic.Good Mist.kit true true q27) (Mist.Rule.eq_sign _ _ true q124) q292 :); (Tropic.Step.prod_nz Mist.kit q2 q23 q27 (@Eq.refl ℝ q27) q107 q123 (Tropic.Step.sign_zero _ _ q162 q293) :) :);
     have q296 := (Mist.Rule.bridge_lr q18 q26 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q18 q26) (@minor_le_chord X w x y i j)) q295 :); have q297 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 31)))
     (Tropic.Lin.ofGood _ _ true q17 true _ _ q78 q296) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 33))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q211 q213) :); have q298 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 75 29)) q289 _ q297 :); have q299 := (Tropic.Lin.plus _ _ _ _ _ q263 _ (Tropic.Lin.plus _ _ _ _ _ q281 _ q298) :); have q302 := (fun (q300 : Tropic.Good Mist.kit true true q14) => Tropic.Step.prod_nz Mist.kit q5 q13 q14
     (@Eq.refl ℝ q14) q184 q255 (Tropic.Step.sign_zero _ _ q99 q300) :); (Tropic.Lin.finish Mist.kit q31 true q17 true (Tropic.Pack.spot (Nat.pow 75 14)) (@Tropic.spot_intro _ _ 14 _ 75 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                            (Nat.pow 75 0)) (Tropic.Pack.spot (Nat.pow 75 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                            (Nat.pow 75 3)) (Tropic.Pack.spot (Nat.pow 75 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 5)) (Tropic.Pack.spot (Nat.pow 75 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 4))))) (Tropic.Pack.plus
                                                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 7)) (Tropic.Pack.spot (Nat.pow 75 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 75 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 10)) (Tropic.Pack.spot (Nat.pow 75 9))) (Tropic.Pack.swap
                                                                            (Tropic.Pack.spot (Nat.pow 75 11)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 12))
                                                                            (Tropic.Pack.spot (Nat.pow 75 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                            (Nat.pow 75 14)) (Tropic.Pack.spot (Nat.pow 75 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.spot (Nat.pow 75 15)) (Tropic.Pack.spot (Nat.pow 75 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 17)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 10)) (Tropic.Pack.spot (Nat.pow 75 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 18)))) (Tropic.Pack.swap
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 19)) (Tropic.Pack.spot (Nat.pow 75 20))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 75 18))))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 21))
                                                                            (Tropic.Pack.spot (Nat.pow 75 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 22)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 23)) (Tropic.Pack.swap
                                                                            (Tropic.Pack.spot (Nat.pow 75 24))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 8)) (Tropic.Pack.spot (Nat.pow 75 1)))
                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 26))
                                                                            (Tropic.Pack.spot (Nat.pow 75 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 25))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 27))
                                                                            (Tropic.Pack.spot (Nat.pow 75 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 28))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 29)) (Tropic.Pack.spot (Nat.pow 75 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 28)))))
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 31)) (Tropic.Pack.spot (Nat.pow 75 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 16)))))
                                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 3)) (Tropic.Pack.spot (Nat.pow 75 23))) (Tropic.Pack.swap
                                                                            (Tropic.Pack.spot (Nat.pow 75 32))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 33)) (Tropic.Pack.spot (Nat.pow 75 34)))
                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 32)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 22)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 75 34))))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 2))) (Tropic.Pack.spot (Nat.pow 75 5)))) (Tropic.Pack.plus
                                                                            (Tropic.Pack.spot (Nat.pow 75 7)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 15))))))
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 19)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 21))) (Tropic.Pack.spot
                                                                            (Nat.pow 75 26)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 29)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 31))) (Tropic.Pack.swap
                                                                            (Tropic.Pack.spot (Nat.pow 75 33))))))) q299 0 (@Tropic.checked _ q31 _ 75 rfl rfl) (Mist.Rule.bridge_s q10 q14 false q90 q302) :)
   exact Classical.byContradiction q304)

lemma Peak.of_chord_lt_one {X : PV} {w : World} [Mist.Ultra w.v] {x y : X} {i : X.ι}
    (hx : X.Peak w x i) (h : X.chord w x y < 1) : X.Peak w y i := by
  unfold Peak
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := DFunLike.coe (World.v w) (X.coord y i)
   let q3 := size X w y
   let q4 := DFunLike.coe (World.v w) (X.coord x i)
   let q5 := size X w x
   let q6 := Tropic.Step.one Mist.kit
   let q7 := chord X w x y
   let q8 := Real.log q7
   let q9 := Tropic.Op.sub Mist.kit (Real.log q6) q8
   let q10 := Tropic.Op.inv Mist.kit q5
   let q11 := Tropic.Op.div Mist.kit q4 q5
   let q12 := Real.log q11
   let q13 := Tropic.Op.div Mist.kit q2 q3
   let q14 := Tropic.Op.sup Mist.kit q7 q13
   let q15 := Real.log q14
   have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q17 := World.loss w 2
   let q18 := Tropic.Op.mul Mist.kit q17 q14
   let q19 := Real.log q18
   let q20 := Real.log q2
   let q21 := Tropic.Op.sub Mist.kit q20 (Real.log q3)
   let q22 := Tropic.Op.inv Mist.kit q3
   let q23 := Real.log q13
   let q24 := Tropic.Op.sub Mist.kit q15 q23
   let q25 : (Tropic.Basis Mist.kit) := { base := 45, env := Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) (Tropic.fork Mist.kit 1 (fun h => Real.log q5) fun h => q9))
                                            (Tropic.fork Mist.kit 3 (fun h => q8) (Tropic.fork Mist.kit 4 (fun h => Real.log q6) fun h => Real.log q10))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Tropic.Step.zero Mist.kit)
                                            (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q10)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q10)) q12))
                                            (Tropic.fork Mist.kit 9 (fun h => q12) (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit q15 q8) fun h => q15)))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 12
     (fun h => Real.log q17) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.add Mist.kit (Real.log q17) q15) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q17) q15) q19)) (Tropic.fork Mist.kit 15 (fun h => q19)
     (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit q12 q19) fun h => q21))) (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 18 (fun h => Real.log q3) (Tropic.fork Mist.kit 19 (fun h => q20) fun h => Real.log q22))
     (Tropic.fork Mist.kit 22 (Tropic.fork Mist.kit 21 (fun h => Tropic.Op.add Mist.kit q20 (Real.log q22)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q20 (Real.log q22)) q23) (Tropic.fork Mist.kit 23 (fun h => q23) fun h =>
     q24)))) }
   have q26 := Tropic.spot_intro Mist.kit q25 0 (Real.log q4) 45 rfl rfl
   have q27 := Tropic.spot_intro Mist.kit q25 1 (Real.log q5) 45 rfl rfl
   have q28 := Tropic.Lin.req _ _ _ _ q26 _ _ q27 (Mist.Rule.eq_log _ _ (eq hx))
   have q29 := Tropic.spot_intro Mist.kit q25 4 (Real.log q6) 45 rfl rfl
   have q30 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q25 2 q9 45 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q25 3 q8 45 rfl rfl) _ _ q29 (Tropic.Op.subRow Mist.kit (Real.log q6) q8)
   have q31 := Tropic.Lin.rzPlus _ _ _ q28 _ (Tropic.Lin.rzNeg _ _ _ q30)
   have q32 := Tropic.spot_intro Mist.kit q25 5 (Real.log q10) 45 rfl rfl
   have q33 := Tropic.spot_intro Mist.kit q25 6 (Tropic.Step.zero Mist.kit) 45 rfl rfl
   have q34 := Tropic.Lin.radd _ _ _ _ q32 _ _ q27 _ _ q33 (Mist.Rule.log_inv q5)
   have q35 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q25 _ _ q26 _ _ q32 _ _ (@Tropic.spot_intro _ q25 7 _ 45 rfl rfl) rfl)
   have q36 := Tropic.spot_intro Mist.kit q25 8 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q10)) q12) 45 rfl rfl
   have q37 := Tropic.spot_intro Mist.kit q25 7 (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q10)) 45 rfl rfl
   have q38 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q10)) q12
   have q39 := Tropic.Lin.radd _ _ _ _ q36 _ _ (Tropic.spot_intro Mist.kit q25 9 q12 45 rfl rfl) _ _ q37 q38
   have q40 := Tropic.Lin.rzPlus _ _ _ q34 _ (Tropic.Lin.rzPlus _ _ _ q35 _ q39)
   have q41 := Tropic.spot_intro Mist.kit q25 12 (Real.log q17) 45 rfl rfl
   have q42 := Mist.Rule.eq_log _ q6 (@World.loss_ultra _ qi1 2)
   have q43 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.req _ _ _ _ q41 _ _ q29 q42)
   have q44 := Tropic.spot_intro Mist.kit q25 16 (Tropic.Op.sub Mist.kit q12 q19) 45 rfl rfl
   have q45 := Tropic.Lin.radd _ _ _ _ q44 _ _ (Tropic.spot_intro Mist.kit q25 15 q19 45 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q25 9 q12 45 rfl rfl) (Tropic.Op.subRow Mist.kit q12 q19)
   have q46 := Tropic.spot_intro Mist.kit q25 14 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q17) q15) q19) 45 rfl rfl
   have q47 := Tropic.spot_intro Mist.kit q25 13 (Tropic.Op.add Mist.kit (Real.log q17) q15) 45 rfl rfl
   have q48 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q17) q15) q19
   have q49 := Tropic.Lin.radd _ _ _ _ q46 _ _ (Tropic.spot_intro Mist.kit q25 15 q19 45 rfl rfl) _ _ q47 q48
   have q50 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q49) _ (Tropic.Lin.rzPlus _ _ _ q45 _ q43)
   have q51 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q25 10 _ 45 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q25 3 q8 45 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q25 11 q15 45 rfl rfl) (Tropic.Op.subRow Mist.kit q15 q8)
   have q52 := Tropic.Lin.radd _ _ _ _ q41 _ _ (Tropic.spot_intro Mist.kit q25 11 q15 45 rfl rfl) _ _ q47 rfl
   have q53 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q51 _ q52) _ q50
   have q54 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q31 _ q40) _ q53
   have q55 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
   have q56 := Tropic.Step.of_zero Mist.kit (Real.log q6) true Real.log_one
   have q57 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 4))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q29 q56) 2
   have q58 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 6)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q33 q55) _ q57
   have q59 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q54) _ q58
   have q63 := fun (q61 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q7)) => @Iff.mp (q7 < 1) _ (Tropic.Op.ltNot Mist.kit q7 q6) h (@Iff.mpr _ _ (@Tropic.Op.leSub _ q6 q7) q61)
   have q64 := @Iff.mp (1 ≤ q5) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q5)) (Tropic.Op.leSub Mist.kit q6 q5) (one_le_size X w x)
   have q67 := fun (q60 : Tropic.Good Mist.kit false false q4) => have q65 := (@Iff.mp (Tropic.Good Mist.kit true true q4) (Tropic.Good Mist.kit true true q5) (Mist.Rule.eq_sign _ _ true (eq hx))
     (Tropic.Step.of_zero Mist.kit q4 true q60) :); (Mist.Rule.bridge_pn q6 q7 false q63 (chord_nonneg X w x y) (Mist.Rule.bridge_nn q6 q5 true q64 q65) :)
   have q69 := Tropic.Step.inv_good Mist.kit q5 q10 rfl true true
   have q72 := fun (q68 : Tropic.Good Mist.kit false false q10) => have q70 := (Mist.Rule.bridge_nn q6 q5 true q64 (Iff.mp q69 (Tropic.Step.of_zero _ _ true q68)) :); (Mist.Rule.bridge_pn q6 q7 false q63 (chord_nonneg X w x y) q70 :)
   have q73 := Tropic.Step.prod_nz Mist.kit q4 q10 q11 (Tropic.Op.divRow Mist.kit q4 q5) q67 q72
   have q74 := Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q4 q5) q73
   have q75 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q10)) q12) true q74
   have q77 := Tropic.Lin.rzPlus _ _ _ q39 _ (@Tropic.Lin.rzNeg _ q25 _ (@Tropic.Lin.radd _ q25 _ _ (@Tropic.spot_intro _ q25 20 _ 45 rfl rfl) _ _ (@Tropic.spot_intro _ q25 18 _ 45 rfl rfl) _ _ q33 (@Mist.Rule.log_inv q3)))
   have q78 := Tropic.spot_intro Mist.kit q25 18 (Real.log q3) 45 rfl rfl
   have q79 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q25 17 q21 45 rfl rfl) _ _ q78 _ _ (Tropic.spot_intro Mist.kit q25 19 q20 45 rfl rfl) (Tropic.Op.subRow Mist.kit q20 (Real.log q3))
   have q80 := Tropic.Lin.rzPlus _ _ _ q79 _ (@Tropic.Lin.rzPlus _ q25 _ q28 _ q34)
   have q81 := Tropic.Lin.rzPlus _ _ _ q80 _ (Tropic.Lin.rzPlus _ _ _ q35 _ q77)
   have q82 := Tropic.Lin.radd Mist.kit q25 q24 (Tropic.Pack.spot (Nat.pow 45 24)) (Tropic.spot_intro Mist.kit q25 24 q24 45 rfl rfl) q23 (Tropic.Pack.spot (Nat.pow 45 23)) (Tropic.spot_intro Mist.kit q25 23 q23 45 rfl rfl) q15
     (Tropic.Pack.spot (Nat.pow 45 11)) (Tropic.spot_intro Mist.kit q25 11 q15 45 rfl rfl) (Tropic.Op.subRow Mist.kit q15 q23)
   have q83 := Tropic.spot_intro Mist.kit q25 22 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q20 (Real.log q22)) q23) 45 rfl rfl
   have q84 := Tropic.spot_intro Mist.kit q25 21 (Tropic.Op.add Mist.kit q20 (Real.log q22)) 45 rfl rfl
   have q85 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q20 (Real.log q22)) q23
   have q86 := Tropic.Lin.radd _ _ _ _ q83 _ _ (Tropic.spot_intro Mist.kit q25 23 q23 45 rfl rfl) _ _ q84 q85
   have q87 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q86) _ q82
   have q88 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q25 q20 _ (Tropic.spot_intro Mist.kit q25 19 q20 45 rfl rfl) _ _ (@Tropic.spot_intro _ q25 20 _ 45 rfl rfl) _ _ (@Tropic.spot_intro _ q25 21 _ 45 rfl rfl) rfl) _ q87
   have q89 := Tropic.Lin.rzPlus _ _ _ q88 _ (@Tropic.Lin.rzPlus _ q25 _ (@Tropic.Lin.rzPlus _ q25 _ q52 _ (Tropic.Lin.rzNeg _ _ _ q49)) _ (Tropic.Lin.rzPlus _ _ _ q45 _ q43))
   have q90 := Tropic.Lin.ofZero _ _ true q21 _ (Tropic.Lin.rzPlus _ _ _ q81 _ q89)
   have q91 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 4))) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q29 q56) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 8))) (@Tropic.Lin.ofGood _ q25 _ q21 _ _ _ q36 q75)
   have q94 := Mist.Rule.eq_sign _ q6 false (@World.loss_ultra _ qi1 2)
   have q96 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 q17)) (Tropic.Op.leSub Mist.kit q7 q17) (chord_le X w x y)
   have q98 := fun (q95 : ¬Tropic.Good Mist.kit true false q17) => Mist.Rule.bridge_np q7 q17 true q96 q95 (chord_nonneg X w x y)
   have q99 := @Iff.mp (Tropic.Good Mist.kit true false q17) (Tropic.Good Mist.kit true false q6) q94 (Classical.byContradiction q98)
   have q100 := fun (q93 : ¬Tropic.Good Mist.kit true false q5) => Mist.Rule.bridge_np q6 q5 true q64 q93 q99
   have q101 := @Iff.mpr (Tropic.Good Mist.kit true false q4) (Tropic.Good Mist.kit true false q5) (Mist.Rule.eq_sign _ _ false (eq hx)) (Classical.byContradiction q100)
   have q102 := Tropic.Step.inv_good Mist.kit q5 q10 rfl true false
   have q103 := Tropic.Step.prod_sign _ _ _ q11 (Tropic.Op.divRow Mist.kit q4 q5) _ _ q101 (Iff.mpr q102 (Classical.byContradiction q100))
   have q104 := Tropic.Step.inv_good Mist.kit q3 q22 rfl true false
   have q107 := fun (q105 : ¬Tropic.Good Mist.kit true false q3) => Mist.Rule.bridge_np q6 q3 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q6 q3) (@one_le_size X w y)) q105 q99
   have q115 := @Iff.mp (1 ≤ q3) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q3)) (Tropic.Op.leSub Mist.kit q6 q3) (one_le_size X w y)
   have q116 := Tropic.Step.inv_good Mist.kit q3 q22 rfl true true
   have q119 := fun (q114 : Tropic.Good Mist.kit false false q22) => have q117 := (Mist.Rule.bridge_nn q6 q3 true q115 (Iff.mp q116 (Tropic.Step.of_zero _ _ true q114)) :); (Mist.Rule.bridge_pn q6 q7 false q63 (chord_nonneg X w x y) q117 :)
   have q127 := Tropic.Step.prod_sign _ q2 _ q13 (Tropic.Op.divRow Mist.kit q2 q3) false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Iff.mpr q104 (Classical.byContradiction q107))
   have q128 := Mist.Rule.bridge_nn q14 q13 false (Tropic.Op.maxY Mist.kit q7 q13) q127
   have q132 := fun (q126 : Tropic.Good Mist.kit false false q17) => have q129 := (Tropic.Step.prod_sign _ _ q14 q18 rfl _ false (Tropic.Step.of_zero Mist.kit q17 true q126) q128 :); have q130 := (Mist.Rule.bridge_nn q11 q18 true
     (@Iff.mp _ _ (@Tropic.Op.leSub _ q11 q18) (@coord_le_chord X w x y i)) q129 :); (Tropic.Step.prod_nz Mist.kit q4 q10 q11 (Tropic.Op.divRow Mist.kit q4 q5) q67 q72 (Tropic.Step.sign_zero _ _ q103 q130) :)
   have q137 := fun (q133 : Tropic.Good Mist.kit false false q14) => have q134 := (Tropic.Step.prod_sign _ _ _ q18 rfl _ _ (Classical.byContradiction q98) (Tropic.Step.of_zero _ _ true q133) :);
     have q135 := (Mist.Rule.bridge_nn q11 q18 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q11 q18) (@coord_le_chord X w x y i)) q134 :);
     (Tropic.Step.prod_nz Mist.kit q4 q10 q11 (Tropic.Op.divRow Mist.kit q4 q5) q67 q72 (Tropic.Step.sign_zero _ _ q103 q135) :)
   have q138 := Tropic.Step.prod_nz Mist.kit q17 q14 q18 (@Eq.refl ℝ q18) q132 q137
   have q139 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q17) q15) q19) false (Mist.Rule.log_mul _ _ _ rfl q138)
   have q142 := fun (q140 : Tropic.Good Mist.kit true true q11) => Tropic.Step.prod_nz Mist.kit q4 q10 q11 (Tropic.Op.divRow Mist.kit q4 q5) q67 q72 (Tropic.Step.sign_zero _ _ q103 q140)
   have q143 := Mist.Rule.bridge_lr q11 q18 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q11 q18) (@coord_le_chord X w x y i)) q142
   have q144 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q46 q139) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 16))) (Tropic.Lin.ofGood _ _ true q21 true _ _ q44 q143)
   let q147 := Tropic.Op.sub Mist.kit q2 q3
   have q148 := @Iff.mp _ (Tropic.Good Mist.kit true true q147) (Tropic.Op.leSub Mist.kit q2 q3) (@And.left _ _ (@le_size' X w y i))
   have q163 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q46 q139) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 16))) (Tropic.Lin.ofGood _ _ true q9 true _ _ q44 q143)
   have q172 := fun (q1 : ¬q2 = q3) => have q150 := (fun (q146 : Tropic.Good Mist.kit true false q147) => have q149 := (@Iff.mpr _ (Tropic.Good Mist.kit false false q147) (Tropic.Op.eqSub Mist.kit q2 q3)
     (Tropic.Step.sign_zero _ _ q146 q148) :); (q1 q149 :) :); have q158 := (fun (q76 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q14 q7)) => have q109 := (Tropic.Step.of_zero _ _ true
     (Tropic.Op.maxComp Mist.kit q7 q13 q76) :); have q113 := (fun (q92 : Tropic.Good Mist.kit false false q2) => have q108 := (Tropic.Step.prod_sign _ _ _ q13 (Tropic.Op.divRow Mist.kit q2 q3) _ _ (Tropic.Step.of_zero Mist.kit q2 true q92)
     (Iff.mpr q104 (Classical.byContradiction q107)) :); have q110 := (Tropic.Step.prod_sign _ _ q14 q18 rfl _ true (Classical.byContradiction q98) (Mist.Rule.bridge_nn q14 q13 true q109 q108) :);
     have q111 := (Mist.Rule.bridge_nn q11 q18 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q11 q18) (@coord_le_chord X w x y i)) q110 :); (Tropic.Step.prod_nz Mist.kit q4 q10 q11 (Tropic.Op.divRow Mist.kit q4 q5) q67 q72
     (Tropic.Step.sign_zero _ _ q103 q111) :) :); have q120 := (Tropic.Step.prod_nz Mist.kit q2 q22 q13 (Tropic.Op.divRow Mist.kit q2 q3) q113 q119 :); have q121 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q2 q3) q120 :);
     have q122 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q20 (Real.log q22)) q23) false q121 :); have q123 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q7 q13 q76) :);
     have q124 := (Tropic.Lin.ofGood Mist.kit q25 true q21 true q24 (Tropic.Pack.spot (Nat.pow 45 24)) (Tropic.spot_intro Mist.kit q25 24 q24 45 rfl rfl) (Tropic.Step.of_zero Mist.kit q24 true q123) :);
     have q125 := (Tropic.Lin.plus Mist.kit q25 true q21 (Tropic.Pack.spot (Nat.pow 45 22)) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q83 q122) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24))) q124 :); have q145 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q90 _ q91) _ (Tropic.Lin.plus _ _ _ _ _ q125 _ q144) :); have q156 := (fun (q151 : Tropic.Good Mist.kit true true q2) => have q152 := (Tropic.Step.prod_sign _ _ _ q13
     (Tropic.Op.divRow Mist.kit q2 q3) _ _ q151 (Iff.mpr q104 (Classical.byContradiction q107)) :); have q153 := (Tropic.Step.prod_sign _ _ q14 q18 rfl _ true (Classical.byContradiction q98) (Mist.Rule.bridge_nn q14 q13 true q109 q152) :);
     have q154 := (Mist.Rule.bridge_nn q11 q18 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q11 q18) (@coord_le_chord X w x y i)) q153 :); (Tropic.Step.prod_nz Mist.kit q4 q10 q11 (Tropic.Op.divRow Mist.kit q4 q5) q67 q72
     (Tropic.Step.sign_zero _ _ q103 q154) :) :); (Tropic.Lin.finish Mist.kit q25 true q21 false (Tropic.Pack.spot (Nat.pow 45 17)) (Tropic.spot_intro Mist.kit q25 17 q21 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 17)) (Tropic.Pack.spot (Nat.pow 45 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 19)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 5)) (Tropic.Pack.spot (Nat.pow 45 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0)) (Tropic.Pack.spot (Nat.pow 45 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 7))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 8)) (Tropic.Pack.spot (Nat.pow 45 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 45 20)) (Tropic.Pack.spot (Nat.pow 45 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 19)) (Tropic.Pack.spot
     (Nat.pow 45 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 22)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 24)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 11)))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 12)) (Tropic.Pack.spot (Nat.pow 45 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 13)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 13)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot
     (Nat.pow 45 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 4))))))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 22)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 16)))))) q145 0 (@Tropic.checked _ q25 _ 45 rfl rfl) (Mist.Rule.bridge_sr q2 q3 false q150 q156) :) :);
     have q159 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q158) :); have q160 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q15 q8) true q159 :); have q161 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _
     (@Tropic.spot_intro _ q25 10 _ 45 rfl rfl) q160 :); have q162 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 8))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q36 q75) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 10))) q161 :); have q164 := (Tropic.Lin.plus _ _ _ _ _ q59 _ (Tropic.Lin.plus _ _ _ _ _ q162 _ q163) :); have q166 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q158) :); have q170 := (fun
     (q165 : Tropic.Good Mist.kit true true q7) => have q167 := (Tropic.Step.prod_sign _ _ q14 q18 rfl _ true (Classical.byContradiction q98) (Mist.Rule.bridge_nn q14 q7 true q166 q165) :); have q168 := (Mist.Rule.bridge_nn q11 q18 true
     (@Iff.mp _ _ (@Tropic.Op.leSub _ q11 q18) (@coord_le_chord X w x y i)) q167 :); (Tropic.Step.prod_nz Mist.kit q4 q10 q11 (Tropic.Op.divRow Mist.kit q4 q5) q67 q72 (Tropic.Step.sign_zero _ _ q103 q168) :) :);
     (Tropic.Lin.finish Mist.kit q25 true q9 true (Tropic.Pack.spot (Nat.pow 45 2)) (@Tropic.spot_intro _ _ 2 _ 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 45 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 2)) (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 45 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 5)) (Tropic.Pack.spot (Nat.pow 45 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6)))) (Tropic.Pack.plus
        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0)) (Tropic.Pack.spot (Nat.pow 45 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 45 8)) (Tropic.Pack.spot (Nat.pow 45 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 7))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 10)) (Tropic.Pack.spot
        (Nat.pow 45 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 12)) (Tropic.Pack.spot (Nat.pow 45 11))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 45 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 13)))))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 45 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 4))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 6)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 4))) 2))) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 45 16)))))) q164 0 (@Tropic.checked _ q25 _ 45 rfl rfl) (Mist.Rule.bridge_s q6 q7 false q63 q170) :)
   exact Classical.byContradiction q172)

end SAV.PV
