-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.SAM.Port
public import OAI.NumberTheory.EllipticRank.XTR.Metric

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

private theorem sq_slack {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {z x y a : K} (hz : 0 ≤ z) (h : z ≤ x+y) (ha : 0 < a) :
    z^2 ≤ x^2 + a * z^2 + a⁻¹ * y^2 := by
  apply (mul_le_mul_iff_right₀ ha).mp
  rw [mul_add, ←mul_assoc a a⁻¹, mul_inv_cancel₀ ha.ne']
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg ha.le hz),
    sq_nonneg (a*z - y), mul_nonneg ha.le (sq_nonneg (x-z))]

theorem d_sq_slack (X Y Z : V.Flag) {a : G.R} (ha : 0 < a) :
    X.d Z ^ 2 ≤ Y.d Z ^ 2 + a * (X.d Z)^2 + a⁻¹ * (X.d Y)^2 := by
  apply sq_slack (X.d_nonneg Z) _ ha
  rw [add_comm]
  exact X.d_triangle Y Z

theorem d_sq_tri (X Y Z : V.Flag) :
    X.d Z ^ 2 ≤ 2* (X.d Y)^2 + 2*(Y.d Z)^2 := by
  exact (pow_le_pow_left₀ (X.d_nonneg Z) (X.d_triangle Y Z) 2).trans
    (by linarith only [sq_nonneg (X.d Y - Y.d Z)])

variable {I : NSA.Obj.{0}} [Testable I] [Nonempty I]

def gap (F H : I → V.Flag) := ravg fun i => (F i).d (H i) ^ 2

theorem legal_gap : Legal (@gap G kx C) := by unfold gap; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => plot_fun
                                                fun J_5 r_4 x_5 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_5) (Plot.app (Plot.asLegal ‹Plot x_1› J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app
                                                (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (plot_proof fun i => x_2 (ieval r_2 (ieval r_3 (ieval r_4 i)))))
                                                (plot_proof fun i => instHFiniteOfTestable)) (plot_proof fun i => x_3 (ieval r_3 (ieval r_4 i)))) (plot_fun fun J_6 r_5 x_6 a => Plot.app (Scale.legal_pow 2 J_6) (Plot.app (Plot.app (Plot.app
  (Flag.legal_d J_6) (Plot.app (Plot.asLegal ‹Plot x› J_6) (Plot.app (legal_ieval_const r J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app
  (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))))) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_4› J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6)
  (plot_id J_6)))) ‹Plot x_6›)) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_5› J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))) ‹Plot x_6›)))

theorem gap_comm (F H : I → V.Flag) : gap F H = gap H F := by
  simp only [gap, Flag.d_comm]

theorem gap_nonneg (F H : I → V.Flag) (lF : Legal F) (lH : Legal H) :
    0 ≤ gap F H := by
  unfold gap; (suffices q0 : ∀ (i : NSA.Obj.El I), 0 ≤ Flag.d (F i) (H i) ^ 2 from (by
                  set_option backward.isDefEq.respectTransparency false in
                  rename_i qi1 qi2
                  have q1 := @instHFiniteOfTestable _ qi1
                  have q2 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif I)) qi1
                  have q3 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q2) 0 rfl
                  have q10 := fun (q4 : Probe) (q5 : NSA.Obj.El q4.obj → NSA.Obj.El I) (q6 : Plot q5) => have q7 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q4 :); have q8 := (Plot.app (Plot.app (@Flag.legal_d G kx C q4) q7)
                    (Plot.app (lF q4) q6) :); (Plot.app (@Scale.legal_pow G 2 q4) (Plot.app q8 (Plot.app (lH q4) q6)) :)
                  have q11 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.d (F i)
                    (H i) ^ 2 :) q10
                  have q12 := @instModMassMeasure I G (HDist.unif I)
                  have q13 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval (HDist.measure (HDist.unif I))) (fun i => Flag.d (F i) (H i) ^ 2 :) q11
                  have q14 := @instSupportSupp I (HDist.measure (HDist.unif I))
                  have q15 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q2 q12 _ q14
                  have q16 := @Scale.instIsStrictOrderedRingR G
                  exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q3 q13 True.intro q0)); exact fun _ => sq_nonneg _

@[simp] theorem gap_self (F : I → V.Flag) : gap F F = 0 := by simp [gap]

theorem gap_tri (F H A : I → V.Flag) (lF : Legal F) (lH : Legal H)
    (lA : Legal A) :
    gap F A ≤ 2 * gap F H + 2 * gap H A := by
  unfold gap; (suffices q0 : ∀ (i : NSA.Obj.El I), Flag.d (F i) (A i) ^ 2 ≤ 2 * Flag.d (F i) (H i) ^ 2 + 2 * Flag.d (H i) (A i) ^ 2 from (by
                  set_option backward.isDefEq.respectTransparency false in
                  rename_i qi1 qi2
                  have q7 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q4 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q1 :); have q5 := (Plot.app (Plot.app (@Flag.legal_d G kx C q1) q4) (Plot.app
                    (lF q1) q3) :); (Plot.app (@Scale.legal_pow G 2 q1) (Plot.app q5 (Plot.app (lA q1) q3)) :)
                  let q8 : (Space.{1}) := Space.witness (internalSpace Dyn)
                  have q9 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.d (F i) (A i) ^ 2 :) q7
                  have q10 := @instHFiniteOfTestable _ qi1
                  let q11 := HDist.measure (HDist.unif I)
                  have q12 := @HMeasure.slim_of_testable _ q11 qi1
                  have q13 := @instModMassMeasure I G (HDist.unif I)
                  have q14 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q11) (fun i => Flag.d (F i) (A i) ^ 2 :) q9
                  have q21 := fun (q15 : Probe) (q16 : NSA.Obj.El q15.obj → NSA.Obj.El I) (q17 : Plot q16) => have q18 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q15 :); have q19 := (Plot.app (Plot.app
                    (@Flag.legal_d G kx C q15) q18) (Plot.app (lF q15) q17) :); (Plot.app (@Scale.legal_pow G 2 q15) (Plot.app q19 (Plot.app (lH q15) q17)) :)
                  have q22 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.d (F i) (H i) ^ 2 :) q21
                  have q23 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q11) (fun i => Flag.d (F i) (H i) ^ 2 :) q22
                  have q24 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                  have q31 := fun (q25 : Probe) (q26 : NSA.Obj.El q25.obj → NSA.Obj.El I) (q27 : Plot q26) => have q28 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q25 :); have q29 := (Plot.app (Plot.app
                    (@Flag.legal_d G kx C q25) q28) (Plot.app (lH q25) q27) :); (Plot.app (@Scale.legal_pow G 2 q25) (Plot.app q29 (Plot.app (lA q25) q27)) :)
                  have q32 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.d (H i) (A i) ^ 2 :) q31
                  have q33 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q11) (fun i => Flag.d (H i) (A i) ^ 2 :) q32
                  have q34 := Sums.add _ (Sums.mul_left _ 2 q23) (Sums.mul_left _ 2 q33)
                  have q35 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q12 q13 _ (@instSupportSupp I q11)
                  have q36 := @Scale.instIsStrictOrderedRingR G
                  exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q14 q34 True.intro q0)); intro; exact d_sq_tri ..

theorem gap_slack (F H A : I → V.Flag) {a : G.R} (ha : 0 < a)
    (lF : Legal F) (lH : Legal H) (lA : Legal A) :
    gap F A ≤ gap H A + a * gap F A + a⁻¹ * gap F H := by
  unfold gap; (suffices q0 : ∀ (i : NSA.Obj.El I), Flag.d (F i) (A i) ^ 2 ≤ Flag.d (H i) (A i) ^ 2 + a * Flag.d (F i) (A i) ^ 2 + a⁻¹ * Flag.d (F i) (H i) ^ 2 from (by
                  set_option backward.isDefEq.respectTransparency false in
                  rename_i qi1 qi2
                  have q7 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q4 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q1 :); have q5 := (Plot.app (Plot.app (@Flag.legal_d G kx C q1) q4) (Plot.app
                    (lF q1) q3) :); (Plot.app (@Scale.legal_pow G 2 q1) (Plot.app q5 (Plot.app (lA q1) q3)) :)
                  let q8 : (Space.{1}) := Space.witness (internalSpace Dyn)
                  have q9 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.d (F i) (A i) ^ 2 :) q7
                  have q10 := @instHFiniteOfTestable _ qi1
                  let q11 := HDist.measure (HDist.unif I)
                  have q12 := @HMeasure.slim_of_testable _ q11 qi1
                  have q13 := @instModMassMeasure I G (HDist.unif I)
                  have q14 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q11) (fun i => Flag.d (F i) (A i) ^ 2 :) q9
                  have q21 := fun (q15 : Probe) (q16 : NSA.Obj.El q15.obj → NSA.Obj.El I) (q17 : Plot q16) => have q18 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q15 :); have q19 := (Plot.app (Plot.app
                    (@Flag.legal_d G kx C q15) q18) (Plot.app (lH q15) q17) :); (Plot.app (@Scale.legal_pow G 2 q15) (Plot.app q19 (Plot.app (lA q15) q17)) :)
                  have q22 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.d (H i) (A i) ^ 2 :) q21
                  have q23 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q11) (fun i => Flag.d (H i) (A i) ^ 2 :) q22
                  have q24 := Sums.add _ q23 (@Sums.mul_left _ _ _ _ _ a _ _ q14)
                  have q31 := fun (q25 : Probe) (q26 : NSA.Obj.El q25.obj → NSA.Obj.El I) (q27 : Plot q26) => have q28 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q25 :); have q29 := (Plot.app (Plot.app
                    (@Flag.legal_d G kx C q25) q28) (Plot.app (lF q25) q27) :); (Plot.app (@Scale.legal_pow G 2 q25) (Plot.app q29 (Plot.app (lH q25) q27)) :)
                  have q32 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.d (F i) (H i) ^ 2 :) q31
                  have q33 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q11) (fun i => Flag.d (F i) (H i) ^ 2 :) q32
                  have q34 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q12 q13 _ (@instSupportSupp I q11)
                  have q35 := @Scale.instIsStrictOrderedRingR G
                  exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q14 (Sums.add _ q24 (Sums.mul_left _ (a⁻¹) q33)) True.intro q0)); intro; exact d_sq_slack _ _ _ ha

theorem variance_nonneg (F : I → V.Flag) (lF : Legal F) :
    0 ≤ variance F := by
  unfold variance; (suffices q0 : ∀ (i : NSA.Obj.El I), 0 ≤ ravg fun i' => Flag.d (F i) (F i') ^ 2 from (by
                       set_option backward.isDefEq.respectTransparency false in
                       rename_i qi1 qi2
                       have q1 := @instHFiniteOfTestable _ qi1
                       have q2 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif I)) qi1
                       have q3 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q2) 0 rfl
                       have q26 := fun (q4 : Probe) (q5 : NSA.Obj.El q4.obj → NSA.Obj.El I) (q6 : Plot q5) => have q7 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q4 :); have q9 := (@Plot.app _ _ _ _ _ _ _ _
                         (Plot.app (@legal_ravg.{0} G q4) q7) (fun (q8 : NSA.Obj.El q4.obj) => qi1) (plot_proof (fun (q8 : NSA.Obj.El q4.obj) => qi1)) :); have q11 := (@Plot.app _ _ _ _ _ _ _ _ q9 (fun (q10 : NSA.Obj.El q4.obj) => q1)
                         (plot_proof (fun (q10 : NSA.Obj.El q4.obj) => q1)) :); have q13 := (plot_proof (fun (q12 : NSA.Obj.El q4.obj) => qi2) :); have q14 := (@Plot.app _ _ _ _ _ _ _ _ q11 (fun (q12 : NSA.Obj.El q4.obj) => qi2) q13 :);
                         have q24 := (fun (q15 : Probe) (q16 : NSA.Obj.El (Arr q15.obj q4.obj)) (q17 : NSA.Obj.El q15.obj → NSA.Obj.El I) (q18 : Plot q17) => have q19 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q15 :);
                         have q20 := (Plot.app (@legal_ieval_const q15.obj q4.obj q16 q15) (plot_id q15) :); have q21 := (Plot.app (lF q15) (Plot.app (Plot.asLegal q6 q15) q20) :); have q22 := (Plot.app (Plot.app
                         (@Flag.legal_d G kx C q15) q19) q21 :); (Plot.app (@Scale.legal_pow G 2 q15) (Plot.app q22 (Plot.app (lF q15) q18)) :) :); have q25 := (@plot_fun q4 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) (internalSpace Dyn)
                         (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i' => Flag.d (F (q5 i)) (F i') ^ 2 :) q24 :); (Plot.app q14 q25 :)
                       have q27 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg
                         fun i' => Flag.d (F i) (F i') ^ 2 :) q26
                       have q28 := @instModMassMeasure I G (HDist.unif I)
                       have q29 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval (HDist.measure (HDist.unif I))) (fun i => ravg fun i' => Flag.d (F i) (F i') ^ 2 :) q27
                       have q30 := @instSupportSupp I (HDist.measure (HDist.unif I))
                       have q31 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q2 q28 _ q30
                       have q32 := @Scale.instIsStrictOrderedRingR G
                       exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q3 q29 True.intro q0)); intro; 
                                     (suffices q0 : (by rename_i qi1 qi2 qi3; exact (∀ (i : NSA.Obj.El I), 0 ≤ Flag.d (F qi3) (F i) ^ 2) : Prop) from (by
                                         rename_i qi1 qi2 qi3
                                         set_option backward.isDefEq.respectTransparency false in
                                         have q1 := @instHFiniteOfTestable _ qi1
                                         have q2 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif I)) qi1
                                         have q3 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q2) 0 rfl
                                         have q11 := fun (q4 : Probe) (q5 : NSA.Obj.El q4.obj → NSA.Obj.El I) (q6 : Plot q5) => have q7 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q4 :); have q8 := (@legal_auto _ _ _
                                           (@Flag.instAllLegal G kx C V) (F qi3) q4 :); have q9 := (Plot.app (Plot.app (@Flag.legal_d G kx C q4) q7) q8 :); (Plot.app (@Scale.legal_pow G 2 q4) (Plot.app q9 (Plot.app (lF q4) q6)) :)
                                         have q12 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G)
                                           (fun i => Flag.d (F qi3) (F i) ^ 2 :) q11
                                         have q13 := @instModMassMeasure I G (HDist.unif I)
                                         have q14 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval (HDist.measure (HDist.unif I))) (fun i => Flag.d (F qi3) (F i) ^ 2 :) q12
                                         have q15 := @instSupportSupp I (HDist.measure (HDist.unif I))
                                         have q16 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q2 q13 _ q15
                                         have q17 := @Scale.instIsStrictOrderedRingR G
                                         exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q3 q14 True.intro q0)); exact fun _ => sq_nonneg _

theorem variance_slack (F H : I → V.Flag) {a : G.R} (ha : 0 < a)
    (lF : Legal F) (lH : Legal H) :
    variance F ≤ variance H + a * variance F + a⁻¹ * (2*gap F H + 2*gap F H) := by
  unfold variance gap
  -- lift two terms to outer/inner ravg
  let f (i : I) := (F i).d (H i) ^ 2
  have eq : ravg f = ravg fun _ : I => ravg f := by simp
  nth_rw 2 [eq]
  (suffices q0 : ∀ (i : NSA.Obj.El I), (ravg fun i' => Flag.d (F i) (F i') ^ 2) ≤ ((ravg fun i' => Flag.d (H i) (H i') ^ 2) + a * ravg fun i' => Flag.d (F i) (F i') ^ 2) + a⁻¹ * (2 * Flag.d (F i) (H i) ^ 2 + 2 * ravg f) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2
      let q4 : (Space.{1}) := internalSpace Dyn
      let q23 := Space.witness q4
      have q25 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q1 :); have q7 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
        (@legal_ravg.{0} G q1) q5) (fun (q6 : NSA.Obj.El q1.obj) => qi1) (plot_proof (fun (q6 : NSA.Obj.El q1.obj) => qi1)) :); have q9 := (fun (q8 : NSA.Obj.El q1.obj) => @instHFiniteOfTestable _ qi1 :); have q11 := (plot_proof (fun
        (q10 : NSA.Obj.El q1.obj) => qi2) :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ (@Plot.app _ _ _ _ _ _ _ _ q7 q9 (plot_proof q9)) (fun (q10 : NSA.Obj.El q1.obj) => qi2) q11 :); have q22 := (fun (q13 : Probe) (q14 : NSA.Obj.El
        (Arr q13.obj q1.obj)) (q15 : NSA.Obj.El q13.obj → NSA.Obj.El I) (q16 : Plot q15) => have q17 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q13 :); have q18 := (Plot.app (@legal_ieval_const q13.obj q1.obj q14 q13)
        (plot_id q13) :); have q19 := (Plot.app (lF q13) (Plot.app (Plot.asLegal q3 q13) q18) :); have q20 := (Plot.app (Plot.app (@Flag.legal_d G kx C q13) q17) q19 :); (Plot.app (@Scale.legal_pow G 2 q13) (Plot.app q20 (Plot.app
        (lF q13) q16)) :) :); have q24 := (@plot_fun q1 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q23 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i' => Flag.d (F (q2 i))
        (F i') ^ 2 :) q22 :); (Plot.app q12 q24 :)
      have q26 := @instHFiniteOfTestable _ qi1
      have q27 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q23 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i' => Flag.d (F i) (F i') ^ 2 :) q25
      let q28 := HDist.measure (HDist.unif I)
      have q29 := @HMeasure.slim_of_testable _ q28 qi1
      have q30 := @instModMassMeasure I G (HDist.unif I)
      have q31 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q28) (fun i => ravg fun i' => Flag.d (F i) (F i') ^ 2 :) q27
      have q56 := fun (q32 : Probe) (q33 : NSA.Obj.El q32.obj → NSA.Obj.El I) (q34 : Plot q33) => have q35 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q32 :); have q37 := (plot_proof (fun
        (q36 : NSA.Obj.El q32.obj) => qi1) :); have q38 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q32) q35) (fun (q36 : NSA.Obj.El q32.obj) => qi1) q37 :); have q40 := (plot_proof (fun (q39 : NSA.Obj.El q32.obj) => q26) :);
        have q41 := (@Plot.app _ _ _ _ _ _ _ _ q38 (fun (q39 : NSA.Obj.El q32.obj) => q26) q40 :); have q43 := (plot_proof (fun (q42 : NSA.Obj.El q32.obj) => qi2) :); have q44 := (@Plot.app _ _ _ _ _ _ _ _ q41 (fun
        (q42 : NSA.Obj.El q32.obj) => qi2) q43 :); have q54 := (fun (q45 : Probe) (q46 : NSA.Obj.El (Arr q45.obj q32.obj)) (q47 : NSA.Obj.El q45.obj → NSA.Obj.El I) (q48 : Plot q47) => have q49 := (@legal_auto _ _ _
        (@Obj.instAllLegal G kx C) V q45 :); have q50 := (Plot.app (@legal_ieval_const q45.obj q32.obj q46 q45) (plot_id q45) :); have q51 := (Plot.app (lH q45) (Plot.app (Plot.asLegal q34 q45) q50) :); have q52 := (Plot.app (Plot.app
        (@Flag.legal_d G kx C q45) q49) q51 :); (Plot.app (@Scale.legal_pow G 2 q45) (Plot.app q52 (Plot.app (lH q45) q48)) :) :); have q55 := (@plot_fun q32 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q23 (fun i =>
        instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i' => Flag.d (H (q33 i)) (H i') ^ 2 :) q54 :); (Plot.app q44 q55 :)
      have q57 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q23 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i' => Flag.d (H i) (H i') ^ 2 :) q56
      have q58 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q28) (fun i => ravg fun i' => Flag.d (H i) (H i') ^ 2 :) q57
      have q59 := Sums.add _ q58 (@Sums.mul_left _ _ _ _ _ a _ _ q31)
      have q66 := fun (q60 : Probe) (q61 : NSA.Obj.El q60.obj → NSA.Obj.El I) (q62 : Plot q61) => have q63 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q60 :); have q64 := (Plot.app (Plot.app (@Flag.legal_d G kx C q60) q63) (Plot.app
        (lF q60) q62) :); (Plot.app (@Scale.legal_pow G 2 q60) (Plot.app q64 (Plot.app (lH q60) q62)) :)
      have q67 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q23 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.d (F i) (H i) ^ 2 :) q66
      have q68 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q28) (fun i => Flag.d (F i) (H i) ^ 2 :) q67
      have q69 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q74 := fun (q70 : Probe) (q71 : NSA.Obj.El q70.obj → NSA.Obj.El I) (q72 : Plot q71) => @legal_auto _ _ _ (Scale.instAllLegalR G) (ravg f) q70
      have q75 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q23 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg f) q74
      have q76 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q28) (fun i => ravg f) q75
      have q77 := Sums.add _ (Sums.mul_left _ 2 q68) (Sums.mul_left _ 2 q76)
      have q78 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q29 q30 _ (@instSupportSupp I q28)
      have q79 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q31 (Sums.add _ q59 (Sums.mul_left _ (a⁻¹) q77)) True.intro q0)); intro i
  unfold f
  (suffices q0 : ∀ (i_1 : NSA.Obj.El I), Flag.d (F i) (F i_1) ^ 2 ≤ Flag.d (H i) (H i_1) ^ 2 + a * Flag.d (F i) (F i_1) ^ 2 + a⁻¹ * (2 * Flag.d (F i) (H i) ^ 2 + 2 * Flag.d (F i_1) (H i_1) ^ 2) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2
      have q8 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q4 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q1 :); have q5 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C V) (F i) q1 :);
        have q6 := (Plot.app (Plot.app (@Flag.legal_d G kx C q1) q4) q5 :); (Plot.app (@Scale.legal_pow G 2 q1) (Plot.app q6 (Plot.app (lF q1) q3)) :)
      let q9 : (Space.{1}) := Space.witness (internalSpace Dyn)
      have q10 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) q9 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => Flag.d (F i) (F i_1) ^ 2 :) q8
      have q11 := @instHFiniteOfTestable _ qi1
      let q12 := HDist.measure (HDist.unif I)
      have q13 := @HMeasure.slim_of_testable _ q12 qi1
      have q14 := @instModMassMeasure I G (HDist.unif I)
      have q15 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q12) (fun i_1 => Flag.d (F i) (F i_1) ^ 2 :) q10
      have q23 := fun (q16 : Probe) (q17 : NSA.Obj.El q16.obj → NSA.Obj.El I) (q18 : Plot q17) => have q19 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q16 :); have q20 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C V) (H i) q16 :);
        have q21 := (Plot.app (Plot.app (@Flag.legal_d G kx C q16) q19) q20 :); (Plot.app (@Scale.legal_pow G 2 q16) (Plot.app q21 (Plot.app (lH q16) q18)) :)
      have q24 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) q9 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => Flag.d (H i) (H i_1) ^ 2 :) q23
      have q25 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q12) (fun i_1 => Flag.d (H i) (H i_1) ^ 2 :) q24
      have q26 := Sums.add _ q25 (@Sums.mul_left _ _ _ _ _ a _ _ q15)
      have q33 := fun (q27 : Probe) (q28 : NSA.Obj.El q27.obj → NSA.Obj.El I) (q29 : Plot q28) => have q30 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q27 :); have q31 := (Plot.app (Plot.app (@Flag.legal_d G kx C q27) q30) (Plot.app
        (lF q27) q29) :); (Plot.app (@Scale.legal_pow G 2 q27) (Plot.app q31 (Plot.app (lH q27) q29)) :)
      have q34 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) q9 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.d (F i) (H i) ^ 2 :) q33
      have q35 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q12) (fun i => Flag.d (F i) (H i) ^ 2 :) q34
      have q36 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q37 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q13) (2 * Flag.d (F i) (H i) ^ 2 :) rfl
      have q38 := Sums.mul_left _ (a⁻¹) (Sums.add _ q37 (Sums.mul_left _ 2 q35))
      have q39 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q13 q14 _ (@instSupportSupp I q12)
      have q40 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q15 (Sums.add _ q26 q38) True.intro q0)); intro j
  refine (sq_slack (x := (H i).d (H j)) ((F i).d_nonneg (F j))
    (y := (F i).d (H i) + (F j).d (H j)) ?_ ha).trans ?_
  · linarith only [(F i).d_triangle (H i) (F j), (H i).d_triangle (H j) (F j), (H j).d_comm (F j)]
  · gcongr
    change _ ≤ 2*f i + 2*f j
    unfold f; linarith only [sq_nonneg ((F i).d (H i) - (F j).d (H j))]

/-- Exact midpoint update. -/
def gossip (g : HPerm I) (F : I → V.Flag) (i : I) : V.Flag :=
  (F i).mid (F (g i))

theorem legal_gossip : Legal (@gossip G kx C) := by unfold gossip; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => Plot.app
                                                      (Plot.app (Plot.app (Flag.legal_mid J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
                                                      (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_3› J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                      (plot_id J_4))) ‹Plot x_4›)) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_3› J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))) (Transfer.Prog.plot_read
  ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2)
  (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type)
  (legal_auto Transfer.Prog.empty J_4) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app
  (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app
  (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) ‹Plot x_4›)))

theorem gap_gossip (g : HPerm I) (F A : I → V.Flag)
    (lF : Legal F) (lA : Legal A) :
    gap (gossip g F) A ≤
      (gap F A + gap (fun i => F (g i)) A) / 2 - gap F (fun i => F (g i)) / 4 := by
  unfold gap gossip; (suffices q0 : ∀ (i : NSA.Obj.El I), Flag.d (Flag.mid (F i) (F (HEquiv.eval g i))) (A i) ^ 2 ≤ (Flag.d (F i) (A i) ^ 2 + Flag.d ((fun i => F (HEquiv.eval g i)) i) (A i) ^ 2) / 2 - Flag.d (F i) ((fun i => F
                        (HEquiv.eval g i)) i) ^ 2 / 4 from (by
                         set_option backward.isDefEq.respectTransparency false in
                         rename_i qi1 qi2
                         let q4 : (Space.{1}) := internalSpace Dyn
                         have q9 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))
                         let q10 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                           (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) g
                         have q15 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q1 :); have q6 := (Plot.app (Plot.app (@Flag.legal_mid G kx C q1) q5)
                           (Plot.app (lF q1) q3) :); have q8 := (fun (q7 : NSA.Obj.El q1.obj) => @HEquiv.eval._proof_1 I I g (q2 q7) :); have q11 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) (@legal_auto _ _ _ q9 q10 q1) q3 :);
                           have q12 := (@Plot.app _ _ _ _ _ _ _ _ (lF q1) (fun i => HEquiv.eval g (q2 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q8 q11) :); have q13 := (Plot.app (Plot.app (@Flag.legal_d G kx C q1) q5) (Plot.app q6 q12) :);
                           (Plot.app (@Scale.legal_pow G 2 q1) (Plot.app q13 (Plot.app (lA q1) q3)) :)
                         let q16 := Space.witness q4
                         have q17 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q16 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.d (Flag.mid (F i) (F (HEquiv.eval g i)))
                           (A i) ^ 2 :) q15
                         have q18 := @instHFiniteOfTestable _ qi1
                         let q19 := HDist.measure (HDist.unif I)
                         have q20 := @HMeasure.slim_of_testable _ q19 qi1
                         have q21 := @instModMassMeasure I G (HDist.unif I)
                         have q22 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q19) (fun i => Flag.d (Flag.mid (F i) (F (HEquiv.eval g i))) (A i) ^ 2 :) q17
                         have q29 := fun (q23 : Probe) (q24 : NSA.Obj.El q23.obj → NSA.Obj.El I) (q25 : Plot q24) => have q26 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q23 :); have q27 := (Plot.app (Plot.app
                           (@Flag.legal_d G kx C q23) q26) (Plot.app (lF q23) q25) :); (Plot.app (@Scale.legal_pow G 2 q23) (Plot.app q27 (Plot.app (lA q23) q25)) :)
                         have q30 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q16 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.d (F i) (A i) ^ 2 :) q29
                         have q31 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q19) (fun i => Flag.d (F i) (A i) ^ 2 :) q30
                         have q42 := fun (q32 : Probe) (q33 : NSA.Obj.El q32.obj → NSA.Obj.El I) (q34 : Plot q33) => have q35 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q32 :); have q37 := (fun (q36 : NSA.Obj.El q32.obj) =>
                           @HEquiv.eval._proof_1 I I g (q33 q36) :); have q38 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) (@legal_auto _ _ _ q9 q10 q32) q34 :); have q39 := (@Plot.app _ _ _ _ _ _ _ _ (lF q32) (fun i => HEquiv.eval g
                           (q33 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q37 q38) :); have q40 := (Plot.app (Plot.app (@Flag.legal_d G kx C q32) q35) q39 :); (Plot.app (@Scale.legal_pow G 2 q32) (Plot.app q40 (Plot.app (lA q32) q34)) :)
                         have q43 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q16 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.d (F (HEquiv.eval g i)) (A i) ^ 2 :) q42
                         have q44 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q19) (fun i => Flag.d (F (HEquiv.eval g i)) (A i) ^ 2 :) q43
                         have q45 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                         have q56 := fun (q46 : Probe) (q47 : NSA.Obj.El q46.obj → NSA.Obj.El I) (q48 : Plot q47) => have q49 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q46 :); have q50 := (Plot.app (Plot.app
                           (@Flag.legal_d G kx C q46) q49) (Plot.app (lF q46) q48) :); have q52 := (fun (q51 : NSA.Obj.El q46.obj) => @HEquiv.eval._proof_1 I I g (q47 q51) :); have q53 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2)
                           (@legal_auto _ _ _ q9 q10 q46) q48 :); have q54 := (@Plot.app _ _ _ _ _ _ _ _ (lF q46) (fun i => HEquiv.eval g (q47 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q52 q53) :);
                           (Plot.app (@Scale.legal_pow G 2 q46) (Plot.app q50 q54) :)
                         have q57 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q16 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.d (F i) (F (HEquiv.eval g i)) ^ 2 :) q56
                         have q58 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q19) (fun i => Flag.d (F i) (F (HEquiv.eval g i)) ^ 2 :) q57
                         have q59 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                         have q60 := Sums.sub _ (Sums.div _ 2 (Sums.add _ q31 q44)) (Sums.div _ 4 q58)
                         have q61 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q20 q21 _ (@instSupportSupp I q19)
                         have q62 := @Scale.instIsStrictOrderedRingR G
                         exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q22 q60 True.intro q0)); intro; exact Flag.d_mid_sq ..

theorem gossip_fixed (g : HPerm I) (F : I → V.Flag) (X : V.Flag)
    (lF : Legal F) :
    ravg (fun i => X.d (gossip g F i)^2) ≤ ravg (fun i => X.d (F i)^2)
      - gap F (fun i => F (g i)) / 4 := by
  have h := gap_gossip (lF := by exact fun I => lF I) (lA := by exact fun I_1 => plot_fun fun J r x a => legal_auto X J) g F (fun _ => X)
  unfold gap at *
  rw [ravg_equiv (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Scale.legal_pow 2 J) (Plot.app (Plot.app (Plot.app (Flag.legal_d J) (legal_auto V J)) (Plot.app (lF J) ‹Plot x›)) (legal_auto X J))) g (fun i =>
    (F i).d X ^ 2), add_self_div_two] at h
  simpa only [Flag.d_comm] using h

/-- One-step variance decrease at least half the mean squared edge distance for
this permutation. -/
theorem variance_gossip (g : HPerm I) (F : I → V.Flag)
    (lF : Legal F) :
    variance (gossip g F) ≤ variance F - gap F (fun i => F (g i)) / 2 := by
  unfold variance
  calc
    _ ≤ ravg (fun i => ravg (fun j => (gossip g F i).d (F j) ^ 2)) -
        gap F (fun i => F (g i)) / 4 := by
      (suffices q0 : ∀ (i : NSA.Obj.El I), (ravg fun i' => Flag.d (gossip g F i) (gossip g F i') ^ 2) ≤ (ravg fun j => Flag.d (gossip g F i) (F j) ^ 2) - (gap F fun i => F (HEquiv.eval g i)) / 4 from (by
          set_option backward.isDefEq.respectTransparency false in
          rename_i qi1 qi2
          let q4 : (Space.{1}) := internalSpace Dyn
          let q27 := Space.witness q4
          have q29 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q1 :); have q7 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
            (@legal_ravg.{0} G q1) q5) (fun (q6 : NSA.Obj.El q1.obj) => qi1) (plot_proof (fun (q6 : NSA.Obj.El q1.obj) => qi1)) :); have q9 := (fun (q8 : NSA.Obj.El q1.obj) => @instHFiniteOfTestable _ qi1 :); have q11 := (plot_proof (fun
            (q10 : NSA.Obj.El q1.obj) => qi2) :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ (@Plot.app _ _ _ _ _ _ _ _ q7 q9 (plot_proof q9)) (fun (q10 : NSA.Obj.El q1.obj) => qi2) q11 :); have q26 := (fun (q13 : Probe) (q14 : NSA.Obj.El
            (Arr q13.obj q1.obj)) (q15 : NSA.Obj.El q13.obj → NSA.Obj.El I) (q16 : Plot q15) => have q17 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q13 :); have q18 := (@legal_auto _ _ _ (NSA.instAllLegalEl
            (GermKit.U.standard Type)) I q13 :); have q19 := (Plot.app (Plot.app (@legal_gossip G kx C q13) q17) q18 :); have q20 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HPerm I)) g q13 :); have q21 := (Plot.app
            (@legal_ieval_const q13.obj q1.obj q14 q13) (plot_id q13) :); have q22 := (Plot.app (Plot.app (Plot.app q19 q20) (lF q13)) (Plot.app (Plot.asLegal q3 q13) q21) :); have q23 := (Plot.app (Plot.app
            (@Flag.legal_d G kx C q13) q17) q22 :); have q24 := (Plot.app (Plot.app (Plot.app q19 q20) (lF q13)) q16 :); (Plot.app (@Scale.legal_pow G 2 q13) (Plot.app q23 q24) :) :); have q28 := (@plot_fun q1 (fun i => NSA.Obj.El I)
            (fun i x => Scale.R G) q4 q27 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i' => Flag.d (gossip g F (q2 i)) (gossip g F i') ^ 2 :) q26 :); (Plot.app q12 q28 :)
          have q30 := @instHFiniteOfTestable _ qi1
          have q31 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q27 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i' => Flag.d (gossip g F i) (gossip g F i') ^ 2 :) q29
          let q32 := HDist.measure (HDist.unif I)
          have q33 := @HMeasure.slim_of_testable _ q32 qi1
          have q34 := @instModMassMeasure I G (HDist.unif I)
          have q35 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q32) (fun i => ravg fun i' => Flag.d (gossip g F i) (gossip g F i') ^ 2 :) q31
          have q63 := fun (q36 : Probe) (q37 : NSA.Obj.El q36.obj → NSA.Obj.El I) (q38 : Plot q37) => have q39 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q36 :); have q41 := (plot_proof (fun
            (q40 : NSA.Obj.El q36.obj) => qi1) :); have q42 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q36) q39) (fun (q40 : NSA.Obj.El q36.obj) => qi1) q41 :); have q44 := (plot_proof (fun (q43 : NSA.Obj.El q36.obj) =>
            q30) :); have q45 := (@Plot.app _ _ _ _ _ _ _ _ q42 (fun (q43 : NSA.Obj.El q36.obj) => q30) q44 :); have q47 := (plot_proof (fun (q46 : NSA.Obj.El q36.obj) => qi2) :); have q48 := (@Plot.app _ _ _ _ _ _ _ _ q45 (fun
            (q46 : NSA.Obj.El q36.obj) => qi2) q47 :); have q61 := (fun (q49 : Probe) (q50 : NSA.Obj.El (Arr q49.obj q36.obj)) (q51 : NSA.Obj.El q49.obj → NSA.Obj.El I) (q52 : Plot q51) => have q53 := (@legal_auto _ _ _
            (@Obj.instAllLegal G kx C) V q49 :); have q54 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q49 :); have q55 := (Plot.app (Plot.app (@legal_gossip G kx C q49) q53) q54 :); have q56 := (@legal_auto _ _ _
            (NSA.instAllLegalEl (HPerm I)) g q49 :); have q57 := (Plot.app (@legal_ieval_const q49.obj q36.obj q50 q49) (plot_id q49) :); have q58 := (Plot.app (Plot.app (Plot.app q55 q56) (lF q49)) (Plot.app (Plot.asLegal q38 q49) q57) :);
            have q59 := (Plot.app (Plot.app (@Flag.legal_d G kx C q49) q53) q58 :); (Plot.app (@Scale.legal_pow G 2 q49) (Plot.app q59 (Plot.app (lF q49) q52)) :) :); have q62 := (@plot_fun q36 (fun i => NSA.Obj.El I) (fun i x =>
            Scale.R G) q4 q27 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => Flag.d (gossip g F (q37 i)) (F j) ^ 2 :) q61 :); (Plot.app q48 q62 :)
          have q64 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q27 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun j => Flag.d (gossip g F i) (F j) ^ 2 :) q63
          have q65 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q32) (fun i => ravg fun j => Flag.d (gossip g F i) (F j) ^ 2 :) q64
          have q66 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
          have q67 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q33) ((gap F fun i => F (HEquiv.eval g i)) / 4) rfl
          have q68 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q33 q34 _ (@instSupportSupp I q32)
          have q69 := @Scale.instIsStrictOrderedRingR G
          exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q35 (Sums.sub _ q65 q67) True.intro q0)); intro; exact gossip_fixed (lF := by exact fun I => lF I) g F _
    _ ≤ _ := by
      rw [ravg_swap (hf := by exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Scale.legal_pow 2 J_1) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_1) (legal_auto V J_1)) (Plot.app (Plot.app (Plot.app (Plot.app
        (Plot.app (legal_gossip J_1) (legal_auto V J_1)) (legal_auto I J_1)) (legal_auto g J_1)) (lF J_1)) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (lF J_1) ‹Plot x_1›))) _]
      (suffices q0 : ∀ (i : NSA.Obj.El I), (ravg fun i_1 => Flag.d (gossip g F i_1) (F i) ^ 2) - (gap F fun i => F (HEquiv.eval g i)) / 4 ≤ (ravg fun i' => Flag.d (F i) (F i') ^ 2) - (gap F fun i => F (HEquiv.eval g i)) / 2 from (by
          set_option backward.isDefEq.respectTransparency false in
          rename_i qi1 qi2
          let q4 : (Space.{1}) := internalSpace Dyn
          let q27 := Space.witness q4
          have q29 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q1 :); have q7 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
            (@legal_ravg.{0} G q1) q5) (fun (q6 : NSA.Obj.El q1.obj) => qi1) (plot_proof (fun (q6 : NSA.Obj.El q1.obj) => qi1)) :); have q9 := (fun (q8 : NSA.Obj.El q1.obj) => @instHFiniteOfTestable _ qi1 :); have q11 := (plot_proof (fun
            (q10 : NSA.Obj.El q1.obj) => qi2) :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ (@Plot.app _ _ _ _ _ _ _ _ q7 q9 (plot_proof q9)) (fun (q10 : NSA.Obj.El q1.obj) => qi2) q11 :); have q26 := (fun (q13 : Probe) (q14 : NSA.Obj.El
            (Arr q13.obj q1.obj)) (q15 : NSA.Obj.El q13.obj → NSA.Obj.El I) (q16 : Plot q15) => have q17 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q13 :); have q18 := (@legal_auto _ _ _ (NSA.instAllLegalEl
            (GermKit.U.standard Type)) I q13 :); have q19 := (Plot.app (Plot.app (@legal_gossip G kx C q13) q17) q18 :); have q20 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HPerm I)) g q13 :); have q21 := (Plot.app (Plot.app
            (Plot.app q19 q20) (lF q13)) q16 :); have q22 := (Plot.app (Plot.app (@Flag.legal_d G kx C q13) q17) q21 :); have q23 := (Plot.app (@legal_ieval_const q13.obj q1.obj q14 q13) (plot_id q13) :); have q24 := (Plot.app (lF q13)
            (Plot.app (Plot.asLegal q3 q13) q23) :); (Plot.app (@Scale.legal_pow G 2 q13) (Plot.app q22 q24) :) :); have q28 := (@plot_fun q1 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q27 (fun i => instLawElInternalSpaceDyn I)
            (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => Flag.d (gossip g F i_1) (F (q2 i)) ^ 2 :) q26 :); (Plot.app q12 q28 :)
          have q30 := @instHFiniteOfTestable _ qi1
          have q31 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q27 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => Flag.d (gossip g F i_1) (F i) ^ 2 :) q29
          let q32 := HDist.measure (HDist.unif I)
          have q33 := @HMeasure.slim_of_testable _ q32 qi1
          have q34 := @instModMassMeasure I G (HDist.unif I)
          have q35 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q32) (fun i => ravg fun i_1 => Flag.d (gossip g F i_1) (F i) ^ 2 :) q31
          have q36 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
          have q37 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q33) ((gap F fun i => F (HEquiv.eval g i)) / 4) rfl
          have q62 := fun (q38 : Probe) (q39 : NSA.Obj.El q38.obj → NSA.Obj.El I) (q40 : Plot q39) => have q41 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q38 :); have q43 := (plot_proof (fun
            (q42 : NSA.Obj.El q38.obj) => qi1) :); have q44 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q38) q41) (fun (q42 : NSA.Obj.El q38.obj) => qi1) q43 :); have q46 := (plot_proof (fun (q45 : NSA.Obj.El q38.obj) =>
            q30) :); have q47 := (@Plot.app _ _ _ _ _ _ _ _ q44 (fun (q45 : NSA.Obj.El q38.obj) => q30) q46 :); have q49 := (plot_proof (fun (q48 : NSA.Obj.El q38.obj) => qi2) :); have q50 := (@Plot.app _ _ _ _ _ _ _ _ q47 (fun
            (q48 : NSA.Obj.El q38.obj) => qi2) q49 :); have q60 := (fun (q51 : Probe) (q52 : NSA.Obj.El (Arr q51.obj q38.obj)) (q53 : NSA.Obj.El q51.obj → NSA.Obj.El I) (q54 : Plot q53) => have q55 := (@legal_auto _ _ _
            (@Obj.instAllLegal G kx C) V q51 :); have q56 := (Plot.app (@legal_ieval_const q51.obj q38.obj q52 q51) (plot_id q51) :); have q57 := (Plot.app (lF q51) (Plot.app (Plot.asLegal q40 q51) q56) :); have q58 := (Plot.app (Plot.app
            (@Flag.legal_d G kx C q51) q55) q57 :); (Plot.app (@Scale.legal_pow G 2 q51) (Plot.app q58 (Plot.app (lF q51) q54)) :) :); have q61 := (@plot_fun q38 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q27 (fun i =>
            instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i' => Flag.d (F (q39 i)) (F i') ^ 2 :) q60 :); (Plot.app q50 q61 :)
          have q63 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q27 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i' => Flag.d (F i) (F i') ^ 2 :) q62
          have q64 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q32) (fun i => ravg fun i' => Flag.d (F i) (F i') ^ 2 :) q63
          have q65 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
          have q66 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q33) ((gap F fun i => F (HEquiv.eval g i)) / 2) rfl
          have q67 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q33 q34 _ (@instSupportSupp I q32)
          have q68 := @Scale.instIsStrictOrderedRingR G
          exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ (Sums.sub _ q35 q37) (Sums.sub _ q64 q66) True.intro q0)); intro i
      have h := gossip_fixed (lF := by exact fun I => lF I) g F (F i)
      simp only [Flag.d_comm] at h ⊢
      linarith only [h]

end OAI.NumberTheory.EllipticRank.SAM
