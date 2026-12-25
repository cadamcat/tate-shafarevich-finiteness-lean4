-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.SAM.Mix

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

open scoped Clock
variable {I J D : NSA.Obj.{0}}
variable [Testable I] [Nonempty I]

theorem sq_ravg (f : I → G.R) (l : Legal f) :
    ravg f ^ 2 ≤ ravg (fun i => f i ^ 2) := by
  let a := ravg f
  have h (z : G.R) : 2*z*ravg f - z^2 ≤ ravg (fun i => f i ^ 2) := by
    (suffices q0 : ∀ (i : NSA.Obj.El I), 2 * z * f i - z ^ 2 ≤ f i ^ 2 from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2
        have q4 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => Plot.app (l q1) q3
        have q5 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => f i) q4
        have q6 := @instHFiniteOfTestable _ qi1
        let q7 := HDist.measure (HDist.unif I)
        have q8 := @HMeasure.slim_of_testable _ q7 qi1
        have q9 := @instModMassMeasure I G (HDist.unif I)
        have q10 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q7) (fun i => f i) q5
        have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have q12 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q8) (z ^ 2) rfl
        have q17 := fun (q13 : Probe) (q14 : NSA.Obj.El q13.obj → NSA.Obj.El I) (q15 : Plot q14) => Plot.app (@Scale.legal_pow G 2 q13) (Plot.app (l q13) q15)
        have q18 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => f i ^ 2) q17
        have q19 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q7) (fun i => f i ^ 2) q18
        have q20 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q8 q9 _ (@instSupportSupp I q7)
        have q21 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ (Sums.sub _ (Sums.mul_left _ (2 * z) q10) q12) q19 True.intro q0)); intro i; linarith only [sq_nonneg (f i-z)]
  linarith only [h (ravg f)]

theorem variance_bound (F : I → V.Flag) (l : Legal F) (v : ∀ i, (F i).Within 0 1) :
    variance F ≤ V.dim := by
  unfold variance; (suffices q0 : ∀ (i : NSA.Obj.El I), (ravg fun i' => Flag.d (F i) (F i') ^ 2) ≤ dim V from (by
                       set_option backward.isDefEq.respectTransparency false in
                       rename_i qi1 qi2
                       have q22 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q4 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q1 :); have q6 := (@Plot.app _ _ _ _ _ _ _ _
                         (Plot.app (@legal_ravg.{0} G q1) q4) (fun (q5 : NSA.Obj.El q1.obj) => qi1) (plot_proof (fun (q5 : NSA.Obj.El q1.obj) => qi1)) :); have q8 := (fun (q7 : NSA.Obj.El q1.obj) => @instHFiniteOfTestable _ qi1 :);
                         have q10 := (@Plot.app _ _ _ _ _ _ _ _ (@Plot.app _ _ _ _ _ _ _ _ q6 q8 (plot_proof q8)) (fun (q9 : NSA.Obj.El q1.obj) => qi2) (plot_proof (fun (q9 : NSA.Obj.El q1.obj) => qi2)) :); have q20 := (fun (q11 : Probe)
                         (q12 : NSA.Obj.El (Arr q11.obj q1.obj)) (q13 : NSA.Obj.El q11.obj → NSA.Obj.El I) (q14 : Plot q13) => have q15 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q11 :); have q16 := (Plot.app
                         (@legal_ieval_const q11.obj q1.obj q12 q11) (plot_id q11) :); have q17 := (Plot.app (l q11) (Plot.app (Plot.asLegal q3 q11) q16) :); have q18 := (Plot.app (Plot.app (@Flag.legal_d G kx C q11) q15) q17 :); (Plot.app
                         (@Scale.legal_pow G 2 q11) (Plot.app q18 (Plot.app (l q11) q14)) :) :); have q21 := (@plot_fun q1 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i =>
                         instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i' => Flag.d (F (q2 i)) (F i') ^ 2) q20 :); (Plot.app q10 q21 :)
                       have q23 := @instHFiniteOfTestable _ qi1
                       have q24 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg
                         fun i' => Flag.d (F i) (F i') ^ 2) q22
                       have q25 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif I)) qi1
                       have q26 := @instModMassMeasure I G (HDist.unif I)
                       have q27 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval (HDist.measure (HDist.unif I))) (fun i => ravg fun i' => Flag.d (F i) (F i') ^ 2) q24
                       have q28 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q25) (dim V) rfl
                       have q29 := @instSupportSupp I (HDist.measure (HDist.unif I))
                       have q30 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q25 q26 _ q29
                       have q31 := @Scale.instIsStrictOrderedRingR G
                       exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q27 q28 True.intro q0)); intro; 
                                     (suffices q0 : (by rename_i qi1 qi2 qi3; exact (∀ (i : NSA.Obj.El I), Flag.d (F qi3) (F i) ^ 2 ≤ dim V) : Prop) from (by
                                         rename_i qi1 qi2 qi3
                                         set_option backward.isDefEq.respectTransparency false in
                                         have q8 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q4 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q1 :); have q5 := (@legal_auto _ _ _
                                           (@Flag.instAllLegal G kx C V) (F qi3) q1 :); have q6 := (Plot.app (Plot.app (@Flag.legal_d G kx C q1) q4) q5 :); (Plot.app (@Scale.legal_pow G 2 q1) (Plot.app q6 (Plot.app (l q1) q3)) :)
                                         have q9 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G)
                                           (fun i => Flag.d (F qi3) (F i) ^ 2 :) q8
                                         have q10 := @instHFiniteOfTestable _ qi1
                                         have q11 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif I)) qi1
                                         have q12 := @instModMassMeasure I G (HDist.unif I)
                                         have q13 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval (HDist.measure (HDist.unif I))) (fun i => Flag.d (F qi3) (F i) ^ 2 :) q9
                                         have q14 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q11) (dim V) rfl
                                         have q15 := @instSupportSupp I (HDist.measure (HDist.unif I))
                                         have q16 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q11 q12 _ q15
                                         have q17 := @Scale.instIsStrictOrderedRingR G
                                         exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q13 q14 True.intro q0)); intro; exact d_sq_unit (v _) (v _)

variable [Testable D] [Nonempty D]

set_option maxHeartbeats 4000000 in
theorem diagonal {d : G.R} (F : D → I → V.Flag) (lF : Legal F)
    (tiny : ravg (fun x => variance (F x)) ≤ₐ[d] 0)
    (S : I → V.Flag → G.R) (lS : Legal S)
    {L : G.R} (mod : L ≼ₐ[d] 1) (lip : ∀ i X Y, S i X - S i Y ≤ L * X.d Y) :
    ravg (fun x => ravg fun i => S i (F x i)) ≤ₐ[d]
      ravg (fun x => ravg fun j => ravg fun i => S i (F x j)) := by
  let r := ravg (fun x => ravg fun j => ravg fun i => (F x j).d (F x i))
  have b : r^2 ≤ ravg (fun x => variance (F x)) := by
    unfold r variance; apply (sq_ravg (l := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J) (legal_auto I J)) (plot_proof fun i => ‹Testable I›)) (plot_proof fun i =>
                                                 instHFiniteOfTestable)) (plot_proof fun i => ‹Nonempty (NSA.Obj.El I)›)) (plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_1) (legal_auto I J_1))
      (plot_proof fun i => ‹Testable I›)) (plot_proof fun i => instHFiniteOfTestable)) (plot_proof fun i => ‹Nonempty (NSA.Obj.El I)›)) (plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (Flag.legal_d J_2) (legal_auto V J_2))
      (Plot.app (Plot.app (lF J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app
      (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (lF J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) ‹Plot x_2›)))) _).trans
    (suffices q0 : ∀ (i : NSA.Obj.El D), (ravg fun j => ravg fun i_1 => Flag.d (F i j) (F i i_1)) ^ 2 ≤ ravg fun i_1 => ravg fun i' => Flag.d (F i i_1) (F i i') ^ 2 from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2 qi3 qi4
        let q4 : (Space.{1}) := internalSpace Dyn
        let q38 := Space.witness q4
        have q41 := @instHFiniteOfTestable _ qi1
        have q44 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El D) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q1 :); have q7 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
          (@legal_ravg.{0} G q1) q5) (fun (q6 : NSA.Obj.El q1.obj) => qi1) (plot_proof (fun (q6 : NSA.Obj.El q1.obj) => qi1)) :); have q9 := (fun (q8 : NSA.Obj.El q1.obj) => @instHFiniteOfTestable _ qi1 :); have q11 := (plot_proof (fun
          (q10 : NSA.Obj.El q1.obj) => qi2) :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ (@Plot.app _ _ _ _ _ _ _ _ q7 q9 (plot_proof q9)) (fun (q10 : NSA.Obj.El q1.obj) => qi2) q11 :); have q40 := (fun (q13 : Probe) (q14 : NSA.Obj.El
          (Arr q13.obj q1.obj)) (q15 : NSA.Obj.El q13.obj → NSA.Obj.El I) (q16 : Plot q15) => have q17 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q13 :); have q19 := (plot_proof (fun (q18 : NSA.Obj.El q13.obj) =>
          qi1) :); have q20 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q13) q17) (fun (q18 : NSA.Obj.El q13.obj) => qi1) q19 :); have q22 := (fun (q21 : NSA.Obj.El q13.obj) => @instHFiniteOfTestable _ qi1 :);
          have q23 := (@Plot.app _ _ _ _ _ _ _ _ q20 q22 (plot_proof q22) :); have q25 := (plot_proof (fun (q24 : NSA.Obj.El q13.obj) => qi2) :); have q26 := (@Plot.app _ _ _ _ _ _ _ _ q23 (fun (q24 : NSA.Obj.El q13.obj) => qi2) q25 :);
          have q37 := (fun (q27 : Probe) (q28 : NSA.Obj.El (Arr q27.obj q13.obj)) (q29 : NSA.Obj.El q27.obj → NSA.Obj.El I) (q30 : Plot q29) => have q31 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q27 :); have q32 := (Plot.app
          (@legal_ieval_const q27.obj q13.obj q28 q27) (plot_id q27) :); have q33 := (Plot.app (@legal_ieval_const q13.obj q1.obj q14 q27) q32 :); have q34 := (Plot.app (lF q27) (Plot.app (Plot.asLegal q3 q27) q33) :);
          have q35 := (Plot.app q34 (Plot.app (Plot.asLegal q16 q27) q32) :); have q36 := (Plot.app (Plot.app (@Flag.legal_d G kx C q27) q31) q35 :); (Plot.app q36 (Plot.app q34 q30) :) :); have q39 := (@plot_fun q13 (fun i => NSA.Obj.El I)
          (fun i x => Scale.R G) q4 q38 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => Flag.d (F (q2 (ieval q14 i)) (q15 i)) (F (q2 (ieval q14 i)) i_1)) q37 :);
          (Plot.app q26 q39 :) :); have q42 := (@plot_fun q1 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q38 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => ravg fun i_1 =>
          Flag.d (F (q2 i) j) (F (q2 i) i_1)) q40 :); (Plot.app (@Scale.legal_pow G 2 q1) (Plot.app q12 q42) :)
        have q45 := @legal_fun (NSA.Obj.El D) (fun x => Scale.R G) q4 q38 (instLawElInternalSpaceDyn D) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => (ravg fun j => ravg fun i_1 => Flag.d (F i j) (F i i_1)) ^ 2) q44
        have q46 := @instHFiniteOfTestable _ qi3
        let q47 := HDist.measure (HDist.unif D)
        have q48 := @HMeasure.slim_of_testable _ q47 qi3
        have q49 := @instModMassMeasure D G (HDist.unif D)
        have q50 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El D) ravg (instSummatorRElReval q47) (fun i => (ravg fun j => ravg fun i_1 => Flag.d (F i j) (F i i_1)) ^ 2) q45
        have q93 := fun (q51 : Probe) (q52 : NSA.Obj.El q51.obj → NSA.Obj.El D) (q53 : Plot q52) => have q54 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q51 :); have q56 := (plot_proof (fun
          (q55 : NSA.Obj.El q51.obj) => qi1) :); have q57 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q51) q54) (fun (q55 : NSA.Obj.El q51.obj) => qi1) q56 :); have q59 := (plot_proof (fun (q58 : NSA.Obj.El q51.obj) =>
          q41) :); have q60 := (@Plot.app _ _ _ _ _ _ _ _ q57 (fun (q58 : NSA.Obj.El q51.obj) => q41) q59 :); have q62 := (plot_proof (fun (q61 : NSA.Obj.El q51.obj) => qi2) :); have q63 := (@Plot.app _ _ _ _ _ _ _ _ q60 (fun
          (q61 : NSA.Obj.El q51.obj) => qi2) q62 :); have q91 := (fun (q64 : Probe) (q65 : NSA.Obj.El (Arr q64.obj q51.obj)) (q66 : NSA.Obj.El q64.obj → NSA.Obj.El I) (q67 : Plot q66) => have q68 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (GermKit.U.standard Type)) I q64 :); have q70 := (plot_proof (fun (q69 : NSA.Obj.El q64.obj) => qi1) :); have q71 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q64) q68) (fun (q69 : NSA.Obj.El q64.obj) => qi1) q70 :);
          have q73 := (plot_proof (fun (q72 : NSA.Obj.El q64.obj) => q41) :); have q74 := (@Plot.app _ _ _ _ _ _ _ _ q71 (fun (q72 : NSA.Obj.El q64.obj) => q41) q73 :); have q76 := (plot_proof (fun (q75 : NSA.Obj.El q64.obj) => qi2) :);
          have q77 := (@Plot.app _ _ _ _ _ _ _ _ q74 (fun (q75 : NSA.Obj.El q64.obj) => qi2) q76 :); have q89 := (fun (q78 : Probe) (q79 : NSA.Obj.El (Arr q78.obj q64.obj)) (q80 : NSA.Obj.El q78.obj → NSA.Obj.El I) (q81 : Plot q80) =>
          have q82 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q78 :); have q83 := (Plot.app (@legal_ieval_const q78.obj q64.obj q79 q78) (plot_id q78) :); have q84 := (Plot.app (@legal_ieval_const q64.obj q51.obj q65 q78) q83 :);
          have q85 := (Plot.app (lF q78) (Plot.app (Plot.asLegal q53 q78) q84) :); have q86 := (Plot.app q85 (Plot.app (Plot.asLegal q67 q78) q83) :); have q87 := (Plot.app (Plot.app (@Flag.legal_d G kx C q78) q82) q86 :); (Plot.app
          (@Scale.legal_pow G 2 q78) (Plot.app q87 (Plot.app q85 q81)) :) :); have q90 := (@plot_fun q64 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q38 (fun i => instLawElInternalSpaceDyn I) (fun i x =>
          Scale.instLawRWitnessInternalSpaceDyn G) (fun i i' => Flag.d (F (q52 (ieval q65 i)) (q66 i)) (F (q52 (ieval q65 i)) i') ^ 2) q89 :); (Plot.app q77 q90 :) :); have q92 := (@plot_fun q51 (fun i => NSA.Obj.El I) (fun i x =>
          Scale.R G) q4 q38 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => ravg fun i' => Flag.d (F (q52 i) i_1) (F (q52 i) i') ^ 2) q91 :); (Plot.app q63 q92 :)
        have q94 := @legal_fun (NSA.Obj.El D) (fun x => Scale.R G) q4 q38 (instLawElInternalSpaceDyn D) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => ravg fun i' => Flag.d (F i i_1) (F i i') ^ 2) q93
        have q95 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El D) ravg (instSummatorRElReval q47) (fun i => ravg fun i_1 => ravg fun i' => Flag.d (F i i_1) (F i i') ^ 2) q94
        have q96 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q48 q49 _ (@instSupportSupp D q47)
        have q97 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false
          (Attains.instAscendLe ravg false) _ _ _ _ q50 q95 True.intro q0)); intro; apply (sq_ravg (l := by rename_i p4_1 p4_2 p4_3 p4_4 p4_5; exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J) (legal_auto I J)) (plot_proof fun i => ‹Testable I›)) (plot_proof fun i => instHFiniteOfTestable)) (plot_proof fun i => ‹Nonempty (NSA.Obj.El I)›)) (plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Flag.legal_d J_1) (legal_auto V J_1)) (Plot.app (Plot.app (lF J_1) (legal_auto p4_5 J_1)) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (Plot.app (lF J_1) (legal_auto p4_5 J_1)) ‹Plot x_1›))) _).trans
    (suffices q0 : (by rename_i qi1 qi2 _ _ qi3; exact (∀ (i : NSA.Obj.El I), (ravg fun i_1 => Flag.d (F qi3 i) (F qi3 i_1)) ^ 2 ≤ ravg fun i' => Flag.d (F qi3 i) (F qi3 i') ^ 2) : Prop) from (by
        rename_i qi1 qi2 _ _ qi3
        set_option backward.isDefEq.respectTransparency false in
        let q4 := internalSpace Dyn
        let q23 := Space.witness q4
        have q26 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q1 :); have q7 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
          (@legal_ravg G q1) q5) (fun (q6 : NSA.Obj.El q1.obj) => qi1) (plot_proof (fun (q6 : NSA.Obj.El q1.obj) => qi1)) :); have q9 := (fun (q8 : NSA.Obj.El q1.obj) => @instHFiniteOfTestable _ qi1 :); have q11 := (plot_proof (fun
          (q10 : NSA.Obj.El q1.obj) => qi2) :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ (@Plot.app _ _ _ _ _ _ _ _ q7 q9 (plot_proof q9)) (fun (q10 : NSA.Obj.El q1.obj) => qi2) q11 :); have q22 := (fun (q13 : Probe) (q14 : NSA.Obj.El
          (Arr q13.obj q1.obj)) (q15 : NSA.Obj.El q13.obj → NSA.Obj.El I) (q16 : Plot q15) => have q17 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q13 :); have q18 := (Plot.app (lF q13) (@legal_auto _ _ _
          (NSA.instAllLegalEl D) qi3 q13) :); have q19 := (Plot.app (@legal_ieval_const q13.obj q1.obj q14 q13) (plot_id q13) :); have q20 := (Plot.app q18 (Plot.app (Plot.asLegal q3 q13) q19) :); have q21 := (Plot.app (Plot.app
          (@Flag.legal_d G kx C q13) q17) q20 :); (Plot.app q21 (Plot.app q18 q16) :) :); have q24 := (@plot_fun q1 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q23 (fun i => instLawElInternalSpaceDyn I) (fun i x =>
          Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => Flag.d (F qi3 (q2 i)) (F qi3 i_1)) q22 :); (Plot.app (@Scale.legal_pow G 2 q1) (Plot.app q12 q24) :)
        have q27 := @instHFiniteOfTestable _ qi1
        have q28 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q23 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => (ravg fun i_1 => Flag.d (F qi3 i) (F qi3 i_1)) ^ 2 :) q26
        let q29 := HDist.measure (HDist.unif I)
        have q30 := @HMeasure.slim_of_testable _ q29 qi1
        have q31 := @instModMassMeasure I G (HDist.unif I)
        have q32 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q29) (fun i => (ravg fun i_1 => Flag.d (F qi3 i) (F qi3 i_1)) ^ 2 :) q28
        have q58 := fun (q33 : Probe) (q34 : NSA.Obj.El q33.obj → NSA.Obj.El I) (q35 : Plot q34) => have q36 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q33 :); have q38 := (plot_proof (fun
          (q37 : NSA.Obj.El q33.obj) => qi1) :); have q39 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg G q33) q36) (fun (q37 : NSA.Obj.El q33.obj) => qi1) q38 :); have q41 := (plot_proof (fun (q40 : NSA.Obj.El q33.obj) => q27) :);
          have q42 := (@Plot.app _ _ _ _ _ _ _ _ q39 (fun (q40 : NSA.Obj.El q33.obj) => q27) q41 :); have q44 := (plot_proof (fun (q43 : NSA.Obj.El q33.obj) => qi2) :); have q45 := (@Plot.app _ _ _ _ _ _ _ _ q42 (fun
          (q43 : NSA.Obj.El q33.obj) => qi2) q44 :); have q56 := (fun (q46 : Probe) (q47 : NSA.Obj.El (Arr q46.obj q33.obj)) (q48 : NSA.Obj.El q46.obj → NSA.Obj.El I) (q49 : Plot q48) => have q50 := (@legal_auto _ _ _
          (@Obj.instAllLegal G kx C) V q46 :); have q51 := (Plot.app (lF q46) (@legal_auto _ _ _ (NSA.instAllLegalEl D) qi3 q46) :); have q52 := (Plot.app (@legal_ieval_const q46.obj q33.obj q47 q46) (plot_id q46) :);
          have q53 := (Plot.app q51 (Plot.app (Plot.asLegal q35 q46) q52) :); have q54 := (Plot.app (Plot.app (@Flag.legal_d G kx C q46) q50) q53 :); (Plot.app (@Scale.legal_pow G 2 q46) (Plot.app q54 (Plot.app q51 q49)) :) :);
          have q57 := (@plot_fun q33 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q23 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i' => Flag.d (F qi3 (q34 i))
          (F qi3 i') ^ 2 :) q56 :); (Plot.app q45 q57 :)
        have q59 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q23 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i' => Flag.d (F qi3 i) (F qi3 i') ^ 2 :) q58
        have q60 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q29) (fun i => ravg fun i' => Flag.d (F qi3 i) (F qi3 i') ^ 2 :) q59
        have q61 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q30 q31 _ (@instSupportSupp I q29)
        have q62 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false
          (Attains.instAscendLe ravg false) _ _ _ _ q32 q60 True.intro q0)); intro; exact sq_ravg (l := by rename_i p4_1 p4_2 p4_3 p4_4 p4_5 p4_6; exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Flag.legal_d J) (legal_auto V J)) (legal_auto (F p4_5 p4_6) J)) (Plot.app (Plot.app (lF J) (legal_auto p4_5 J)) ‹Plot x›)) _
  suffices ravg (fun x => ravg fun i => S i (F x i)) -
      ravg (fun x => ravg fun j => ravg fun i => S i (F x j)) ≤ L*r by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4
     have q2 := @instHFiniteOfTestable _ qi3
     have q3 := @instHFiniteOfTestable _ qi1
     have q5 := @Scale.instIsStrictOrderedRingR G
     let q6 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q5 }
     let q7 := r ^ 2
     let q8 := ravg fun x => variance (F x)
     let q9 := q8 - 0
     let q10 := max q9 0
     let q11 := Tropic.Step.one q6
     let q12 := (ravg fun x => ravg fun i => S i (F x i)) - ravg fun x => ravg fun j => ravg fun i => S i (F x j)
     let q13 := max q12 0
     let q14 := L * r
     let q15 := Tropic.Step.zero q6
     let q16 := Tropic.Op.sub q6 q13 q15
     let q17 := Tropic.Op.sub q6 q7 q8
     let q18 := Tropic.Op.sub q6 q12 q14
     let q19 : (Tropic.Basis q6) := { base := 31, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q11) (Tropic.fork q6 2 (fun h => q13) fun h => L)) (Tropic.fork q6 5 (Tropic.fork q6 4
                                        (fun h => r) fun h => q14) (Tropic.fork q6 6 (fun h => q7) fun h => q16))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q9) fun h => q15) (Tropic.fork q6 10 (fun h => q8) fun h =>
       Tropic.Op.sub q6 q10 q9)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q17) fun h => Tropic.Op.sub q6 q13 q12) (Tropic.fork q6 14 (fun h => q12) fun h => q18))) }
     have q20 := Tropic.spot_intro q6 q19 11 (Tropic.Op.sub q6 q10 q9) 31 rfl rfl
     have q21 := Tropic.Lin.radd _ _ _ _ q20 _ _ (Tropic.spot_intro q6 q19 8 q9 31 rfl rfl) _ _ (Tropic.spot_intro q6 q19 0 q10 31 rfl rfl) (Tropic.Op.subRow q6 q10 q9)
     have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q19 12 q17 31 rfl rfl) _ _ (Tropic.spot_intro q6 q19 10 q8 31 rfl rfl) _ _ (Tropic.spot_intro q6 q19 6 q7 31 rfl rfl) (Tropic.Op.subRow q6 q7 q8)
     have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q21) _ q22
     have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 _ q9 _ (@Tropic.spot_intro q6 _ 8 q9 31 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 9 _ 31 rfl rfl) q8 _ (@Tropic.spot_intro q6 _ 10 q8 31 rfl rfl) (@Tropic.Op.subRow q6 q8 _)) _ q23
     have q25 := Tropic.Step.of_zero _ _ true (@Eq.refl (Scale.R G) q15)
     have q26 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q6 q19 9 q15 31 rfl rfl) q25
     have q27 := Tropic.Lin.ofZero _ _ true q7 _ q24
     have q28 := Tropic.Lin.plus _ _ _ _ _ q27 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))) q26
     have q30 := @Iff.mp _ (Tropic.Good q6 true true q17) (Tropic.Op.leSub q6 q7 q8) b
     have q31 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q6 q19 12 q17 31 rfl rfl) q30
     have q32 := Tropic.Lin.ofGood _ _ true q7 false _ _ q20 (Tropic.Op.maxX q6 q9 q15)
     have q33 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 11)) q32 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))) q31
     have q37 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q19 15 q18 31 rfl rfl) _ _ (Tropic.spot_intro q6 q19 5 q14 31 rfl rfl) _ _ (Tropic.spot_intro q6 q19 14 q12 31 rfl rfl) (Tropic.Op.subRow q6 q12 q14)
     have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q19 _ (@Tropic.Lin.radd q6 q19 q16 _ (Tropic.spot_intro q6 q19 7 q16 31 rfl rfl) q15 _ (Tropic.spot_intro q6 q19 9 q15 31 rfl rfl) q13 _
       (@Tropic.spot_intro q6 q19 2 q13 31 rfl rfl) (@Tropic.Op.subRow q6 q13 q15))) _ q37
     have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q19 _ _ (@Tropic.spot_intro q6 q19 13 _ 31 rfl rfl) q12 _ (@Tropic.spot_intro q6 q19 14 q12 31 rfl rfl) q13 _ (@Tropic.spot_intro q6 q19 2 q13 31 rfl rfl)
       (@Tropic.Op.subRow q6 q13 q12)) _ q38
     have q40 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) q15)
     have q41 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q6 q19 9 q15 31 rfl rfl) q40
     have q42 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q39) (Tropic.Pack.spot (Nat.pow 31 9)) q41
     let q45 := Tropic.Step.two q6
     have q46 := Tropic.Lin.ofZero _ _ false q13 _ (@Tropic.Lin.rzNeg q6 q19 _ (@Tropic.Lin.radd q6 q19 q16 _ (Tropic.spot_intro q6 q19 7 q16 31 rfl rfl) q15 _ (Tropic.spot_intro q6 q19 9 q15 31 rfl rfl) q13 _
       (Tropic.spot_intro q6 q19 2 q13 31 rfl rfl) (@Tropic.Op.subRow q6 q13 q15)))
     have q47 := Tropic.Lin.ofGood _ _ false q13 false _ _ (Tropic.spot_intro q6 q19 9 q15 31 rfl rfl) rfl
     have q52 := @Iff.mp _ (¬Tropic.Cmp q6 d q11 q10) (@Iff.refl _) tiny
     have q61 := @Iff.mp _ (Tropic.Good q6 true true q18) (Tropic.Op.leSub q6 q12 q14) this
     have q62 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q6 q19 15 q18 31 rfl rfl) q61
     have q81 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q19 1 q11 31 rfl rfl)
     have q82 := Tropic.Mag.ofUnit _ _ d _ (Tropic.Mag.negUnit _ _ _ q81)
     have q100 := Tropic.checked q6 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 31 4)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 31 3)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 31 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))))))) 31 rfl rfl
     have q102 := fun (q1 : ¬AlmostLE d (ravg fun x => ravg fun i => S i (F x i)) (ravg fun x => ravg fun j => ravg fun i => S i (F x j))) => have q51 := (fun (q50 : ¬Tropic.Cmp q6 d q11 q13) => q1 (@Iff.mpr _ _ (@Iff.refl _) q50) :);
       have q53 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q51) (Tropic.Step.cmp_z _ _ _ _ q52) :); have q55 := (fun (q44 : ¬Tropic.Cmp q6 q45 q13 q16) => have q48 := (Tropic.Lin.ofSmall _ _ false _ false _ _
       (Tropic.spot_intro q6 q19 7 q16 31 rfl rfl) q44 :); have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 9)) q47 (Tropic.Pack.spot (Nat.pow 31 7)) q48 :); (Tropic.Lin.finish q6 q19 false q13 false (Tropic.Pack.spot
       (Nat.pow 31 2)) (Tropic.spot_intro q6 q19 2 q13 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 7)))) (Tropic.Lin.plus _ _ _ _ _ q46 _ q49) 0 (@Tropic.checked q6 q19 _ 31 rfl rfl) q53 :) :); have q57 := (fun
       (q43 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q13 q12)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q55) q53 (Tropic.Op.maxComp q6 q12 q15 q43) :); have q58 := (Tropic.Step.of_zero _ _ true
       (Classical.byContradiction q57) :); have q59 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _ (@Tropic.spot_intro q6 q19 13 _ 31 rfl rfl) q58 :); have q68 := (fun (q65 : Tropic.Good q6 true true q16) => have q66 := (Tropic.Step.sign_zero _ q16
       (Tropic.Op.maxY q6 q12 q15) q65 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q55) q53 q66 :) :); have q70 := (fun (q36 : ¬Tropic.Promo q6 true q16 q14) => have q60 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro q6 q19 5 q14 31 rfl rfl) q36 :); have q63 := (Tropic.Lin.plus q6 q19 true q16 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))) q60 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))) q62 :);
       have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))) q59 _ q63 :); (Tropic.Lin.finish q6 q19 true q16 true (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.spot_intro q6 q19 7 q16 31 rfl rfl)
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot (Nat.pow 31 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 31 15)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14)))))) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15)))))) (Tropic.Lin.plus _ _ _ _ _ q42 _ q64) 0 (@Tropic.checked q6 q19 _ 31 rfl rfl) q68 :) :);
       have q71 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q70) :); have q72 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q55) q53 :); have q74 := (fun (q35 : Tropic.Good q6 true true q7) =>
       have q73 := (Tropic.Step.prod_right q6 L r q14 rfl (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 r q7 1 rfl) (@Tropic.Step.sign_zero q6 q7 (@Tropic.Step.pow_even q6 r q7 1 rfl) q35)) :);
       (Tropic.Step.cmp_link _ q45 _ _ q71 q72 q73 :) :); have q76 := (fun (q4 : ¬Tropic.Promo q6 true q7 q10) => have q29 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q19 0 q10 31 rfl rfl) q4 :);
       have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) q29 _ q33 :); (Tropic.Lin.finish q6 q19 true q7 true (Tropic.Pack.spot (Nat.pow 31 6)) (@Tropic.spot_intro q6 _ 6 q7 31 rfl rfl)
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10)))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12)))))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q34) 0 (@Tropic.checked q6 q19 _ 31 rfl rfl) q74 :) :);
       have q77 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q76) :); have q80 := (fun (q78 : Tropic.Good q6 false false q7) => have q79 := (Tropic.Step.prod_right q6 L r q14 rfl (@Iff.mp _ _
       (@Tropic.Step.pow_zero_link q6 r q7 1 rfl) q78) :); (Tropic.Step.cmp_link _ q45 _ _ q71 q72 q79 :) :); have q83 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 1 q11 31 rfl rfl) _ _
       (Tropic.spot_intro q6 q19 2 q13 31 rfl rfl) (Classical.byContradiction q51) (Tropic.Step.cmp_z _ _ _ _ q52) (Tropic.Mag.rootMark q6 d) :); have q84 := (@Tropic.Mag.plus.{0} q6 q19 d (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 31 1))) q82 (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) 2) (Tropic.Mag.times _ _ _ _ q83 2) :); have q85 := (Tropic.Mag.times _ _ _ _
       (@Tropic.Mag.ofUnit q6 q19 d _ (@Tropic.Mag.ofMul q6 q19 L _ (@Tropic.spot_intro q6 q19 3 L 31 rfl rfl) r _ (@Tropic.spot_intro q6 q19 4 r 31 rfl rfl) q14 _ (Tropic.spot_intro q6 q19 5 q14 31 rfl rfl) rfl
       (@Tropic.Step.cmp_link q6 q45 q16 q14 q71 q72))) 2 :); have q88 := (fun (q86 : Tropic.Good q6 false false r) => Tropic.Step.cmp_link _ q45 _ _ q71 q72 (Tropic.Step.prod_right q6 L r q14 rfl q86) :);
       have q89 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q6 q19 4 r 31 rfl rfl) _ _ (Tropic.spot_intro q6 q19 6 q7 31 rfl rfl) _ rfl q88 :); have q90 := (Tropic.Mag.ofUnit _ _ d _ (Tropic.Mag.negUnit _ _ _ q89) :);
       have q91 := (Tropic.Mag.plus _ _ _ _ q84 _ (Tropic.Mag.plus _ _ _ _ q85 _ q90) :); have q94 := (fun (q92 : Tropic.Good q6 false false L) => Tropic.Step.cmp_link _ q45 _ _ q71 q72 (Tropic.Step.prod_left q6 L r q14 rfl q92) :);
       have q95 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 3 L 31 rfl rfl) _ _ (Tropic.spot_intro q6 q19 1 q11 31 rfl rfl) mod q94 (Tropic.Mag.rootMark q6 d) :); have q96 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.times _ _ _ _ q95 2) _ (@Tropic.Mag.times q6 q19 d _ (@Tropic.Mag.weak q6 q19 d q45 q13 _ (Tropic.spot_intro q6 q19 2 q13 31 rfl rfl) q16 _ (Tropic.spot_intro q6 q19 7 q16 31 rfl rfl) (Classical.byContradiction q55) q53
       (@Tropic.Mag.twoMark q6 d)) 2) :); have q97 := (Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q6 q19 6 q7 31 rfl rfl) _ _ (Tropic.spot_intro q6 q19 0 q10 31 rfl rfl) q77 q80 (Tropic.Mag.twoMark q6 d) :);
       have q98 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q19 d _ (@Tropic.Mag.weak q6 q19 d q45 q16 _ (Tropic.spot_intro q6 q19 7 q16 31 rfl rfl) q14 _ (Tropic.spot_intro q6 q19 5 q14 31 rfl rfl) q71 q72
       (@Tropic.Mag.twoMark q6 d)) 2) _ q97 :); have q99 := (Tropic.Mag.plus _ _ _ _ q91 _ (Tropic.Mag.plus _ _ _ _ q96 _ q98) :); have q101 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q19 0 q10 31 rfl rfl) _ _
       (Tropic.spot_intro q6 q19 1 q11 31 rfl rfl) q52 (Tropic.Step.cmp_link _ q45 _ _ q77 q80) _ q99 q100 :); (Tropic.Mag.finish _ _ q101 :)
     exact Classical.byContradiction q102)
  unfold r; (suffices q0 : ∀ (i : NSA.Obj.El D), ((ravg fun i_1 => S i_1 (F i i_1)) - ravg fun j => ravg fun i_1 => S i_1 (F i j)) ≤ L * ravg fun j => ravg fun i_1 => Flag.d (F i j) (F i i_1) from (by
                set_option backward.isDefEq.respectTransparency false in
                rename_i qi1 qi2 qi3 qi4
                let q4 : (Space.{1}) := internalSpace Dyn
                let q21 := Space.witness q4
                have q23 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El D) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q1 :); have q7 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
                  (@legal_ravg.{0} G q1) q5) (fun (q6 : NSA.Obj.El q1.obj) => qi1) (plot_proof (fun (q6 : NSA.Obj.El q1.obj) => qi1)) :); have q9 := (fun (q8 : NSA.Obj.El q1.obj) => @instHFiniteOfTestable _ qi1 :); have q11 := (plot_proof
                  (fun (q10 : NSA.Obj.El q1.obj) => qi2) :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ (@Plot.app _ _ _ _ _ _ _ _ q7 q9 (plot_proof q9)) (fun (q10 : NSA.Obj.El q1.obj) => qi2) q11 :); have q20 := (fun (q13 : Probe)
                  (q14 : NSA.Obj.El (Arr q13.obj q1.obj)) (q15 : NSA.Obj.El q13.obj → NSA.Obj.El I) (q16 : Plot q15) => have q17 := (Plot.app (@legal_ieval_const q13.obj q1.obj q14 q13) (plot_id q13) :); have q18 := (Plot.app (lF q13)
                  (Plot.app (Plot.asLegal q3 q13) q17) :); (Plot.app (Plot.app (lS q13) q16) (Plot.app q18 q16) :) :); have q22 := (@plot_fun q1 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q21 (fun i => instLawElInternalSpaceDyn I)
                  (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => S i_1 (F (q2 i) i_1)) q20 :); (Plot.app q12 q22 :)
                have q24 := @instHFiniteOfTestable _ qi1
                have q25 := @legal_fun (NSA.Obj.El D) (fun x => Scale.R G) q4 q21 (instLawElInternalSpaceDyn D) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => S i_1 (F i i_1)) q23
                have q26 := @instHFiniteOfTestable _ qi3
                let q27 := HDist.measure (HDist.unif D)
                have q28 := @HMeasure.slim_of_testable _ q27 qi3
                have q29 := @instModMassMeasure D G (HDist.unif D)
                have q30 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El D) ravg (instSummatorRElReval q27) (fun i => ravg fun i_1 => S i_1 (F i i_1)) q25
                have q70 := fun (q31 : Probe) (q32 : NSA.Obj.El q31.obj → NSA.Obj.El D) (q33 : Plot q32) => have q34 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q31 :); have q36 := (plot_proof (fun
                  (q35 : NSA.Obj.El q31.obj) => qi1) :); have q37 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q31) q34) (fun (q35 : NSA.Obj.El q31.obj) => qi1) q36 :); have q39 := (plot_proof (fun
                  (q38 : NSA.Obj.El q31.obj) => q24) :); have q40 := (@Plot.app _ _ _ _ _ _ _ _ q37 (fun (q38 : NSA.Obj.El q31.obj) => q24) q39 :); have q42 := (plot_proof (fun (q41 : NSA.Obj.El q31.obj) => qi2) :);
                  have q43 := (@Plot.app _ _ _ _ _ _ _ _ q40 (fun (q41 : NSA.Obj.El q31.obj) => qi2) q42 :); have q68 := (fun (q44 : Probe) (q45 : NSA.Obj.El (Arr q44.obj q31.obj)) (q46 : NSA.Obj.El q44.obj → NSA.Obj.El I)
                  (q47 : Plot q46) => have q48 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q44 :); have q50 := (plot_proof (fun (q49 : NSA.Obj.El q44.obj) => qi1) :); have q51 := (@Plot.app _ _ _ _ _ _ _ _
                  (Plot.app (@legal_ravg.{0} G q44) q48) (fun (q49 : NSA.Obj.El q44.obj) => qi1) q50 :); have q53 := (plot_proof (fun (q52 : NSA.Obj.El q44.obj) => q24) :); have q54 := (@Plot.app _ _ _ _ _ _ _ _ q51 (fun
                  (q52 : NSA.Obj.El q44.obj) => q24) q53 :); have q56 := (plot_proof (fun (q55 : NSA.Obj.El q44.obj) => qi2) :); have q57 := (@Plot.app _ _ _ _ _ _ _ _ q54 (fun (q55 : NSA.Obj.El q44.obj) => qi2) q56 :); have q66 := (fun
                  (q58 : Probe) (q59 : NSA.Obj.El (Arr q58.obj q44.obj)) (q60 : NSA.Obj.El q58.obj → NSA.Obj.El I) (q61 : Plot q60) => have q62 := (Plot.app (@legal_ieval_const q58.obj q44.obj q59 q58) (plot_id q58) :);
                  have q63 := (Plot.app (@legal_ieval_const q44.obj q31.obj q45 q58) q62 :); have q64 := (Plot.app (lF q58) (Plot.app (Plot.asLegal q33 q58) q63) :); have q65 := (Plot.app q64 (Plot.app (Plot.asLegal q47 q58) q62) :);
                  (Plot.app (Plot.app (lS q58) q61) q65 :) :); have q67 := (@plot_fun q44 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q21 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G)
                  (fun i i_1 => S i_1 (F (q32 (ieval q45 i)) (q46 i))) q66 :); (Plot.app q57 q67 :) :); have q69 := (@plot_fun q31 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q21 (fun i => instLawElInternalSpaceDyn I) (fun i x =>
                  Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => ravg fun i_1 => S i_1 (F (q32 i) j)) q68 :); (Plot.app q43 q69 :)
                have q71 := @legal_fun (NSA.Obj.El D) (fun x => Scale.R G) q4 q21 (instLawElInternalSpaceDyn D) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun j => ravg fun i_1 => S i_1 (F i j)) q70
                have q72 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El D) ravg (instSummatorRElReval q27) (fun i => ravg fun j => ravg fun i_1 => S i_1 (F i j)) q71
                have q114 := fun (q73 : Probe) (q74 : NSA.Obj.El q73.obj → NSA.Obj.El D) (q75 : Plot q74) => have q76 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q73 :); have q78 := (plot_proof (fun
                  (q77 : NSA.Obj.El q73.obj) => qi1) :); have q79 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q73) q76) (fun (q77 : NSA.Obj.El q73.obj) => qi1) q78 :); have q81 := (plot_proof (fun
                  (q80 : NSA.Obj.El q73.obj) => q24) :); have q82 := (@Plot.app _ _ _ _ _ _ _ _ q79 (fun (q80 : NSA.Obj.El q73.obj) => q24) q81 :); have q84 := (plot_proof (fun (q83 : NSA.Obj.El q73.obj) => qi2) :);
                  have q85 := (@Plot.app _ _ _ _ _ _ _ _ q82 (fun (q83 : NSA.Obj.El q73.obj) => qi2) q84 :); have q112 := (fun (q86 : Probe) (q87 : NSA.Obj.El (Arr q86.obj q73.obj)) (q88 : NSA.Obj.El q86.obj → NSA.Obj.El I)
                  (q89 : Plot q88) => have q90 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q86 :); have q92 := (plot_proof (fun (q91 : NSA.Obj.El q86.obj) => qi1) :); have q93 := (@Plot.app _ _ _ _ _ _ _ _
                  (Plot.app (@legal_ravg.{0} G q86) q90) (fun (q91 : NSA.Obj.El q86.obj) => qi1) q92 :); have q95 := (plot_proof (fun (q94 : NSA.Obj.El q86.obj) => q24) :); have q96 := (@Plot.app _ _ _ _ _ _ _ _ q93 (fun
                  (q94 : NSA.Obj.El q86.obj) => q24) q95 :); have q98 := (plot_proof (fun (q97 : NSA.Obj.El q86.obj) => qi2) :); have q99 := (@Plot.app _ _ _ _ _ _ _ _ q96 (fun (q97 : NSA.Obj.El q86.obj) => qi2) q98 :); have q110 := (fun
                  (q100 : Probe) (q101 : NSA.Obj.El (Arr q100.obj q86.obj)) (q102 : NSA.Obj.El q100.obj → NSA.Obj.El I) (q103 : Plot q102) => have q104 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q100 :); have q105 := (Plot.app
                  (@legal_ieval_const q100.obj q86.obj q101 q100) (plot_id q100) :); have q106 := (Plot.app (@legal_ieval_const q86.obj q73.obj q87 q100) q105 :); have q107 := (Plot.app (lF q100) (Plot.app (Plot.asLegal q75 q100) q106) :);
                  have q108 := (Plot.app q107 (Plot.app (Plot.asLegal q89 q100) q105) :); have q109 := (Plot.app (Plot.app (@Flag.legal_d G kx C q100) q104) q108 :); (Plot.app q109 (Plot.app q107 q103) :) :); have q111 := (@plot_fun q86
                  (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q21 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => Flag.d (F (q74 (ieval q87 i)) (q88 i)) (F (q74
                  (ieval q87 i)) i_1)) q110 :); (Plot.app q99 q111 :) :); have q113 := (@plot_fun q73 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q21 (fun i => instLawElInternalSpaceDyn I) (fun i x =>
                  Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => ravg fun i_1 => Flag.d (F (q74 i) j) (F (q74 i) i_1)) q112 :); (Plot.app q85 q113 :)
                have q115 := @legal_fun (NSA.Obj.El D) (fun x => Scale.R G) q4 q21 (instLawElInternalSpaceDyn D) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun j => ravg fun i_1 => Flag.d (F i j) (F i i_1)) q114
                have q116 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El D) ravg (instSummatorRElReval q27) (fun i => ravg fun j => ravg fun i_1 => Flag.d (F i j) (F i i_1)) q115
                have q117 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q28 q29 _ (@instSupportSupp D q27)
                have q118 := @Scale.instIsStrictOrderedRingR G
                exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ (Sums.sub _ q30 q72) (Sums.mul_left _ L q116) True.intro q0)); intro x
  rw [←ravg_const (I:=I) (ravg (fun i => S i (F x i)))]
  (suffices q0 : ∀ (i : NSA.Obj.El I), ((ravg fun i => S i (F x i)) - ravg fun i_1 => S i_1 (F x i)) ≤ L * ravg fun i_1 => Flag.d (F x i) (F x i_1) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 _ _
      let q4 : (Space.{1}) := internalSpace Dyn
      have q5 := @instHFiniteOfTestable _ qi1
      have q7 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => @legal_auto _ _ _ (Scale.instAllLegalR G) (ravg fun i => S i (F x i)) q1
      let q8 := Space.witness q4
      have q9 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i => S i (F x i)) q7
      let q10 := HDist.measure (HDist.unif I)
      have q11 := @HMeasure.slim_of_testable _ q10 qi1
      have q12 := @instModMassMeasure I G (HDist.unif I)
      have q13 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q10) (fun i => ravg fun i => S i (F x i)) q9
      have q36 := fun (q14 : Probe) (q15 : NSA.Obj.El q14.obj → NSA.Obj.El I) (q16 : Plot q15) => have q17 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q14 :); have q19 := (plot_proof (fun
        (q18 : NSA.Obj.El q14.obj) => qi1) :); have q20 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q14) q17) (fun (q18 : NSA.Obj.El q14.obj) => qi1) q19 :); have q22 := (plot_proof (fun (q21 : NSA.Obj.El q14.obj) => q5) :);
        have q23 := (@Plot.app _ _ _ _ _ _ _ _ q20 (fun (q21 : NSA.Obj.El q14.obj) => q5) q22 :); have q25 := (plot_proof (fun (q24 : NSA.Obj.El q14.obj) => qi2) :); have q26 := (@Plot.app _ _ _ _ _ _ _ _ q23 (fun
        (q24 : NSA.Obj.El q14.obj) => qi2) q25 :); have q34 := (fun (q27 : Probe) (q28 : NSA.Obj.El (Arr q27.obj q14.obj)) (q29 : NSA.Obj.El q27.obj → NSA.Obj.El I) (q30 : Plot q29) => have q31 := (Plot.app (lF q27) (@legal_auto _ _ _
        (NSA.instAllLegalEl D) x q27) :); have q32 := (Plot.app (@legal_ieval_const q27.obj q14.obj q28 q27) (plot_id q27) :); have q33 := (Plot.app q31 (Plot.app (Plot.asLegal q16 q27) q32) :); (Plot.app (Plot.app (lS q27) q30) q33 :) :);
        have q35 := (@plot_fun q14 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q8 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => S i_1 (F x (q15 i))) q34 :);
        (Plot.app q26 q35 :)
      have q37 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => S i_1 (F x i)) q36
      have q38 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q10) (fun i => ravg fun i_1 => S i_1 (F x i)) q37
      have q63 := fun (q39 : Probe) (q40 : NSA.Obj.El q39.obj → NSA.Obj.El I) (q41 : Plot q40) => have q42 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q39 :); have q44 := (plot_proof (fun
        (q43 : NSA.Obj.El q39.obj) => qi1) :); have q45 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q39) q42) (fun (q43 : NSA.Obj.El q39.obj) => qi1) q44 :); have q47 := (plot_proof (fun (q46 : NSA.Obj.El q39.obj) => q5) :);
        have q48 := (@Plot.app _ _ _ _ _ _ _ _ q45 (fun (q46 : NSA.Obj.El q39.obj) => q5) q47 :); have q50 := (plot_proof (fun (q49 : NSA.Obj.El q39.obj) => qi2) :); have q51 := (@Plot.app _ _ _ _ _ _ _ _ q48 (fun
        (q49 : NSA.Obj.El q39.obj) => qi2) q50 :); have q61 := (fun (q52 : Probe) (q53 : NSA.Obj.El (Arr q52.obj q39.obj)) (q54 : NSA.Obj.El q52.obj → NSA.Obj.El I) (q55 : Plot q54) => have q56 := (@legal_auto _ _ _
        (@Obj.instAllLegal G kx C) V q52 :); have q57 := (Plot.app (lF q52) (@legal_auto _ _ _ (NSA.instAllLegalEl D) x q52) :); have q58 := (Plot.app (@legal_ieval_const q52.obj q39.obj q53 q52) (plot_id q52) :); have q59 := (Plot.app q57
        (Plot.app (Plot.asLegal q41 q52) q58) :); have q60 := (Plot.app (Plot.app (@Flag.legal_d G kx C q52) q56) q59 :); (Plot.app q60 (Plot.app q57 q55) :) :); have q62 := (@plot_fun q39 (fun i => NSA.Obj.El I) (fun i x =>
        Scale.R G) q4 q8 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => Flag.d (F x (q40 i)) (F x i_1)) q61 :); (Plot.app q51 q62 :)
      have q64 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => Flag.d (F x i) (F x i_1)) q63
      have q65 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q10) (fun i => ravg fun i_1 => Flag.d (F x i) (F x i_1)) q64
      have q66 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q11 q12 _ (@instSupportSupp I q10)
      have q67 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ (Sums.sub _ q13 q38) (Sums.mul_left _ L q65) True.intro q0)); intro; 
                    (suffices q0 : (by rename_i qi1 qi2 _ _ qi3; exact (∀ (i : NSA.Obj.El I), S i (F x i) - S i (F x qi3) ≤ L * Flag.d (F x qi3) (F x i)) : Prop) from (by
                        rename_i qi1 qi2 _ _ qi3
                        set_option backward.isDefEq.respectTransparency false in
                        have q5 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q4 := (Plot.app (lF q1) (@legal_auto _ _ _ (NSA.instAllLegalEl D) x q1) :);
                          (Plot.app (Plot.app (lS q1) q3) (Plot.app q4 q3) :)
                        let q6 := Space.witness (internalSpace Dyn)
                        have q7 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) q6 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => S i (F x i)) q5
                        have q8 := @instHFiniteOfTestable _ qi1
                        let q9 := HDist.measure (HDist.unif I)
                        have q10 := @HMeasure.slim_of_testable _ q9 qi1
                        have q11 := @instModMassMeasure I G (HDist.unif I)
                        have q12 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q9) (fun i => S i (F x i)) q7
                        have q17 := fun (q13 : Probe) (q14 : NSA.Obj.El q13.obj → NSA.Obj.El I) (q15 : Plot q14) => have q16 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C V) (F x qi3) q13 :); (Plot.app (Plot.app (lS q13) q15) q16 :)
                        have q18 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) q6 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => S i (F x qi3)) q17
                        have q19 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q9) (fun i => S i (F x qi3)) q18
                        have q27 := fun (q20 : Probe) (q21 : NSA.Obj.El q20.obj → NSA.Obj.El I) (q22 : Plot q21) => have q23 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q20 :); have q24 := (@legal_auto _ _ _
                          (@Flag.instAllLegal G kx C V) (F x qi3) q20 :); have q25 := (Plot.app (Plot.app (@Flag.legal_d G kx C q20) q23) q24 :); have q26 := (Plot.app (lF q20) (@legal_auto _ _ _ (NSA.instAllLegalEl D) x q20) :);
                          (Plot.app q25 (Plot.app q26 q22) :)
                        have q28 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) q6 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.d (F x qi3) (F x i)) q27
                        have q29 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q9) (fun i => Flag.d (F x qi3) (F x i)) q28
                        have q30 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q10 q11 _ (@instSupportSupp I q9)
                        have q31 := @Scale.instIsStrictOrderedRingR G
                        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ (Sums.sub _ q12 q19) (Sums.mul_left _ L q29) True.intro q0)); intro
  rw [Flag.d_comm]; exact lip ..

variable [Testable J] [Nonempty J]
variable {c : Clock G}
open Deck

set_option maxHeartbeats 4000000 in
/-- Fixed-flag score bound implies lazy-endpoint bound. Expected gossiped score
at starting vertex dominates mean score on endpoint flags (concavity)
and can be bounded via evolved flags at independent vertex (low variance).
Allow negligible loss. -/
theorem decouple [c.Fast] (p : Net I J) (ex : Expands c.d V p)
    (vol : V.dim ≼ₐ[c.d] 1)
    [Testable (Trail c.t J)] [Testable (Deck c.t J)]
    (F : I → V.Flag) (lF : Legal F) (vF : ∀ i, (F i).Within 0 1)
    (S : I → V.Flag → G.R) (lS : Legal S)
    (cv : ∀ i X Y, (S i X + S i Y)/2 ≤ S i (X.mid Y))
    {L : G.R} (mod : L ≼ₐ[c.d] 1) (lip : ∀ i X Y, S i X - S i Y ≤ L * X.d Y)
    (b : G.R)
    (bound : ∀ X : V.Flag, X.Within 0 1 →
      (∀ g, (∀ i, Holds g (F i)) → Holds g X) →
      ravg (fun i => S i X) ≤ₐ[c.d] b) :
    ravg (fun i => ravg fun z : Trail c.t J => S i (F (walk p z c.t i))) ≤ₐ[c.d] b := by
  obtain ⟨d,eq⟩ : ∃ d : Driver c.t I J, ∀ t x, d t x = p := by
    generalize c.t = n
    (suffices q0 : ∀ (n : ℕ) {J I : Type} (p : J → I ≃ I), ∃ (d : ℕ → (Fin n → J) → J → I ≃ I), ∀ (t : ℕ) (x : Fin n → J), d t x = p from (by
        set_option backward.isDefEq.respectTransparency false in
        let q6 := GermKit.U.standard Type
        let q24 := Deck n J
        let q34 := Arr q24 (Net I J)
        have q93 := fun (q1 : ShelfModel.Stage) => have q91 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q89 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 J q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q6 _ J _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q87 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q1 I q7) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ q7
          (@Transfer.Prog.models_empty q1) q8 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ q7 q10 q8 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q11 :);
          have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HPerm I) _ (fun i => q7 i ≃ q7 i) q9 q12 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q86 := (fun (q15 : Reidx q1)
          (q16 : (i : ShelfModel.Sample) → q4 (q15.run i) → q7 (q15.run i) ≃ q7 (q15.run i)) (q17 : Rep q15.stage p q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed ℕ) _ (fun i => ℕ)
          (@Transfer.Prog.models_empty q15.stage) (@Transfer.tr_std q15.stage Type ℕ) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage)
          (Rep.reidx q3 q15) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q2 (q15.run i)))
          (@Transfer.Prog.models_empty q15.stage) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q4 (q15.run i)) q21 (Rep.reidx q5 q15) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q24 _ (fun i => Fin (q2 (q15.run i)) → q4 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) q23 :); have q26 := (Transfer.Prog.models_push _
          (fun ρ => Type) q6 _ J _ (fun i => q4 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q5 q15) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q7 (q15.run i))
          (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q8 q15) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q7 (q15.run i)) q27 (Rep.reidx q8 q15) :); have q29 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HPerm I) _ (fun i => q7 (q15.run i) ≃ q7 (q15.run i)) q26 q29 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Net I J) _ (fun i => q4 (q15.run i) → q7 (q15.run i) ≃ q7 (q15.run i)) q25 q31 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q32 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q34 _ (fun i => (Fin (q2 (q15.run i)) → q4 (q15.run i)) → q4 (q15.run i) → q7 (q15.run i) ≃ q7 (q15.run i)) q18 q33 :);
          have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q35 :); have q80 := (fun (q37 : NSA.Obj.El (Driver n I J)) (q38 : Reidx q15.stage) (q39 : (i : ShelfModel.Sample) → ℕ → (Fin (q2 (q15.run (q38.run i))) → q4
          (q15.run (q38.run i))) → q4 (q15.run (q38.run i)) → q7 (q15.run (q38.run i)) ≃ q7 (q15.run (q38.run i))) (q40 : Rep q38.stage q37 q39) => have q78 := (fun (q41 : NSA.Obj.El (fixed ℕ)) (q42 : Reidx q38.stage)
          (q43 : ShelfModel.Sample → ℕ) (q44 : Rep q42.stage q41 q43) => have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q15.run (q38.run (q42.run i)))) (@Transfer.Prog.models_empty q42.stage) (Rep.reidx
          (Rep.reidx (Rep.reidx q3 q15) q38) q42) :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q2 (q15.run (q38.run
          (q42.run i))))) (@Transfer.Prog.models_empty q42.stage) q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q4 (q15.run (q38.run (q42.run i)))) q47 (Rep.reidx (Rep.reidx
          (Rep.reidx q5 q15) q38) q42) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q48 :); have q76 := (fun (q50 : NSA.Obj.El q24) (q51 : Reidx q42.stage) (q52 : (i : ShelfModel.Sample) → Fin (q2 (q15.run
          (q38.run (q42.run (q51.run i))))) → q4 (q15.run (q38.run (q42.run (q51.run i))))) (q53 : Rep q51.stage q50 q52) => have q54 := (@ieval._proof_1 q24 (Net I J) (ieval q37 q41) q50 :); have q55 := (Transfer.Prog.models_push _
          (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q2 (q15.run (q38.run (q42.run (q51.run i)))))) (@Transfer.Prog.models_empty q51.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _
          (@Transfer.Prog.models_empty q51.stage) (@Rep.reidx _ _ _ n _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q38) q42) q51))) :); have q56 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q15) q38) q42) q51 :);
          have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q4 (q15.run (q38.run (q42.run (q51.run i))))) q55 q56 :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q57 :);
          have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q24 _ (fun i => Fin (q2 (q15.run (q38.run (q42.run (q51.run i))))) → q4 (q15.run (q38.run (q42.run (q51.run i))))) (@Transfer.Prog.models_empty q51.stage) q58 :);
          have q60 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q8 q15) q38) q42) q51 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q7 (q15.run (q38.run (q42.run (q51.run i)))))
          (@Transfer.Prog.models_empty q51.stage) q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q7 (q15.run (q38.run (q42.run (q51.run i))))) q61 q60 :); have q63 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ J _ (fun i => q4 (q15.run (q38.run (q42.run (q51.run i))))) (@Transfer.Prog.models_empty q51.stage) q56 :);
          have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HPerm I) _ (fun i => q7 (q15.run (q38.run (q42.run (q51.run i)))) ≃ q7 (q15.run (q38.run (q42.run (q51.run i))))) q64 q63 :); have q66 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 → ρ.2) _ _ q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Net I J) _ (fun i => q4 (q15.run (q38.run (q42.run (q51.run i)))) → q7 (q15.run (q38.run (q42.run (q51.run i)))) ≃ q7 (q15.run
          (q38.run (q42.run (q51.run i))))) q59 q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q51.stage) (@Transfer.tr_std q51.stage Type ℕ) :);
          have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q34 _ (fun i => (Fin (q2 (q15.run (q38.run (q42.run (q51.run i))))) → q4 (q15.run (q38.run (q42.run (q51.run i))))) → q4 (q15.run (q38.run (q42.run (q51.run i)))) → q7
          (q15.run (q38.run (q42.run (q51.run i)))) ≃ q7 (q15.run (q38.run (q42.run (q51.run i))))) q68 (@Transfer.Prog.rep_readType _ _ _ _ _ q67) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr
          (fixed ℕ) q34) _ q37 _ (fun i => q39 (q42.run (q51.run i))) q69 (Rep.reidx (@Rep.reidx _ _ _ q37 q39 q40 q42) q51) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ q41 _ (fun i => q43 (q51.run i)) q70
          (Rep.reidx q44 q51) :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) q34 q37 q41) _ q71 :); have q73 := (@Transfer.Prog.models_push q51.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
          ρ.1.2 → ρ.2) q34 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q24) (Net I J)) (ieval q37 q41) (fun i => ⟨⟨PUnit.unit, Fin (q2 (q15.run
          (q38.run (q42.run (q51.run i))))) → q4 (q15.run (q38.run (q42.run (q51.run i))))⟩, q4 (q15.run (q38.run (q42.run (q51.run i)))) → q7 (q15.run (q38.run (q42.run (q51.run i)))) ≃ q7 (q15.run (q38.run (q42.run (q51.run i))))⟩)
          (fun i => q39 (q42.run (q51.run i)) (q43 (q51.run i))) q67 q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q24 _ q50 _ q52 q73 q53 :); (Transfer.tr_eq _ _ (ieval (ieval q37 q41) q50) _ _ _
          (Transfer.Prog.rep_read _ _ _ _ _ q54 _ q74) (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p q16 q17 q38) q42) q51) :) :); (Transfer.tr_all q24 _ (fun x => ieval (ieval q37 q41) x = p) (fun i x => q39 (q42.run i)
          (q43 i) x = q16 (q38.run (q42.run i))) q49 q76 :) :); (Transfer.tr_all _ _ (fun t => ∀ (x : NSA.Obj.El q24), ieval (ieval q37 t) x = p) (fun i t => ∀ (x : Fin (q2 (q15.run (q38.run i))) → q4 (q15.run (q38.run i))), q39 i t x = q16
          (q38.run i)) (@Transfer.tr_std q38.stage Type ℕ) q78 :) :); have q81 := (@Transfer.tr_ex q15.stage (Driver n I J) (fun i => ℕ → (Fin (q2 (q15.run i)) → q4 (q15.run i)) → q4 (q15.run i) → q7 (q15.run i) ≃ q7 (q15.run i)) (fun d =>
          ∀ (t : NSA.Obj.El (fixed ℕ)) (x : NSA.Obj.El q24), ieval (ieval d t) x = p) (fun i d => ∀ (t : ℕ) (x : Fin (q2 (q15.run i)) → q4 (q15.run i)), d t x = q16 i) q36 q80 :); have q84 := (fun (q82 : ShelfModel.Sample) => @q0 (q2
          (q15.run q82)) (q4 (q15.run q82)) (q7 (q15.run q82)) (q16 q82) :); (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q81 q84) :) :); (Transfer.discharge _ _ (Net I J) _ _ q14 q86 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q1 (Type 1) Type) q87 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q89 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q91 :)
        exact Transfer.doneClose _ _ q93); rename_i qc6 qc5 qc4 qc3 _ qc1 qc0; clear I J qc6 qc5 qc4 qc3 decouple p ex qc1 qc0 F lF vF S lS cv lip bound n; intro n J I p); exact ⟨fun _ _ => p,fun _ _ => rfl⟩
  obtain ⟨Y,m⟩ := Mix.run c (by (set_option backward.isDefEq.respectTransparency false in
                                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                 let q3 : (Hy ℝ) := hnatCast (Clock.t c)
                                 have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                 have q6 := Tropic.spot_intro q5 ({ base := 3, env := fun h => q3 }) 0 q3 3 rfl rfl
                                 let q7 := Tropic.Step.two q5
                                 have q8 := Tropic.Mag.zero q5 ({ base := 3, env := fun h => q3 }) q7
                                 have q10 := fun (q1 : ¬Grow 2 q3 q3) => have q9 := (Tropic.Mag.forceOut _ _ _ q7 _ _ q6 _ _ q6 q1 (Tropic.Step.cmp_z q5 q7 q3 q3 q1) _ q8 (@Tropic.checked q5 _ _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q9 :)
                                 exact Classical.byContradiction q10)) (Classical.ofNonempty : J) d F lF vF vol
  have ly : Legal Y := m.lic
  have mild : Mix.Mild c V p := by
    intro A l v
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4 _ _ _
     let q2 := 1000000 * edge p A
     have q3 := @Scale.instIsStrictOrderedRingR G
     let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
     let q5 := Scale.res G (hnatCast (Clock.q c))
     let q6 := Tropic.Step.one q4
     let q7 := 100 * edge p A
     let q8 := max (variance A - q7) 0
     have q9 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q6 q8) (@Iff.refl _) (ex _ l v)
     let q11 := variance A - q2
     let q12 := max q11 0
     let q13 := Tropic.Step.zero q4
     let q14 := Tropic.Op.sub q4 q12 q13
     let q15 : (Tropic.Basis q4) := { base := 2000023, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => q6) fun h => q12)) (Tropic.fork q4 3 (fun h => q14) (Tropic.fork q4 4 (fun h => q2)
                                        fun h => edge p A))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => q11) (Tropic.fork q4 7 (fun h => variance A) fun h => Tropic.Op.sub q4 q12 q11)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q13)
       fun h => q7) (Tropic.fork q4 11 (fun h => variance A - q7) fun h => Tropic.Op.sub q4 q8 (variance A - q7)))) }
     have q16 := Tropic.spot_intro q4 q15 7 (variance A) 2000023 rfl rfl
     have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q15 6 q11 2000023 rfl rfl) _ _ (Tropic.spot_intro q4 q15 4 q2 2000023 rfl rfl) _ _ q16 (Tropic.Op.subRow q4 (variance A) q2)
     have q18 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 q15 8 _ 2000023 rfl rfl) _ _ (Tropic.spot_intro q4 q15 6 q11 2000023 rfl rfl) _ _ (Tropic.spot_intro q4 q15 2 q12 2000023 rfl rfl) (Tropic.Op.subRow q4 q12 q11)
     have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ q18
     have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q4 _ q2 _ (@Tropic.spot_intro q4 _ 4 q2 2000023 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 5 _ 2000023 rfl rfl) 1 1000000 (@Tropic.Op.scaleMul q4 _ _ q2 1 1000000 rfl
       (@Tropic.Op.castRow q4 1000000))) _ q19
     have q21 := Tropic.spot_intro q4 q15 5 (edge p A) 2000023 rfl rfl
     have q22 := Tropic.Op.scaleMul q4 100 (edge p A) q7 1 100 rfl (Tropic.Op.castRow q4 100)
     have q23 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q15 10 q7 2000023 rfl rfl) _ _ q21 _ _ q22
     have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q15 _ (@Tropic.Lin.radd q4 q15 q14 _ (@Tropic.spot_intro q4 q15 3 q14 2000023 rfl rfl) q13 _ (@Tropic.spot_intro q4 q15 9 q13 2000023 rfl rfl) q12 _
       (Tropic.spot_intro q4 q15 2 q12 2000023 rfl rfl) (@Tropic.Op.subRow q4 q12 q13))) _ (Tropic.Lin.rzNeg _ _ _ q23)
     have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q15 _ _ (@Tropic.spot_intro q4 q15 11 _ 2000023 rfl rfl) q7 _ (Tropic.spot_intro q4 q15 10 q7 2000023 rfl rfl) _ _ q16 (@Tropic.Op.subRow q4 _ q7)) _ (@Tropic.Lin.rzNeg q4 q15 _
       (@Tropic.Lin.radd q4 q15 _ _ (@Tropic.spot_intro q4 q15 12 _ 2000023 rfl rfl) _ _ (@Tropic.spot_intro q4 q15 11 _ 2000023 rfl rfl) q8 _ (@Tropic.spot_intro q4 q15 0 q8 2000023 rfl rfl) (@Tropic.Op.subRow q4 q8 _)))
     have q26 := Tropic.Lin.rzPlus _ _ _ q20 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q25)
     have q27 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) q13)
     have q28 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q4 q15 9 q13 2000023 rfl rfl) q27
     have q30 := @edge_nonneg _ _ _ _ _ _ qi1 qi2 qi3 qi4 p _ (fun (q29 : Probe) => l q29)
     have q31 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 2000023 5)) (Tropic.Lin.ofGood _ _ true q14 false _ _ q21 q30) 999900
     have q32 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 2000023 9)) q28 _ q31
     have q33 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q26) _ q32
     let q36 := Tropic.Step.two q4
     have q37 := Tropic.Lin.ofZero _ _ false q12 _ (@Tropic.Lin.rzNeg q4 q15 _ (@Tropic.Lin.radd q4 q15 q14 _ (@Tropic.spot_intro q4 q15 3 q14 2000023 rfl rfl) q13 _ (Tropic.spot_intro q4 q15 9 q13 2000023 rfl rfl) q12 _
       (Tropic.spot_intro q4 q15 2 q12 2000023 rfl rfl) (@Tropic.Op.subRow q4 q12 q13)))
     have q38 := Tropic.Lin.ofGood _ _ false q12 false _ _ (Tropic.spot_intro q4 q15 9 q13 2000023 rfl rfl) rfl
     have q51 := Tropic.Lin.ofGood _ _ true q14 false _ _ (@Tropic.spot_intro q4 q15 12 _ 2000023 rfl rfl) (@Tropic.Op.maxX q4 _ q13)
     have q64 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2000023 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2000023 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 2000023 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2000023 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2000023 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2000023 2)))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 2000023 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2000023 3))))))) 2000023 rfl rfl
     have q66 := fun (q1 : ¬AlmostLE (Clock.d c) (variance A) q2) => have q42 := (fun (q41 : ¬Tropic.Cmp q4 q5 q6 q12) => q1 (@Iff.mpr _ _ (@Iff.refl _) q41) :); have q43 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q42)
       (Tropic.Step.cmp_z _ _ _ _ q9) :); have q45 := (fun (q35 : ¬Tropic.Cmp q4 q36 q12 q14) => have q39 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q15 3 q14 2000023 rfl rfl) q35 :);
       have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 2000023 9)) q38 (Tropic.Pack.spot (Nat.pow 2000023 3)) q39 :); (Tropic.Lin.finish q4 q15 false q12 false (Tropic.Pack.spot (Nat.pow 2000023 2))
       (Tropic.spot_intro q4 q15 2 q12 2000023 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2000023 3)) (Tropic.Pack.spot (Nat.pow 2000023 9))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 2000023 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2000023 9)) (Tropic.Pack.spot (Nat.pow 2000023 3)))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q40) 0 (@Tropic.checked q4 q15 _ 2000023 rfl rfl) q43 :) :);
       have q47 := (fun (q34 : ¬Tropic.Good q4 false false (Tropic.Op.sub q4 q12 q11)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45) q43 (Tropic.Op.maxComp q4 q11 q13 q34) :); have q48 := (Tropic.Step.of_zero _ _ true
       (Classical.byContradiction q47) :); have q49 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q4 q15 8 _ 2000023 rfl rfl) q48 :); have q57 := (fun (q54 : Tropic.Good q4 true true q14) =>
       have q55 := (Tropic.Step.sign_zero _ q14 (Tropic.Op.maxY q4 q11 q13) q54 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45) q43 q55 :) :); have q59 := (fun (q10 : ¬Tropic.Promo q4 true q14 q8) =>
       have q50 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q8 2000023 rfl rfl) q10 :); have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2000023 0))) q50 (Tropic.Pack.spot
       (Nat.pow 2000023 12)) q51 :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2000023 8))) q49 _ q52 :); (Tropic.Lin.finish q4 q15 true q14 true (Tropic.Pack.spot (Nat.pow 2000023 3))
       (@Tropic.spot_intro q4 _ 3 q14 2000023 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2000023 4)) 1) (Tropic.Pack.swap
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2000023 5)) 1000000))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2000023 6)) (Tropic.Pack.spot (Nat.pow 2000023 4)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2000023 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2000023 8)) (Tropic.Pack.spot (Nat.pow 2000023 6))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 2000023 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2000023 3)) (Tropic.Pack.spot (Nat.pow 2000023 9))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 2000023 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2000023 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2000023 5)) 100))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2000023 11)) (Tropic.Pack.spot (Nat.pow 2000023 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2000023 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 2000023 12)) (Tropic.Pack.spot (Nat.pow 2000023 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2000023 0)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2000023 9)) (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 2000023 5)) 999900))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2000023 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2000023 0))) (Tropic.Pack.spot
       (Nat.pow 2000023 12))))) (Tropic.Lin.plus _ _ _ _ _ q33 _ q53) 0 (@Tropic.checked q4 q15 _ 2000023 rfl rfl) q57 :) :); have q60 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q59) :);
       have q61 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45) q43 :); have q62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q6 2000023 rfl rfl) _ _ (Tropic.spot_intro q4 q15 2 q12 2000023 rfl rfl)
       (Classical.byContradiction q42) (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.rootMark q4 q5) :); have q63 := (Tropic.Mag.plus _ _ _ _ q62 _ (@Tropic.Mag.plus q4 q15 q5 _ (@Tropic.Mag.weak q4 q15 q5 q36 q12 _
       (Tropic.spot_intro q4 q15 2 q12 2000023 rfl rfl) q14 _ (Tropic.spot_intro q4 q15 3 q14 2000023 rfl rfl) (Classical.byContradiction q45) q43 (@Tropic.Mag.twoMark q4 q5)) _ (@Tropic.Mag.weak q4 q15 q5 q36 q14 _
       (Tropic.spot_intro q4 q15 3 q14 2000023 rfl rfl) q8 _ (Tropic.spot_intro q4 q15 0 q8 2000023 rfl rfl) q60 q61 (@Tropic.Mag.twoMark q4 q5))) :); have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q4 q15 0 q8 2000023 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q6 2000023 rfl rfl) q9 (Tropic.Step.cmp_link _ q36 _ _ q60 q61) _ q63 q64 :); (Tropic.Mag.finish _ _ q65 :)
     exact Classical.byContradiction q66)
  have tiny : ravg (fun x => variance (Y c.t x)) ≤ₐ[c.d] 0 := by
    have k := Mix.shrink m (fun t _ x => by rw [eq]; exact mild) (by (set_option backward.isDefEq.respectTransparency false in
                                                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                      let q3 : (Hy ℝ) := hnatCast (Clock.t c)
                                                                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                      let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                      have q6 := Tropic.spot_intro q5 ({ base := 3, env := fun h => q3 }) 0 q3 3 rfl rfl
                                                                      let q7 := Tropic.Step.two q5
                                                                      have q8 := Tropic.Mag.zero q5 ({ base := 3, env := fun h => q3 }) q7
                                                                      have q10 := fun (q1 : ¬Grow 2 q3 q3) => have q9 := (Tropic.Mag.forceOut _ _ _ q7 _ _ q6 _ _ q6 q1 (Tropic.Step.cmp_z q5 q7 q3 q3 q1) _ q8
                                                                        (@Tropic.checked q5 _ _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q9 :)
                                                                      exact Classical.byContradiction q10)) lF vol
    have w := decay_long c (a:=Mix.rate) (by unfold Mix.rate; norm_num)
      (by unfold Mix.rate; (set_option backward.isDefEq.respectTransparency false in
                            have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                            have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                            have q5 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q4 2000000)
                            let q6 := Tropic.Step.one q4
                            have q7 := Tropic.spot_intro q4 ({ base := 16000001, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.inv q4 2000000) fun h => q6) (Tropic.fork q4 2 (fun h => 1 / 2000000) fun h =>
                              1 - 1 / 2000000) }) 0 (Tropic.Op.inv q4 2000000) 16000001 rfl rfl
                            have q8 := Tropic.spot_intro q4 ({ base := 16000001, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.inv q4 2000000) fun h => q6) (Tropic.fork q4 2 (fun h => 1 / 2000000) fun h =>
                              1 - 1 / 2000000) }) 1 q6 16000001 rfl rfl
                            have q9 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q7 _ _ q8 _ _ q5)
                            have q10 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q4 _ _ _ (@Tropic.spot_intro q4 _ 2 _ 16000001 rfl rfl) _ _ q7 1 1 (@Tropic.Op.scaleMul q4 q6 _ _ 1 1 (@Tropic.Op.divRow q4 q6 _) (@Tropic.Op.oneRow q4)))
                            have q11 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q10 2000000) _ (@Tropic.Lin.rzTimes q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 3 _ 16000001 rfl rfl) _ _
                              (@Tropic.spot_intro q4 _ 2 _ 16000001 rfl rfl) q6 _ q8 (@Tropic.Op.subRow q4 q6 _)) 2000000)
                            have q12 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q9 _ q11)
                            have q13 := Tropic.spot_intro q4 ({ base := 16000001, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.inv q4 2000000) fun h => q6) (Tropic.fork q4 2 (fun h => 1 / 2000000) fun h =>
                              1 - 1 / 2000000) }) 3 (1 - 1 / 2000000) 16000001 rfl rfl
                            have q16 := fun (q1 : @Not (@Grow (NSA.Obj.El (fixed ℝ)) _ _ 2 1 (1 - 1 / 2000000))) => have q14 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16000001 3)))
                              (Tropic.Lin.ofSmall _ _ true q6 true _ _ q13 q1) 2000000 :); (Tropic.Lin.finish q4 ({ base := 16000001, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.inv q4 2000000) fun h => q6)
                                                                                                                      (Tropic.fork q4 2 (fun h => 1 / 2000000) fun h => 1 - 1 / 2000000) }) true q6 true (Tropic.Pack.spot (Nat.pow 16000001 1))
                                                                                              (@Tropic.spot_intro _ _ 1 _ 16000001 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                                                              (Tropic.Pack.spot (Nat.pow 16000001 0)) 2000000) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 16000001 1)) 1))))
                                                                                              (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 16000001 2)) 1)
                                                                                              (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 16000001 0)) 1)))) 2000000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                              (Tropic.Pack.spot (Nat.pow 16000001 3)) (Tropic.Pack.spot (Nat.pow 16000001 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                              (Nat.pow 16000001 1)))) 2000000))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16000001 3))) 2000000))
                                                                                              (Tropic.Lin.plus _ _ _ _ _ q12 _ q14) 1999998 (@Tropic.checked q4 _ _ 16000001 rfl rfl) (Tropic.Step.pos_one q4) :)
                            exact Classical.byContradiction q16)) (by unfold Mix.rate; norm_num) (by unfold Mix.rate; (set_option backward.isDefEq.respectTransparency false in
                                                                                                                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                                       have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                                       let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                                                       let q5 := Tropic.Step.one q4
                                                                                                                       have q6 := Tropic.Op.scaleMul _ _ _ (1 / 2000000) _ _ (Tropic.Op.divRow q4 q5 2000000) (Tropic.Op.oneRow q4)
                                                                                                                       have q7 := Tropic.spot_intro q4 ({ base := 20000003, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.inv q4 2000000) fun h => q5) (Tropic.fork q4 2
                                                                                                                         (fun h => 1 / 2000000) (Tropic.fork q4 3 (fun h => 1 - 1 / 2000000) fun h => 1 - (1 - 1 / 2000000))) }) 2
                                                                                                                         (1 / 2000000) 20000003 rfl rfl
                                                                                                                       have q8 := Tropic.spot_intro q4 ({ base := 20000003, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.inv q4 2000000) fun h => q5) (Tropic.fork q4 2
                                                                                                                         (fun h => 1 / 2000000) (Tropic.fork q4 3 (fun h => 1 - 1 / 2000000) fun h => 1 - (1 - 1 / 2000000))) }) 0
                                                                                                                         (Tropic.Op.inv q4 2000000) 20000003 rfl rfl
                                                                                                                       have q9 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rscale _ _ _ _ q7 _ _ q8 _ _ q6) 2000000
                                                                                                                       have q10 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 20000003 rfl rfl) _ _
                                                                                                                         (@Tropic.spot_intro _ _ 1 _ 20000003 rfl rfl) 2000000 1 (@Tropic.Op.scaleInv _ _ 0 1999999
                                                                                                                         (@Tropic.Op.castRow _ 2000000))) _ q9
                                                                                                                       have q11 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _
                                                                                                                         (@Tropic.spot_intro q4 _ 3 _ 20000003 rfl rfl) _ _ q7 q5 _ (@Tropic.spot_intro q4 _ 1 q5 20000003 rfl rfl)
                                                                                                                         (@Tropic.Op.subRow q4 q5 _))) 2000000
                                                                                                                       have q12 := Tropic.Lin.rzPlus _ _ _ q11 _ (@Tropic.Lin.rzTimes q4 _ _ (@Tropic.Lin.radd q4 _ _ _
                                                                                                                         (@Tropic.spot_intro q4 _ 4 _ 20000003 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 3 _ 20000003 rfl rfl) q5 _
                                                                                                                         (@Tropic.spot_intro q4 _ 1 q5 20000003 rfl rfl) (@Tropic.Op.subRow q4 q5 _)) 2000000)
                                                                                                                       have q13 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q10 _ q12)
                                                                                                                       have q14 := Tropic.spot_intro q4
                                                                                                                         ({ base := 20000003, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.inv q4 2000000) fun h => q5)
                                                                                                                              (Tropic.fork q4 2 (fun h => 1 / 2000000) (Tropic.fork q4 3 (fun h => 1 - 1 / 2000000) fun h =>
                                                                                                                         1 - (1 - 1 / 2000000))) }) 4 (1 - (1 - 1 / 2000000)) 20000003 rfl rfl
                                                                                                                       have q17 := fun (q1 : @Not (@Grow (NSA.Obj.El (fixed ℝ)) _ _ 2 1 (1 - (1 - 1 / 2000000)))) =>
                                                                                                                         have q15 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 20000003 4)))
                                                                                                                         (Tropic.Lin.ofSmall _ _ true q5 true _ _ q14 q1) 2000000 :);
                                                                                                                         (Tropic.Lin.finish q4 ({ base := 20000003, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h =>
                                                                                                                                                    Tropic.Op.inv q4 2000000) fun h => q5) (Tropic.fork q4 2 (fun h => 1 / 2000000)
                                                                                                                            (Tropic.fork q4 3 (fun h => 1 - 1 / 2000000) fun h => 1 - (1 - 1 / 2000000))) }) true q5 true (Tropic.Pack.spot
                                                                                                                            (Nat.pow 20000003 1)) (@Tropic.spot_intro _ _ 1 _ 20000003 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 20000003 0)) 2000000)
                                                                                                                            (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 20000003 1)) 1))) (Tropic.Pack.times
                                                                                                                            (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 20000003 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                                            (Tropic.Pack.spot (Nat.pow 20000003 0)) 1))) 2000000)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 20000003 3)) (Tropic.Pack.spot (Nat.pow 20000003 2)))
                                                                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 20000003 1))))) 2000000) (Tropic.Pack.times (Tropic.Pack.plus
                                                                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 20000003 4)) (Tropic.Pack.spot (Nat.pow 20000003 3))) (Tropic.Pack.swap
                                                                                                                            (Tropic.Pack.spot (Nat.pow 20000003 1)))) 2000000))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                            (Nat.pow 20000003 4))) 2000000)) (Tropic.Lin.plus _ _ _ _ _ q13 _ q15) 0 (@Tropic.checked q4 _ _ 20000003 rfl rfl)
                                                                                                                            (Tropic.Step.pos_one q4) :)
                                                                                                                       exact Classical.byContradiction q17))
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4 _ _ _
     have q2 := @instHFiniteArr _ _ (instHFiniteHFin (Clock.t c)) (@instHFiniteOfTestable _ qi3)
     have q3 := @instNonemptyElArr (HFin (Clock.t c)) _ qi4
     let q4 := ravg fun x => variance (Y (Clock.t c) x)
     have q6 := @Scale.instIsStrictOrderedRingR G
     let q7 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q6 }
     let q8 := q4 - 0
     let q9 := max q8 0
     let q10 := Tropic.Step.zero q7
     let q11 := Tropic.Op.sub q7 q9 q10
     let q12 := Scale.res G (Mix.rate ^ Clock.t c)
     let q13 := variance F
     let q14 := q12 * q13
     let q15 := max (q4 - q14) 0
     let q16 := Tropic.Step.one q7
     let q17 := Tropic.Op.sub q7 q13 (dim V)
     let q18 : (Tropic.Basis q7) := { base := 23, env := Tropic.fork q7 6 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q15) (Tropic.fork q7 1 (fun h => q16) fun h => q9)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => q11) fun h => q8)
                                        (Tropic.fork q7 5 (fun h => q10) fun h => q4))) (Tropic.fork q7 10 (Tropic.fork q7 8 (Tropic.fork q7 7 (fun h => Tropic.Op.sub q7 q9 q8) fun h => q4 - q14) (Tropic.fork q7 9 (fun h => q14) fun h =>
       Tropic.Op.sub q7 q15 (q4 - q14))) (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h => q17) fun h => dim V) (Tropic.fork q7 13 (fun h => q13) fun h => q12))) }
     have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q18 4 q8 23 rfl rfl) _ _ (Tropic.spot_intro q7 q18 5 q10 23 rfl rfl) _ _ (Tropic.spot_intro q7 q18 6 q4 23 rfl rfl) (Tropic.Op.subRow q7 q4 q10)
     have q20 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q7 q18 7 _ 23 rfl rfl) _ _ (Tropic.spot_intro q7 q18 4 q8 23 rfl rfl) _ _ (Tropic.spot_intro q7 q18 2 q9 23 rfl rfl) (Tropic.Op.subRow q7 q9 q8)
     have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q19) _ q20
     have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q18 _ _ (@Tropic.spot_intro q7 q18 8 _ 23 rfl rfl) q14 _ (@Tropic.spot_intro q7 q18 9 q14 23 rfl rfl) q4 _ (Tropic.spot_intro q7 q18 6 q4 23 rfl rfl)
       (@Tropic.Op.subRow q7 q4 q14)) _ (@Tropic.Lin.rzNeg q7 q18 _ (@Tropic.Lin.radd q7 q18 _ _ (@Tropic.spot_intro q7 q18 10 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 8 _ 23 rfl rfl) q15 _ (@Tropic.spot_intro q7 q18 0 q15 23 rfl rfl)
       (@Tropic.Op.subRow q7 q15 _)))
     have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q18 _ (@Tropic.Lin.radd q7 q18 q11 _ (@Tropic.spot_intro q7 q18 3 q11 23 rfl rfl) q10 _ (Tropic.spot_intro q7 q18 5 q10 23 rfl rfl) q9 _
       (Tropic.spot_intro q7 q18 2 q9 23 rfl rfl) (@Tropic.Op.subRow q7 q9 q10))) _ q22
     have q24 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q23)
     have q25 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) q10)
     have q26 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q7 q18 5 q10 23 rfl rfl) q25
     have q27 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 5)) q26 2
     let q30 := Tropic.Step.two q7
     have q31 := Tropic.Lin.ofZero _ _ false q9 _ (@Tropic.Lin.rzNeg q7 q18 _ (@Tropic.Lin.radd q7 q18 q11 _ (@Tropic.spot_intro q7 q18 3 q11 23 rfl rfl) q10 _ (Tropic.spot_intro q7 q18 5 q10 23 rfl rfl) q9 _
       (Tropic.spot_intro q7 q18 2 q9 23 rfl rfl) (@Tropic.Op.subRow q7 q9 q10)))
     have q32 := Tropic.Lin.ofGood _ _ false q9 false _ _ (Tropic.spot_intro q7 q18 5 q10 23 rfl rfl) rfl
     let q36 := Scale.res G (hnatCast (Clock.q c))
     have q38 := @Iff.mp _ (¬Tropic.Cmp q7 q36 q16 q12) (@Iff.refl _) w
     have q52 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q18 1 q16 23 rfl rfl)
     have q53 := Tropic.Mag.ofUnit _ _ q36 _ (Tropic.Mag.negUnit _ _ _ q52)
     have q58 := @Iff.mp _ (Tropic.Good q7 true true q17) (Tropic.Op.leSub q7 q13 (dim V)) (@variance_bound _ _ _ _ _ qi1 qi2 _ lF vF)
     have q59 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q7 q18 11 q17 23 rfl rfl) q58
     have q64 := @variance_nonneg _ _ _ _ _ qi1 qi2 _ (fun (q63 : Probe) => lF q63)
     have q82 := Tropic.Lin.ofGood _ _ true q11 false _ _ (@Tropic.spot_intro q7 q18 10 _ 23 rfl rfl) (@Tropic.Op.maxX q7 _ q10)
     have q93 := @Iff.mp _ (¬Tropic.Cmp q7 q36 q16 q15) (@Iff.refl _) k
     have q95 := Tropic.checked q7 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))))))) 23 rfl rfl
     have q97 := fun (q1 : ¬AlmostLE (Clock.d c) q4 0) => have q37 := (fun (q35 : ¬Tropic.Cmp q7 q36 q16 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q35) :); have q39 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37)
       (Tropic.Step.cmp_z _ _ _ _ q38) :); have q41 := (fun (q29 : ¬Tropic.Cmp q7 q30 q9 q11) => have q33 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q18 3 q11 23 rfl rfl) q29 :); have q34 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.spot (Nat.pow 23 5)) q32 (Tropic.Pack.spot (Nat.pow 23 3)) q33 :); (Tropic.Lin.finish q7 q18 false q9 false (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q7 q18 2 q9 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot
       (Nat.pow 23 3)))) (Tropic.Lin.plus _ _ _ _ _ q31 _ q34) 0 (@Tropic.checked q7 q18 _ 23 rfl rfl) q39 :) :); have q43 := (fun (q28 : ¬Tropic.Good q7 false false (Tropic.Op.sub q7 q9 q8)) => Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q41) q39 (Tropic.Op.maxComp q7 q8 q10 q28) :); have q44 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q43) :); have q45 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _
       (@Tropic.spot_intro q7 q18 7 _ 23 rfl rfl) q44 :); have q46 := (Tropic.Lin.plus _ _ _ _ _ q27 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q45 :); have q49 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q41) q39 :); have q54 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 1 q16 23 rfl rfl) _ _ (Tropic.spot_intro q7 q18 2 q9 23 rfl rfl) (Classical.byContradiction q37)
       (Tropic.Step.cmp_z _ _ _ _ q38) (Tropic.Mag.rootMark q7 q36) :); have q75 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 2 q9 23 rfl rfl) _ _ (Tropic.spot_intro q7 q18 3 q11 23 rfl rfl) (Classical.byContradiction q41) q39
       (Tropic.Mag.twoMark q7 q36) :); have q79 := (fun (q47 : Tropic.Promo q7 true q11 q14) => have q51 := (fun (q48 : Tropic.Good q7 false false q12) => Tropic.Step.cmp_link _ q30 _ _ (Tropic.Step.promo_cmp _ _ _ _ q47) q49
       (Tropic.Step.prod_left q7 q12 q13 q14 rfl q48) :); have q55 := (Tropic.Mag.plus _ _ _ _ q54 _ (@Tropic.Mag.ofUnit q7 q18 q36 _ (@Tropic.Mag.ofMul q7 q18 q12 _ (Tropic.spot_intro q7 q18 14 q12 23 rfl rfl) q13 _
       (@Tropic.spot_intro q7 q18 13 q13 23 rfl rfl) q14 _ (Tropic.spot_intro q7 q18 9 q14 23 rfl rfl) rfl (@Tropic.Step.cmp_link q7 q30 q11 q14 (Tropic.Step.promo_cmp _ _ _ _ q47) q49))) :); have q67 := (fun
       (q62 : Tropic.Good q7 true true q13) => have q65 := (Tropic.Step.prod_right q7 q12 q13 q14 rfl (Tropic.Step.sign_zero q7 q13 q64 q62) :); (Tropic.Step.cmp_link _ q30 _ _ (Tropic.Step.promo_cmp _ _ _ _ q47) q49 q65 :) :);
       have q69 := (fun (q56 : ¬Tropic.Promo q7 true q13 (dim V)) => have q57 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q18 12 (dim V) 23 rfl rfl) q56 :); have q60 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 12))) q57 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) q59 :); have q61 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q18 _ q13 _ (@Tropic.Lin.radd q7 q18 q17 _
       (@Tropic.spot_intro q7 q18 11 q17 23 rfl rfl) _ _ (Tropic.spot_intro q7 q18 12 (dim V) 23 rfl rfl) q13 _ (Tropic.spot_intro q7 q18 13 q13 23 rfl rfl) (@Tropic.Op.subRow q7 q13 _))) _ q60 :); (Tropic.Lin.finish q7 q18 true q13 true
       (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.spot_intro q7 q18 13 q13 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))) q61 0 (@Tropic.checked q7 q18 _ 23 rfl rfl) q67 :) :);
       have q70 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q69) :); have q73 := (fun (q71 : Tropic.Good q7 false false q13) => Tropic.Step.cmp_link _ q30 _ _ (Tropic.Step.promo_cmp _ _ _ _ q47) q49
       (Tropic.Step.prod_right q7 q12 q13 q14 rfl q71) :); have q74 := (Tropic.Mag.weak q7 q18 q36 q36 (dim V) (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.spot_intro q7 q18 12 (dim V) 23 rfl rfl) q16 (Tropic.Pack.spot (Nat.pow 23 1))
       (Tropic.spot_intro q7 q18 1 q16 23 rfl rfl) vol (Tropic.Step.cmp_link _ q30 _ _ q70 q73) (Tropic.Mag.rootMark q7 q36) :); have q76 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q74 _ q75) _ (@Tropic.Mag.plus q7 q18 q36 _
       (@Tropic.Mag.weak q7 q18 q36 q30 q11 _ (Tropic.spot_intro q7 q18 3 q11 23 rfl rfl) q14 _ (Tropic.spot_intro q7 q18 9 q14 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q47) q49 (Tropic.Mag.twoMark q7 q36)) _
       (@Tropic.Mag.weak q7 q18 q36 q30 q13 _ (Tropic.spot_intro q7 q18 13 q13 23 rfl rfl) _ _ (Tropic.spot_intro q7 q18 12 (dim V) 23 rfl rfl) q70 q73 (Tropic.Mag.twoMark q7 q36))) :); have q77 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q53 _ q55) _ q76 :); have q78 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 14 q12 23 rfl rfl) _ _ (Tropic.spot_intro q7 q18 1 q16 23 rfl rfl) q38 q51 _ q77
       (@Tropic.checked q7 q18 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q78 :) :); have q80 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q18 9 q14 23 rfl rfl) q79 :); have q89 := (fun (q86 : Tropic.Good q7 true true q11) =>
       have q87 := (Tropic.Step.sign_zero _ q11 (Tropic.Op.maxY q7 q8 q10) q86 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q39 q87 :) :); have q91 := (fun (q5 : ¬Tropic.Promo q7 true q11 q15) =>
       have q81 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q18 0 q15 23 rfl rfl) q5 :); have q83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q81 (Tropic.Pack.spot
       (Nat.pow 23 10)) q82 :); have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q80 _ q83 :); have q85 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q24 _ q46) _ q84 :);
       (Tropic.Lin.finish q7 q18 true q11 true (Tropic.Pack.spot (Nat.pow 23 3)) (@Tropic.spot_intro q7 _ 3 q11 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot
       (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 23 5)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.spot
       (Nat.pow 23 10))))) q85 0 (@Tropic.checked q7 q18 _ 23 rfl rfl) q89 :) :); have q92 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q91) :); have q94 := (Tropic.Mag.plus _ _ _ _ q54 _ (@Tropic.Mag.plus q7 q18 q36 _ q75 _
       (@Tropic.Mag.weak q7 q18 q36 q30 q11 _ (Tropic.spot_intro q7 q18 3 q11 23 rfl rfl) q15 _ (Tropic.spot_intro q7 q18 0 q15 23 rfl rfl) q92 q49 (Tropic.Mag.twoMark q7 q36))) :); have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q7 q18 0 q15 23 rfl rfl) _ _ (Tropic.spot_intro q7 q18 1 q16 23 rfl rfl) q93 (Tropic.Step.cmp_link _ q30 _ _ q92 q49) _ q94 q95 :); (Tropic.Mag.finish _ _ q96 :)
     exact Classical.byContradiction q97)
  have upper : ravg (fun x => ravg fun i => S i (Y c.t x i)) ≤ₐ[c.d] b := by
    apply (diagonal (Y c.t) (by exact fun I_1 => Plot.app (ly I_1) (legal_auto (Clock.t c) I_1)) tiny S lS mod lip).trans
    (suffices q0 : ∀ (i : NSA.Obj.El (Deck (Clock.t c) J)), AlmostLE (Clock.d c) (ravg fun j => ravg fun i_1 => S i_1 (Y (Clock.t c) i j)) b from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2 _ qi3 _ _ qi4
        let q3 := Deck (Clock.t c) J
        let q37 : (Space.{1}) := Space.witness (internalSpace Dyn)
        have q40 := @instHFiniteOfTestable _ qi1
        have q42 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q1 :); have q7 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
          (@legal_ravg.{0} G q1) q5) (fun (q6 : NSA.Obj.El q1.obj) => qi1) (plot_proof (fun (q6 : NSA.Obj.El q1.obj) => qi1)) :); have q9 := (fun (q8 : NSA.Obj.El q1.obj) => @instHFiniteOfTestable _ qi1 :); have q11 := (plot_proof (fun
          (q10 : NSA.Obj.El q1.obj) => qi2) :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ (@Plot.app _ _ _ _ _ _ _ _ q7 q9 (plot_proof q9)) (fun (q10 : NSA.Obj.El q1.obj) => qi2) q11 :); have q39 := (fun (q13 : Probe) (q14 : NSA.Obj.El
          (Arr q13.obj q1.obj)) (q15 : NSA.Obj.El q13.obj → NSA.Obj.El I) (q16 : Plot q15) => have q17 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q13 :); have q19 := (plot_proof (fun (q18 : NSA.Obj.El q13.obj) =>
          qi1) :); have q20 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q13) q17) (fun (q18 : NSA.Obj.El q13.obj) => qi1) q19 :); have q22 := (fun (q21 : NSA.Obj.El q13.obj) => @instHFiniteOfTestable _ qi1 :);
          have q23 := (@Plot.app _ _ _ _ _ _ _ _ q20 q22 (plot_proof q22) :); have q25 := (plot_proof (fun (q24 : NSA.Obj.El q13.obj) => qi2) :); have q26 := (@Plot.app _ _ _ _ _ _ _ _ q23 (fun (q24 : NSA.Obj.El q13.obj) => qi2) q25 :);
          have q36 := (fun (q27 : Probe) (q28 : NSA.Obj.El (Arr q27.obj q13.obj)) (q29 : NSA.Obj.El q27.obj → NSA.Obj.El I) (q30 : Plot q29) => have q31 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (Clock.t c) q27 :);
          have q32 := (Plot.app (@legal_ieval_const q27.obj q13.obj q28 q27) (plot_id q27) :); have q33 := (Plot.app (@legal_ieval_const q13.obj q1.obj q14 q27) q32 :); have q34 := (Plot.app (Plot.app (ly q27) q31) (Plot.app
          (Plot.asLegal q4 q27) q33) :); have q35 := (Plot.app q34 (Plot.app (Plot.asLegal q16 q27) q32) :); (Plot.app (Plot.app (lS q27) q30) q35 :) :); have q38 := (@plot_fun q13 (fun i => NSA.Obj.El I) (fun i x => Scale.R G)
          (internalSpace Dyn) q37 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => S i_1 (Y (Clock.t c) (q2 (ieval q14 i)) (q15 i))) q36 :); (Plot.app q26 q38 :) :);
          have q41 := (@plot_fun q1 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) (internalSpace Dyn) q37 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => ravg fun i_1 => S i_1 (Y
          (Clock.t c) (q2 i) j)) q39 :); (Plot.app q12 q41 :)
        have q43 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q37 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun j => ravg fun i_1 => S i_1 (Y
          (Clock.t c) i j)) q42
        have q44 := @instHFiniteOfTestable _ qi4
        have q45 := @instNonemptyElArr (HFin (Clock.t c)) _ qi3
        let q46 := HDist.measure (HDist.unif q3)
        have q47 := @HMeasure.slim_of_testable _ q46 qi4
        have q48 := @instModMassMeasure q3 G (HDist.unif q3)
        have q49 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q46) (fun i => ravg fun j => ravg fun i_1 => S i_1 (Y (Clock.t c) i j)) q43
        have q50 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q47) b rfl
        have q51 := @Grow.refl (Scale.R G) Scale.instFieldR Scale.instLinearOrderR (Clock.d c) 1
        have q52 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q47 q48 _ (@instSupportSupp q3 q46)
        have q53 := @Scale.instIsStrictOrderedRingR G
        have q54 := @instDisplayRElRexpectOfNat _ G _ q47
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostLEOfDisplay ravg false (Clock.d c)) _ _ _ _ q49 q50 q51 q0)); intro; 
                      (suffices q0 : (by rename_i qi1 qi2 _ _ _ _ _ qi3; exact (∀ (i : NSA.Obj.El I), AlmostLE (Clock.d c) (ravg fun i_1 => S i_1 (Y (Clock.t c) qi3 i)) b) : Prop) from (by
                          rename_i qi1 qi2 _ _ _ _ _ qi3
                          set_option backward.isDefEq.respectTransparency false in
                          have q21 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q4 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q1 :); have q6 := (@Plot.app _ _ _ _ _ _ _ _
                            (Plot.app (@legal_ravg G q1) q4) (fun (q5 : NSA.Obj.El q1.obj) => qi1) (plot_proof (fun (q5 : NSA.Obj.El q1.obj) => qi1)) :); have q8 := (fun (q7 : NSA.Obj.El q1.obj) => @instHFiniteOfTestable _ qi1 :);
                            have q10 := (@Plot.app _ _ _ _ _ _ _ _ (@Plot.app _ _ _ _ _ _ _ _ q6 q8 (plot_proof q8)) (fun (q9 : NSA.Obj.El q1.obj) => qi2) (plot_proof (fun (q9 : NSA.Obj.El q1.obj) => qi2)) :); have q19 := (fun (q11 : Probe)
                            (q12 : NSA.Obj.El (Arr q11.obj q1.obj)) (q13 : NSA.Obj.El q11.obj → NSA.Obj.El I) (q14 : Plot q13) => have q15 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (Clock.t c) q11 :);
                            have q16 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Deck (Clock.t c) J)) qi3 q11 :); have q17 := (Plot.app (@legal_ieval_const q11.obj q1.obj q12 q11) (plot_id q11) :); have q18 := (Plot.app (Plot.app (Plot.app
                            (ly q11) q15) q16) (Plot.app (Plot.asLegal q3 q11) q17) :); (Plot.app (Plot.app (lS q11) q14) q18 :) :); have q20 := (@plot_fun q1 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) (internalSpace Dyn) (Space.witness
                            (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => S i_1 (Y (Clock.t c) qi3 (q2 i))) q19 :); (Plot.app q10 q20 :)
                          have q22 := @instHFiniteOfTestable _ qi1
                          have q23 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg
                            fun i_1 => S i_1 (Y (Clock.t c) qi3 i)) q21
                          have q24 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif I)) qi1
                          have q25 := @instModMassMeasure I G (HDist.unif I)
                          have q26 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval (HDist.measure (HDist.unif I))) (fun i => ravg fun i_1 => S i_1 (Y (Clock.t c) qi3 i)) q23
                          have q27 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q24) b rfl
                          have q28 := @Grow.refl (Scale.R G) Scale.instFieldR Scale.instLinearOrderR (Clock.d c) 1
                          have q29 := @instSupportSupp I (HDist.measure (HDist.unif I))
                          have q30 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q24 q25 _ q29
                          have q31 := @Scale.instIsStrictOrderedRingR G
                          have q32 := @instDisplayRElRexpectOfNat _ G _ q24
                          exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostLEOfDisplay ravg false (Clock.d c)) _ _ _ _ q26 q27 q28 q0)); intro
    exact bound _ (m.within ..) (fun _ h => m.holds h _ _ _)
  have w : Wind p Y c.t := by
    refine ⟨ly,?_⟩
    intro t tn q lq; rw [Mix.law m t tn q lq]; simp only [eq]
  apply Growth.AlmostLE.trans _ upper
  rw [ravg_swap (hf := by exact fun I_1 => plot_fun fun J_1 r x a => plot_fun fun J_2 r x_1 a => Plot.app (Plot.app (lS J_2) ‹Plot x_1›) (Plot.app (Plot.app (Plot.app (ly J_2) (legal_auto (Clock.t c) J_2)) (Plot.app
    (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2)))) ‹Plot x_1›)) (I:=Deck c.t J) _]
  (suffices q0 : ∀ (i : NSA.Obj.El I), @AlmostLE (Scale.R G) _ _ (Clock.d c) (ravg fun (z : NSA.Obj.El (Trail (Clock.t c) J)) => S i (F (HEquiv.eval (walk p z (Clock.t c)) i))) (@ravg G (Deck (Clock.t c) J) instHFiniteOfTestable _
     (fun i_1 => S i (Y (Clock.t c) i_1 i))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4 _ qi5 qi6
      let q4 : (Space.{1}) := internalSpace Dyn
      have q9 := @instHFiniteProdObj _ _ (@instHFiniteOfTestable _ qi3) (@instHFiniteFixedOfFinite _ Bool.instFinite)
      have q10 := @instHFiniteArr _ _ (instHFiniteHFin (Clock.t c)) q9
      have q13 := @instNonemptyHy _ (@instNonemptyOfInhabited Bool instInhabitedBool)
      have q14 := @instNonemptyElArr (HFin (Clock.t c)) _ (@instNonemptyElProdObj _ _ qi4 q13)
      have q26 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
      let q39 := Space.witness q4
      have q41 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Trail (Clock.t c) J) q1 :); have q7 := (@Plot.app _ _ _ _ _ _ _ _
        (Plot.app (@legal_ravg.{0} G q1) q5) (fun (q6 : NSA.Obj.El q1.obj) => qi5) (plot_proof (fun (q6 : NSA.Obj.El q1.obj) => qi5)) :); have q11 := (@Plot.app _ _ _ _ _ _ _ _ q7 (fun (q8 : NSA.Obj.El q1.obj) => q10) (plot_proof (fun
        (q8 : NSA.Obj.El q1.obj) => q10)) :); have q15 := (plot_proof (fun (q12 : NSA.Obj.El q1.obj) => q14) :); have q16 := (@Plot.app _ _ _ _ _ _ _ _ q11 (fun (q12 : NSA.Obj.El q1.obj) => q14) q15 :); have q38 := (fun (q17 : Probe)
        (q18 : NSA.Obj.El (Arr q17.obj q1.obj)) (q19 : NSA.Obj.El q17.obj → NSA.Obj.El (Trail (Clock.t c) J)) (q20 : Plot q19) => have q21 := (Plot.app (@legal_ieval_const q17.obj q1.obj q18 q17) (plot_id q17) :); have q22 := (Plot.app
        (lS q17) (Plot.app (Plot.asLegal q3 q17) q21) :); have q25 := (fun (q23 : NSA.Obj.El q17.obj) => @HEquiv.eval._proof_1 I I (walk p (q19 q23) (Clock.t c)) (q2 (ieval q18 q23)) :); have q27 := (@legal_auto _ _ _ q26
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) q17 :); have q30 := (fun
        (q28 : NSA.Obj.El q17.obj) => @Path.route._proof_1 I (Hop J) (Clock.t c) (Path.stay p) (q19 q28) (Clock.t c) :); have q31 := (@legal_auto _ _ _ (@NSA.instAllLegalEl _) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) (Net I (Hop J)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (Hop J)) (Clock.t c)) (Path.stay p)) q17 :); have q32 := (Transfer.Prog.plot_push _ (fun ρ =>
        Fin ρ.1.2 → ρ.1.1.2) q31 q20 :); have q33 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (Clock.t c) q17 :); have q34 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q30 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q32 q33) :);
        have q35 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ (fun i => walk p (q19 i) (Clock.t c)) q27 q34 :); have q36 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q35 (Plot.app (Plot.asLegal q3 q17) q21) :);
        have q37 := (@Plot.app _ _ _ _ _ _ _ _ (lF q17) (fun i => HEquiv.eval (walk p (q19 i) (Clock.t c)) (q2 (ieval q18 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q25 q36) :); (Plot.app q22 q37 :) :); have q40 := (@plot_fun q1 (fun i =>
        NSA.Obj.El (Trail (Clock.t c) J)) (fun i x => Scale.R G) q4 q39 (fun i => instLawElInternalSpaceDyn (Trail (Clock.t c) J)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i z => S (q2 i) (F (HEquiv.eval (walk p z
        (Clock.t c)) (q2 i)))) q38 :); (Plot.app q16 q40 :)
      have q42 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q39 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun (i : NSA.Obj.El I) => ravg fun (z : NSA.Obj.El (Trail (Clock.t c) J)) => S i (F
        (HEquiv.eval (walk p z (Clock.t c)) i))) q41
      have q43 := @instHFiniteOfTestable _ qi1
      let q44 := HDist.measure (HDist.unif I)
      have q45 := @HMeasure.slim_of_testable _ q44 qi1
      have q46 := @instModMassMeasure I G (HDist.unif I)
      have q47 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q44) (fun (i : NSA.Obj.El I) => ravg fun (z : NSA.Obj.El (Trail (Clock.t c) J)) => S i (F (HEquiv.eval (walk p z (Clock.t c)) i))) q42
      have q71 := fun (q48 : Probe) (q49 : NSA.Obj.El q48.obj → NSA.Obj.El I) (q50 : Plot q49) => have q51 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Deck (Clock.t c) J) q48 :); have q53 := (plot_proof (fun
        (q52 : NSA.Obj.El q48.obj) => qi6) :); have q54 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q48) q51) (fun (q52 : NSA.Obj.El q48.obj) => qi6) q53 :); have q56 := (fun (q55 : NSA.Obj.El q48.obj) =>
        @instHFiniteOfTestable _ qi6 :); have q57 := (@Plot.app _ _ _ _ _ _ _ _ q54 q56 (plot_proof q56) :); have q59 := (fun (q58 : NSA.Obj.El q48.obj) => @instNonemptyElArr (HFin (Clock.t c)) _ qi4 :);
        have q60 := (@Plot.app _ _ _ _ _ _ _ _ q57 q59 (plot_proof q59) :); have q69 := (fun (q61 : Probe) (q62 : NSA.Obj.El (Arr q61.obj q48.obj)) (q63 : NSA.Obj.El q61.obj → NSA.Obj.El (Deck (Clock.t c) J)) (q64 : Plot q63) =>
        have q65 := (Plot.app (@legal_ieval_const q61.obj q48.obj q62 q61) (plot_id q61) :); have q66 := (Plot.app (lS q61) (Plot.app (Plot.asLegal q50 q61) q65) :); have q67 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ))
        (Clock.t c) q61 :); have q68 := (Plot.app (Plot.app (Plot.app (ly q61) q67) q64) (Plot.app (Plot.asLegal q50 q61) q65) :); (Plot.app q66 q68 :) :); have q70 := (@plot_fun q48 (fun i => NSA.Obj.El (Deck (Clock.t c) J)) (fun i x =>
        Scale.R G) q4 q39 (fun i => instLawElInternalSpaceDyn (Deck (Clock.t c) J)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => S (q49 i) (Y (Clock.t c) i_1 (q49 i))) q69 :); (Plot.app q60 q70 :)
      have q72 := @instHFiniteOfTestable _ qi6
      have q73 := @instNonemptyElArr (HFin (Clock.t c)) _ qi4
      have q74 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q39 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => S i (Y (Clock.t c) i_1 i)) q71
      have q75 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q44) (fun i => ravg fun i_1 => S i (Y (Clock.t c) i_1 i)) q74
      have q76 := @Grow.refl (Scale.R G) Scale.instFieldR Scale.instLinearOrderR (Clock.d c) 1
      have q77 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q45 q46 _ (@instSupportSupp I q44)
      have q78 := @Scale.instIsStrictOrderedRingR G
      have q79 := @instDisplayRElRexpectOfNat _ G _ q45
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostLEOfDisplay ravg false (Clock.d c)) _ _ _ _ q47 q75 q76 q0)); intro i
  have low := w.compare i (fun _ X => -S i X) (by exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x a => Plot.app (Scale.legal_neg J_1) (Plot.app (Plot.app (lS J_1) (legal_auto i J_1)) ‹Plot x›))
    (fun _ X Y => by linarith only [cv i X Y]) c.t le_rfl (by (set_option backward.isDefEq.respectTransparency false in
                                                               let q2 : (Hy ℝ) := hnatCast (Clock.t c)
                                                               have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                               let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                               let q6 := Tropic.Step.one q5
                                                               have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                                               let q9 := Tropic.Step.two q5
                                                               let q10 : (Hy ℝ) := hnatCast c.L
                                                               have q11 := @Iff.mp _ (¬Tropic.Cmp q5 q9 q10 q6) (@Iff.refl _) (@And.left _ _ (@Clock.L_trigger G c))
                                                               let q12 : (Hy ℝ) := hnatCast c.g
                                                               have q13 := @Iff.mp _ (¬Tropic.Cmp q5 q9 q12 q6) (@Iff.refl _) (@And.left _ _ (@Clock.g_trigger G c))
                                                               let q14 := q10 * q12
                                                               have q15 := Tropic.Step.prod_nz q5 q10 q12 q14 rfl (Tropic.Step.cmp_z _ _ _ _ q11) (Tropic.Step.cmp_z _ _ _ _ q13)
                                                               let q16 : (Hy ℝ) := hnatCast (Clock.q c)
                                                               let q17 := Tropic.Op.sub q5 q12 q10
                                                               let q18 : (Tropic.Basis q5) := { base := 17, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => q10))
                                                                                                  (Tropic.fork q5 3 (fun h => q12) (Tropic.fork q5 4 (fun h => q14) fun h => Tropic.Step.cost q5 q10))) (Tropic.fork q5 8 (Tropic.fork q5 6
                                                                 (fun h => q16) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q16) fun h => Scale.v G)) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 (Scale.v G)) (Tropic.fork q5 10
                                                                 (fun h => Tropic.Op.sub q5 q2 q14) fun h => q17))) }
                                                               have q19 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q18 2 q10 17 rfl rfl) _ _ (Tropic.spot_intro q5 q18 3 q12 17 rfl rfl) _ _ (Tropic.spot_intro q5 q18 4 q14 17 rfl rfl)
                                                                 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q14) q15
                                                               let q20 := Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v G) q10) q16
                                                               have q21 := Tropic.Mag.leftMark q5 q20 (Tropic.Mag.join q5 (Scale.v G) q10) q16 (Tropic.Mag.rootMark q5 q20)
                                                               have q22 := Tropic.spot_intro q5 q18 5 (Tropic.Step.cost q5 q10) 17 rfl rfl
                                                               have q23 := Tropic.Mag.marked _ _ _ _ _ q22 (Tropic.Mag.rightMark _ _ _ _ q21)
                                                               have q24 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q19) _ (Tropic.Mag.times _ _ _ _ q23 2)
                                                               have q25 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q6 17 rfl rfl))) _ q24
                                                               have q28 := Tropic.spot_intro q5 q18 10 (Tropic.Op.sub q5 q2 q14) 17 rfl rfl
                                                               have q29 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q14) (@Clock.t_trigger G c))
                                                               have q40 := @Iff.mp _ (Tropic.Good q5 true true q17) (Tropic.Op.leSub q5 q12 q10) (@And.right _ _ (@Clock.g_trigger G c))
                                                               have q41 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q5 q18 11 q17 17 rfl rfl) q40
                                                               have q46 := fun (q44 : Tropic.Good q5 true true q12) => have q45 := (Tropic.Step.sign_zero q5 q12 (trop_hnatCast c.g) q44 :); (Tropic.Step.cmp_z _ _ _ _ q13 q45 :)
                                                               have q48 := fun (q38 : ¬Tropic.Cmp q5 q9 q12 q10) => have q39 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q18 2 q10 17 rfl rfl) q38 :);
                                                                 have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))) q39 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 11))) q41 :);
                                                                 have q43 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q18 _ q12 _ (@Tropic.Lin.radd q5 q18 q17 _ (@Tropic.spot_intro q5 q18 11 q17 17 rfl rfl) q10 _
                                                                 (Tropic.spot_intro q5 q18 2 q10 17 rfl rfl) q12 _ (Tropic.spot_intro q5 q18 3 q12 17 rfl rfl) (@Tropic.Op.subRow q5 q12 q10))) _ q42 :);
                                                                 (Tropic.Lin.finish q5 q18 true q12 true (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.spot_intro q5 q18 3 q12 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                    (Tropic.Pack.spot (Nat.pow 17 11)) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 11))))) q43 0 (@Tropic.checked q5 q18 _ 17 rfl rfl) q46 :)
                                                               have q49 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 3 q12 17 rfl rfl) _ _ (Tropic.spot_intro q5 q18 2 q10 17 rfl rfl) (Classical.byContradiction q48)
                                                                 (Tropic.Step.cmp_z _ _ _ _ q13) (Tropic.Mag.twoMark q5 q20)
                                                               have q51 := Tropic.checked q5 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus
                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 3)))
                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) 2))) (Tropic.Pack.plus (Tropic.Pack.times
                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                 (Nat.pow 17 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                 (Nat.pow 17 3)))))))) 17 rfl rfl
                                                               have q53 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q18 0 q6 17 rfl rfl)
                                                               have q54 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q18 7 _ 17 rfl rfl) (@Tropic.Mag.rightMark q5 q20 _ q16 (Tropic.Mag.rootMark q5 q20))
                                                               have q55 := @Iff.mp _ (¬Tropic.Cmp q5 q9 q16 q6) (@Iff.refl _) (@And.right _ _ (@Clock.q_trigger G c))
                                                               have q56 := Tropic.Mag.weak _ _ _ q9 _ _ (Tropic.spot_intro q5 q18 6 q16 17 rfl rfl) _ _ (@Tropic.spot_intro q5 q18 7 _ 17 rfl rfl) (Tropic.Step.cost_lb q5 q16)
                                                                 (Tropic.Step.cmp_z _ _ _ _ q55) (Tropic.Mag.twoMark q5 q20)
                                                               have q57 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q53) _ (Tropic.Mag.plus _ _ _ _ q54 _ q56)
                                                               have q58 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q6 17 rfl rfl) _ _ (Tropic.spot_intro q5 q18 6 q16 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                                 (@Clock.L_trigger G c))) q8 _ q57 (@Tropic.checked q5 q18 _ 17 rfl rfl)
                                                               have q59 := Tropic.spot_intro q5 q18 8 (Scale.v G) 17 rfl rfl
                                                               have q60 := Tropic.spot_intro q5 q18 9 (Tropic.Step.cost q5 (Scale.v G)) 17 rfl rfl
                                                               have q61 := Tropic.Mag.marked _ _ _ _ _ q60 (Tropic.Mag.leftMark _ _ _ _ q21)
                                                               have q62 := @Iff.mp _ (¬Tropic.Cmp q5 q16 (Scale.v G) q6) (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))
                                                               have q63 := Tropic.Mag.weak _ _ _ q9 _ _ q59 _ _ q60 (Tropic.Step.cost_lb q5 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q62) (Tropic.Mag.twoMark q5 q20)
                                                               have q64 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q53) _ (Tropic.Mag.plus _ _ _ _ q61 _ q63)
                                                               have q65 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q6 17 rfl rfl) _ _ q59 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))) q8 _ q64
                                                                 (@Tropic.checked q5 q18 _ 17 rfl rfl)
                                                               have q67 := fun (q1 : ¬Scale.Mod G q2) => have q34 := (fun (q32 : Tropic.Good q5 true true q2) => have q33 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (Clock.t c)) q32 :);
                                                                 (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1 q33 :) :); have q36 := (fun (q26 : ¬Tropic.Cmp q5 q9 q2 q14) => have q27 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                 (Tropic.spot_intro q5 q18 4 q14 17 rfl rfl) q26 :); have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))) q27 (Tropic.Pack.swap
                                                                 (Tropic.Pack.spot (Nat.pow 17 10))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q28 q29) :); have q31 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q18 _ q2 _
                                                                 (@Tropic.Lin.radd q5 q18 _ _ (@Tropic.spot_intro q5 q18 10 _ 17 rfl rfl) q14 _ (Tropic.spot_intro q5 q18 4 q14 17 rfl rfl) q2 _ (Tropic.spot_intro q5 q18 1 q2 17 rfl rfl)
                                                                 (@Tropic.Op.subRow q5 q2 q14))) _ q30 :); (Tropic.Lin.finish q5 q18 true q2 true (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.spot_intro q5 q18 1 q2 17 rfl rfl) (Tropic.Pack.plus
                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 10)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))))
                                                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 10))))) q31 0
                                                                 (@Tropic.checked q5 q18 _ 17 rfl rfl) q34 :) :); have q37 := (Tropic.Mag.weak q5 q18 q20 q9 q2 (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.spot_intro q5 q18 1 q2 17 rfl rfl) q14
                                                                 (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.spot_intro q5 q18 4 q14 17 rfl rfl) (Classical.byContradiction q36) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1)
                                                                 (Tropic.Mag.twoMark q5 q20) :); have q50 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q18 q20 _ (@Tropic.Mag.weak q5 q18 q20 q9 q10 _
                                                                 (Tropic.spot_intro q5 q18 2 q10 17 rfl rfl) _ _ q22 (@Tropic.Step.cost_lb q5 q10) (Tropic.Step.cmp_z _ _ _ _ q11) (@Tropic.Mag.twoMark q5 q20)) 2) _
                                                                 (Tropic.Mag.plus _ _ _ _ q37 _ q49) :); have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q6 17 rfl rfl) _ _
                                                                 (Tropic.spot_intro q5 q18 1 q2 17 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q25 _ q50) q51 :); have q66 := (Tropic.Mag.joinOut _ _ _ _
                                                                 (Tropic.Mag.joinOut _ _ _ _ q52 q58) q65 :); (Tropic.Mag.finish _ _ q66 :)
                                                               exact Classical.byContradiction q67))
  have l : ravg (fun x => ravg fun z : Trail c.t J => S i (Y 0 x (walk p z c.t i))) ≤
      ravg (fun x => S i (Y c.t x i)) := by
    apply le_trans (b := -ravg (fun x => ravg fun z : Trail c.t J => -S i (Y 0 x (walk p z c.t i))))
    · (suffices q0 : ∀ (i_1 : NSA.Obj.El (Deck (Clock.t c) J)), (ravg fun (z : NSA.Obj.El (Trail (Clock.t c) J)) => S i (Y (OfNat.ofNat (nat_lit 0)) i_1 (HEquiv.eval (walk p z (Clock.t c)) i))) ≤ -ravg fun (z : NSA.Obj.El (Trail
         (Clock.t c) J)) => -S i (Y (OfNat.ofNat (nat_lit 0)) i_1 (HEquiv.eval (walk p z (Clock.t c)) i)) from (by
          set_option backward.isDefEq.respectTransparency false in
          rename_i qi1 qi2 _ qi3 qi4
          let q3 := Deck (Clock.t c) J
          let q5 : (Space.{1}) := internalSpace Dyn
          have q10 := @instHFiniteProdObj _ _ (@instHFiniteOfTestable _ qi1) (@instHFiniteFixedOfFinite _ Bool.instFinite)
          have q11 := @instHFiniteArr _ _ (instHFiniteHFin (Clock.t c)) q10
          have q14 := @instNonemptyHy _ (@instNonemptyOfInhabited Bool instInhabitedBool)
          have q15 := @instNonemptyElArr (HFin (Clock.t c)) _ (@instNonemptyElProdObj _ _ qi2 q14)
          have q29 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
          let q30 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I
          let q34 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) (Net I (Hop J)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ)
            (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (Hop J)) (Clock.t c)) (Path.stay p)
          let q43 := Space.witness q5
          have q45 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q6 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Trail (Clock.t c) J) q1 :);
            have q8 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q1) q6) (fun (q7 : NSA.Obj.El q1.obj) => qi3) (plot_proof (fun (q7 : NSA.Obj.El q1.obj) => qi3)) :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ q8 (fun
            (q9 : NSA.Obj.El q1.obj) => q11) (plot_proof (fun (q9 : NSA.Obj.El q1.obj) => q11)) :); have q16 := (plot_proof (fun (q13 : NSA.Obj.El q1.obj) => q15) :); have q17 := (@Plot.app _ _ _ _ _ _ _ _ q12 (fun
            (q13 : NSA.Obj.El q1.obj) => q15) q16 :); have q42 := (fun (q18 : Probe) (q19 : NSA.Obj.El (Arr q18.obj q1.obj)) (q20 : NSA.Obj.El q18.obj → NSA.Obj.El (Trail (Clock.t c) J)) (q21 : Plot q20) => have q22 := (Plot.app (lS q18)
            (@legal_auto _ _ _ (NSA.instAllLegalEl I) i q18) :); have q23 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 0 q18 :); have q24 := (Plot.app (@legal_ieval_const q18.obj q1.obj q19 q18) (plot_id q18) :);
            have q25 := (Plot.app (Plot.app (ly q18) q23) (Plot.app (Plot.asLegal q4 q18) q24) :); have q28 := (fun (q26 : NSA.Obj.El q18.obj) => @HEquiv.eval._proof_1 I I (walk p (q20 q26) (Clock.t c)) i :); have q33 := (fun
            (q31 : NSA.Obj.El q18.obj) => @Path.route._proof_1 I (Hop J) (Clock.t c) (Path.stay p) (q20 q31) (Clock.t c) :); have q35 := (@legal_auto _ _ _ (@NSA.instAllLegalEl _) q34 q18 :); have q36 := (Transfer.Prog.plot_push _ (fun ρ =>
            Fin ρ.1.2 → ρ.1.1.2) q35 q21 :); have q37 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (Clock.t c) q18 :); have q38 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q33 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q36 q37) :);
            have q39 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ (fun i => walk p (q20 i) (Clock.t c)) (@legal_auto _ _ _ q29 q30 q18) q38 :); have q40 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q39 (@legal_auto _ _ _
            (NSA.instAllLegalEl I) i q18) :); have q41 := (@Plot.app _ _ _ _ _ _ _ _ q25 (fun i_1 => HEquiv.eval (walk p (q20 i_1) (Clock.t c)) i) (@Transfer.Prog.plot_read _ _ _ _ _ _ q28 q40) :); (Plot.app q22 q41 :) :);
            have q44 := (@plot_fun q1 (fun i => NSA.Obj.El (Trail (Clock.t c) J)) (fun i x => Scale.R G) q5 q43 (fun i => instLawElInternalSpaceDyn (Trail (Clock.t c) J)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 z =>
            S i (Y 0 (q2 i_1) (HEquiv.eval (walk p z (Clock.t c)) i))) q42 :); (Plot.app q17 q44 :)
          have q46 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) q5 q43 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun (i_1 : NSA.Obj.El q3) => ravg fun (z : NSA.Obj.El (Trail (Clock.t c) J)) =>
            S i (Y (OfNat.ofNat (nat_lit 0)) i_1 (HEquiv.eval (walk p z (Clock.t c)) i))) q45
          have q47 := @instHFiniteArr _ _ (instHFiniteHFin (Clock.t c)) (@instHFiniteOfTestable _ qi1)
          have q48 := @instNonemptyElArr (HFin (Clock.t c)) _ qi2
          let q49 := HDist.measure (HDist.unif q3)
          have q50 := @HMeasure.slim_of_testable _ q49 qi4
          have q51 := @instModMassMeasure q3 G (HDist.unif q3)
          have q52 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q49) (fun (i_1 : NSA.Obj.El q3) => ravg fun (z : NSA.Obj.El (Trail (Clock.t c) J)) => S i (Y (OfNat.ofNat (nat_lit 0)) i_1 (HEquiv.eval
            (walk p z (Clock.t c)) i))) q46
          have q90 := fun (q53 : Probe) (q54 : NSA.Obj.El q53.obj → NSA.Obj.El q3) (q55 : Plot q54) => have q56 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Trail (Clock.t c) J) q53 :); have q58 := (plot_proof (fun
            (q57 : NSA.Obj.El q53.obj) => qi3) :); have q59 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q53) q56) (fun (q57 : NSA.Obj.El q53.obj) => qi3) q58 :); have q61 := (plot_proof (fun (q60 : NSA.Obj.El q53.obj) =>
            q11) :); have q62 := (@Plot.app _ _ _ _ _ _ _ _ q59 (fun (q60 : NSA.Obj.El q53.obj) => q11) q61 :); have q64 := (plot_proof (fun (q63 : NSA.Obj.El q53.obj) => q15) :); have q65 := (@Plot.app _ _ _ _ _ _ _ _ q62 (fun
            (q63 : NSA.Obj.El q53.obj) => q15) q64 :); have q88 := (fun (q66 : Probe) (q67 : NSA.Obj.El (Arr q66.obj q53.obj)) (q68 : NSA.Obj.El q66.obj → NSA.Obj.El (Trail (Clock.t c) J)) (q69 : Plot q68) => have q70 := (Plot.app (lS q66)
            (@legal_auto _ _ _ (NSA.instAllLegalEl I) i q66) :); have q71 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 0 q66 :); have q72 := (Plot.app (@legal_ieval_const q66.obj q53.obj q67 q66) (plot_id q66) :);
            have q73 := (Plot.app (Plot.app (ly q66) q71) (Plot.app (Plot.asLegal q55 q66) q72) :); have q76 := (fun (q74 : NSA.Obj.El q66.obj) => @HEquiv.eval._proof_1 I I (walk p (q68 q74) (Clock.t c)) i :); have q79 := (fun
            (q77 : NSA.Obj.El q66.obj) => @Path.route._proof_1 I (Hop J) (Clock.t c) (Path.stay p) (q68 q77) (Clock.t c) :); have q80 := (@legal_auto _ _ _ (@NSA.instAllLegalEl _) q34 q66 :); have q81 := (Transfer.Prog.plot_push _ (fun ρ =>
            Fin ρ.1.2 → ρ.1.1.2) q80 q69 :); have q82 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (Clock.t c) q66 :); have q83 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q79 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q81 q82) :);
            have q84 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ (fun i => walk p (q68 i) (Clock.t c)) (@legal_auto _ _ _ q29 q30 q66) q83 :); have q85 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q84 (@legal_auto _ _ _
            (NSA.instAllLegalEl I) i q66) :); have q86 := (@Plot.app _ _ _ _ _ _ _ _ q73 (fun i_1 => HEquiv.eval (walk p (q68 i_1) (Clock.t c)) i) (@Transfer.Prog.plot_read _ _ _ _ _ _ q76 q85) :); (Plot.app (@Scale.legal_neg G q66)
            (Plot.app q70 q86) :) :); have q89 := (@plot_fun q53 (fun i => NSA.Obj.El (Trail (Clock.t c) J)) (fun i x => Scale.R G) q5 q43 (fun i => instLawElInternalSpaceDyn (Trail (Clock.t c) J)) (fun i x =>
            Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 z => -S i (Y 0 (q54 i_1) (HEquiv.eval (walk p z (Clock.t c)) i))) q88 :); (Plot.app q65 q89 :)
          have q91 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) q5 q43 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun (i_1 : NSA.Obj.El q3) => ravg fun (z : NSA.Obj.El (Trail (Clock.t c) J)) =>
            -S i (Y (OfNat.ofNat (nat_lit 0)) i_1 (HEquiv.eval (walk p z (Clock.t c)) i))) q90
          have q92 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q49) (fun (i_1 : NSA.Obj.El q3) => ravg fun (z : NSA.Obj.El (Trail (Clock.t c) J)) => -S i (Y (OfNat.ofNat (nat_lit 0)) i_1
            (HEquiv.eval (walk p z (Clock.t c)) i))) q91
          have q93 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q50 q51 _ (@instSupportSupp q3 q49)
          have q94 := @Scale.instIsStrictOrderedRingR G
          exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q52 (Sums.neg _ q92) True.intro q0)); intro; 
                        (suffices q0 : (by rename_i qi1 qi2 _ qi3 _ qi4; exact (∀ (i_1 : NSA.Obj.El (Trail (Clock.t c) J)), S i (Y 0 qi4 (HEquiv.eval (walk p i_1 (Clock.t c)) i)) ≤ - -S i (Y 0 qi4 (HEquiv.eval (walk p i_1
                                             (Clock.t c)) i))) : Prop) from (by
                            rename_i qi1 qi2 _ qi3 _ qi4
                            set_option backward.isDefEq.respectTransparency false in
                            let q3 := Trail (Clock.t c) J
                            have q11 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
                            let q12 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I
                            let q16 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) (Net I (Hop J)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ)
                              (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (Hop J)) (Clock.t c))
                              (Path.stay p)
                            have q23 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q5 := (Plot.app (lS q1) (@legal_auto _ _ _ (NSA.instAllLegalEl I) i q1) :); have q6 := (@legal_auto _ _ _
                              (NSA.instAllLegalEl (fixed ℕ)) 0 q1 :); have q7 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Deck (Clock.t c) J)) qi4 q1 :); have q10 := (fun (q8 : NSA.Obj.El q1.obj) => @HEquiv.eval._proof_1 I I (walk p (q2 q8)
                              (Clock.t c)) i :); have q15 := (fun (q13 : NSA.Obj.El q1.obj) => @Path.route._proof_1 I (Hop J) (Clock.t c) (Path.stay p) (q2 q13) (Clock.t c) :); have q17 := (Transfer.Prog.plot_push _ (fun ρ =>
                              Fin ρ.1.2 → ρ.1.1.2) (@legal_auto _ _ _ (@NSA.instAllLegalEl _) q16 q1) q4 :); have q18 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (Clock.t c) q1 :);
                              have q19 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q15 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q17 q18) :); have q20 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ (fun i => walk p (q2 i)
                              (Clock.t c)) (@legal_auto _ _ _ q11 q12 q1) q19 :); have q21 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q20 (@legal_auto _ _ _ (NSA.instAllLegalEl I) i q1) :); have q22 := (@Plot.app _ _ _ _ _ _ _ _
                              (Plot.app (Plot.app (ly q1) q6) q7) (fun i_1 => HEquiv.eval (walk p (q2 i_1) (Clock.t c)) i) (@Transfer.Prog.plot_read _ _ _ _ _ _ q10 q21) :); (Plot.app q5 q22 :)
                            have q24 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 =>
                              S i (Y 0 qi4 (HEquiv.eval (walk p i_1 (Clock.t c)) i))) q23
                            have q25 := @instHFiniteProdObj _ _ (@instHFiniteOfTestable _ qi1) (@instHFiniteFixedOfFinite _ Bool.instFinite)
                            have q26 := @instHFiniteArr _ _ (instHFiniteHFin (Clock.t c)) q25
                            have q27 := @instNonemptyHy _ (@instNonemptyOfInhabited Bool instInhabitedBool)
                            have q28 := @instNonemptyElArr (HFin (Clock.t c)) _ (@instNonemptyElProdObj _ _ qi2 q27)
                            let q29 := HDist.measure (HDist.unif q3)
                            have q30 := @HMeasure.slim_of_testable _ q29 qi3
                            have q31 := @instModMassMeasure q3 G (HDist.unif q3)
                            have q32 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q29) (fun i_1 => S i (Y 0 qi4 (HEquiv.eval (walk p i_1 (Clock.t c)) i))) q24
                            have q53 := fun (q33 : Probe) (q34 : NSA.Obj.El q33.obj → NSA.Obj.El q3) (q35 : Plot q34) => have q36 := (Plot.app (lS q33) (@legal_auto _ _ _ (NSA.instAllLegalEl I) i q33) :); have q37 := (@legal_auto _ _ _
                              (NSA.instAllLegalEl (fixed ℕ)) 0 q33 :); have q38 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Deck (Clock.t c) J)) qi4 q33 :); have q41 := (fun (q39 : NSA.Obj.El q33.obj) => @HEquiv.eval._proof_1 I I (walk p
                              (q34 q39) (Clock.t c)) i :); have q44 := (fun (q42 : NSA.Obj.El q33.obj) => @Path.route._proof_1 I (Hop J) (Clock.t c) (Path.stay p) (q34 q42) (Clock.t c) :); have q45 := (@legal_auto _ _ _
                              (@NSA.instAllLegalEl _) q16 q33 :); have q46 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.1.2 → ρ.1.1.2) q45 q35 :); have q47 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (Clock.t c) q33 :);
                              have q48 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q44 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q46 q47) :); have q49 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ (fun i => walk p (q34 i)
                              (Clock.t c)) (@legal_auto _ _ _ q11 q12 q33) q48 :); have q50 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q49 (@legal_auto _ _ _ (NSA.instAllLegalEl I) i q33) :); have q51 := (@Plot.app _ _ _ _ _ _ _ _
                              (Plot.app (Plot.app (ly q33) q37) q38) (fun i_1 => HEquiv.eval (walk p (q34 i_1) (Clock.t c)) i) (@Transfer.Prog.plot_read _ _ _ _ _ _ q41 q50) :); (Plot.app (@Scale.legal_neg G q33) (Plot.app q36 q51) :)
                            have q54 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 =>
                              -S i (Y 0 qi4 (HEquiv.eval (walk p i_1 (Clock.t c)) i))) q53
                            have q55 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q29) (fun i_1 => -S i (Y 0 qi4 (HEquiv.eval (walk p i_1 (Clock.t c)) i))) q54
                            have q56 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q30 q31 _ (@instSupportSupp q3 q29)
                            have q57 := @Scale.instIsStrictOrderedRingR G
                            exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q32 (Sums.neg _ q55) True.intro q0)); intro; rw [neg_neg]
    apply (neg_le_neg low).trans
    (suffices q0 : ∀ (i_1 : NSA.Obj.El (Deck (Clock.t c) J)), - -S i (Y (Clock.t c) i_1 i) ≤ S i (Y (Clock.t c) i_1 i) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 _ _ qi2
        let q3 := Deck (Clock.t c) J
        have q9 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q5 := (Plot.app (lS q1) (@legal_auto _ _ _ (NSA.instAllLegalEl I) i q1) :); have q6 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ))
          (Clock.t c) q1 :); have q7 := (Plot.app (Plot.app (Plot.app (ly q1) q6) q4) (@legal_auto _ _ _ (NSA.instAllLegalEl I) i q1) :); (Plot.app (@Scale.legal_neg G q1) (Plot.app q5 q7) :)
        have q10 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => -S i (Y
          (Clock.t c) i_1 i)) q9
        have q11 := @instHFiniteOfTestable _ qi2
        have q12 := @instNonemptyElArr (HFin (Clock.t c)) _ qi1
        let q13 := HDist.measure (HDist.unif q3)
        have q14 := @HMeasure.slim_of_testable _ q13 qi2
        have q15 := @instModMassMeasure q3 G (HDist.unif q3)
        have q16 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q13) (fun i_1 => -S i (Y (Clock.t c) i_1 i)) q10
        have q23 := fun (q17 : Probe) (q18 : NSA.Obj.El q17.obj → NSA.Obj.El q3) (q19 : Plot q18) => have q20 := (Plot.app (lS q17) (@legal_auto _ _ _ (NSA.instAllLegalEl I) i q17) :); have q21 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (fixed ℕ)) (Clock.t c) q17 :); have q22 := (Plot.app (Plot.app (Plot.app (ly q17) q21) q19) (@legal_auto _ _ _ (NSA.instAllLegalEl I) i q17) :); (Plot.app q20 q22 :)
        have q24 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => S i (Y
          (Clock.t c) i_1 i)) q23
        have q25 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q13) (fun i_1 => S i (Y (Clock.t c) i_1 i)) q24
        have q26 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q14 q15 _ (@instSupportSupp q3 q13)
        have q27 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ (Sums.neg _ q16) q25 True.intro q0)); intro; rw [neg_neg]
  apply Growth.AlmostLE.trans _ (show _ from by exact Growth.AlmostLE.of_le l)
  rw [← ravg_const (I:=Deck c.t J) (ravg (fun z : Trail c.t J => S i (F (walk p z c.t i))))]
  (suffices q0 : ∀ (i_1 : NSA.Obj.El (Deck (Clock.t c) J)), AlmostLE (Clock.d c) (ravg fun (z : NSA.Obj.El (Trail (Clock.t c) J)) => S i (F (HEquiv.eval (walk p z (Clock.t c)) i))) (ravg fun (z : NSA.Obj.El (Trail (Clock.t c) J)) => S i (Y
     (OfNat.ofNat (nat_lit 0)) i_1 (HEquiv.eval (walk p z (Clock.t c)) i))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 _ qi3 qi4
      let q3 := Deck (Clock.t c) J
      have q5 := @instHFiniteProdObj _ _ (@instHFiniteOfTestable _ qi1) (@instHFiniteFixedOfFinite _ Bool.instFinite)
      have q6 := @instHFiniteArr _ _ (instHFiniteHFin (Clock.t c)) q5
      have q7 := @instNonemptyHy _ (@instNonemptyOfInhabited Bool instInhabitedBool)
      have q8 := @instNonemptyElArr (HFin (Clock.t c)) _ (@instNonemptyElProdObj _ _ qi2 q7)
      have q10 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => @legal_auto _ _ _ (Scale.instAllLegalR G) (ravg fun (z : NSA.Obj.El (Trail (Clock.t c) J)) => S i (F (HEquiv.eval (walk p z (Clock.t c)) i))) q1
      let q11 : (Space.{1}) := Space.witness (internalSpace Dyn)
      have q12 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q11 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun (i_1 : NSA.Obj.El q3) => ravg fun (z : NSA.Obj.El (Trail
        (Clock.t c) J)) => S i (F (HEquiv.eval (walk p z (Clock.t c)) i))) q10
      have q13 := @instHFiniteArr _ _ (instHFiniteHFin (Clock.t c)) (@instHFiniteOfTestable _ qi1)
      have q14 := @instNonemptyElArr (HFin (Clock.t c)) _ qi2
      let q15 := HDist.measure (HDist.unif q3)
      have q16 := @HMeasure.slim_of_testable _ q15 qi4
      have q17 := @instModMassMeasure q3 G (HDist.unif q3)
      have q18 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q15) (fun (i_1 : NSA.Obj.El q3) => ravg fun (z : NSA.Obj.El (Trail (Clock.t c) J)) => S i (F (HEquiv.eval (walk p z (Clock.t c)) i))) q12
      have q43 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
      have q57 := fun (q19 : Probe) (q20 : NSA.Obj.El q19.obj → NSA.Obj.El q3) (q21 : Plot q20) => have q22 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Trail (Clock.t c) J) q19 :); have q24 := (plot_proof (fun
        (q23 : NSA.Obj.El q19.obj) => qi3) :); have q25 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q19) q22) (fun (q23 : NSA.Obj.El q19.obj) => qi3) q24 :); have q27 := (plot_proof (fun (q26 : NSA.Obj.El q19.obj) => q6) :);
        have q28 := (@Plot.app _ _ _ _ _ _ _ _ q25 (fun (q26 : NSA.Obj.El q19.obj) => q6) q27 :); have q30 := (plot_proof (fun (q29 : NSA.Obj.El q19.obj) => q8) :); have q31 := (@Plot.app _ _ _ _ _ _ _ _ q28 (fun
        (q29 : NSA.Obj.El q19.obj) => q8) q30 :); have q55 := (fun (q32 : Probe) (q33 : NSA.Obj.El (Arr q32.obj q19.obj)) (q34 : NSA.Obj.El q32.obj → NSA.Obj.El (Trail (Clock.t c) J)) (q35 : Plot q34) => have q36 := (Plot.app (lS q32)
        (@legal_auto _ _ _ (NSA.instAllLegalEl I) i q32) :); have q37 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 0 q32 :); have q38 := (Plot.app (@legal_ieval_const q32.obj q19.obj q33 q32) (plot_id q32) :); have q39 := (Plot.app
        (Plot.app (ly q32) q37) (Plot.app (Plot.asLegal q21 q32) q38) :); have q42 := (fun (q40 : NSA.Obj.El q32.obj) => @HEquiv.eval._proof_1 I I (walk p (q34 q40) (Clock.t c)) i :); have q44 := (@legal_auto _ _ _ q43 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) q32 :); have q47 := (fun (q45 : NSA.Obj.El q32.obj) =>
        @Path.route._proof_1 I (Hop J) (Clock.t c) (Path.stay p) (q34 q45) (Clock.t c) :); have q48 := (@legal_auto _ _ _ (@NSA.instAllLegalEl _) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ =>
        ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) (Net I (Hop J)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (Hop J)) (Clock.t c)) (Path.stay p)) q32 :); have q49 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.1.2 → ρ.1.1.2) q48 q35 :);
        have q50 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (Clock.t c) q32 :); have q51 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q47 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q49 q50) :); have q52 := (@Transfer.Prog.plot_push _ _
        (fun ρ => ρ.1.2 ≃ ρ.2) _ _ (fun i => walk p (q34 i) (Clock.t c)) q44 q51 :); have q53 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q52 (@legal_auto _ _ _ (NSA.instAllLegalEl I) i q32) :);
        have q54 := (@Plot.app _ _ _ _ _ _ _ _ q39 (fun i_1 => HEquiv.eval (walk p (q34 i_1) (Clock.t c)) i) (@Transfer.Prog.plot_read _ _ _ _ _ _ q42 q53) :); (Plot.app q36 q54 :) :); have q56 := (@plot_fun q19 (fun i => NSA.Obj.El (Trail
        (Clock.t c) J)) (fun i x => Scale.R G) (internalSpace Dyn) q11 (fun i => instLawElInternalSpaceDyn (Trail (Clock.t c) J)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 z => S i (Y 0 (q20 i_1) (HEquiv.eval (walk p z
        (Clock.t c)) i))) q55 :); (Plot.app q31 q56 :)
      have q58 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q11 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun (i_1 : NSA.Obj.El q3) => ravg fun (z : NSA.Obj.El (Trail
        (Clock.t c) J)) => S i (Y (OfNat.ofNat (nat_lit 0)) i_1 (HEquiv.eval (walk p z (Clock.t c)) i))) q57
      have q59 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q15) (fun (i_1 : NSA.Obj.El q3) => ravg fun (z : NSA.Obj.El (Trail (Clock.t c) J)) => S i (Y (OfNat.ofNat (nat_lit 0)) i_1 (HEquiv.eval
        (walk p z (Clock.t c)) i))) q58
      have q60 := @Grow.refl (Scale.R G) Scale.instFieldR Scale.instLinearOrderR (Clock.d c) 1
      have q61 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q16 q17 _ (@instSupportSupp q3 q15)
      have q62 := @Scale.instIsStrictOrderedRingR G
      have q63 := @instDisplayRElRexpectOfNat _ G _ q16
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostLEOfDisplay ravg false (Clock.d c)) _ _ _ _ q18 q59 q60 q0)); intro x; 
                      (suffices q0 : ∀ (i_1 : NSA.Obj.El (Trail (Clock.t c) J)), AlmostLE (Clock.d c) (S i (F (HEquiv.eval (walk p i_1 (Clock.t c)) i))) (S i (Y 0 x (HEquiv.eval (walk p i_1 (Clock.t c)) i))) from (by
                          set_option backward.isDefEq.respectTransparency false in
                          rename_i qi1 qi2 _ qi3 _
                          let q3 := Trail (Clock.t c) J
                          have q9 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
                          let q10 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I
                          let q14 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => ρ.1.2 → ρ.1.1.2 ≃ ρ.1.1.2) (Net I (Hop J)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ)
                            (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (Hop J)) (Clock.t c))
                            (Path.stay p)
                          have q21 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q5 := (Plot.app (lS q1) (@legal_auto _ _ _ (NSA.instAllLegalEl I) i q1) :); have q8 := (fun (q6 : NSA.Obj.El q1.obj) =>
                            @HEquiv.eval._proof_1 I I (walk p (q2 q6) (Clock.t c)) i :); have q13 := (fun (q11 : NSA.Obj.El q1.obj) => @Path.route._proof_1 I (Hop J) (Clock.t c) (Path.stay p) (q2 q11) (Clock.t c) :);
                            have q15 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.1.2 → ρ.1.1.2) (@legal_auto _ _ _ (@NSA.instAllLegalEl _) q14 q1) q4 :); have q16 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (Clock.t c) q1 :);
                            have q17 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q13 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q15 q16) :); have q18 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ (fun i => walk p (q2 i) (Clock.t c))
                            (@legal_auto _ _ _ q9 q10 q1) q17 :); have q19 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q18 (@legal_auto _ _ _ (NSA.instAllLegalEl I) i q1) :); have q20 := (@Plot.app _ _ _ _ _ _ _ _ (lF q1) (fun i_1 =>
                            HEquiv.eval (walk p (q2 i_1) (Clock.t c)) i) (@Transfer.Prog.plot_read _ _ _ _ _ _ q8 q19) :); (Plot.app q5 q20 :)
                          have q22 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => S i
                            (F (HEquiv.eval (walk p i_1 (Clock.t c)) i))) q21
                          have q23 := @instHFiniteProdObj _ _ (@instHFiniteOfTestable _ qi1) (@instHFiniteFixedOfFinite _ Bool.instFinite)
                          have q24 := @instHFiniteArr _ _ (instHFiniteHFin (Clock.t c)) q23
                          have q25 := @instNonemptyHy _ (@instNonemptyOfInhabited Bool instInhabitedBool)
                          have q26 := @instNonemptyElArr (HFin (Clock.t c)) _ (@instNonemptyElProdObj _ _ qi2 q25)
                          let q27 := HDist.measure (HDist.unif q3)
                          have q28 := @HMeasure.slim_of_testable _ q27 qi3
                          have q29 := @instModMassMeasure q3 G (HDist.unif q3)
                          have q30 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q27) (fun i_1 => S i (F (HEquiv.eval (walk p i_1 (Clock.t c)) i))) q22
                          have q50 := fun (q31 : Probe) (q32 : NSA.Obj.El q31.obj → NSA.Obj.El q3) (q33 : Plot q32) => have q34 := (Plot.app (lS q31) (@legal_auto _ _ _ (NSA.instAllLegalEl I) i q31) :); have q35 := (@legal_auto _ _ _
                            (NSA.instAllLegalEl (fixed ℕ)) 0 q31 :); have q36 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Deck (Clock.t c) J)) x q31 :); have q39 := (fun (q37 : NSA.Obj.El q31.obj) => @HEquiv.eval._proof_1 I I (walk p
                            (q32 q37) (Clock.t c)) i :); have q42 := (fun (q40 : NSA.Obj.El q31.obj) => @Path.route._proof_1 I (Hop J) (Clock.t c) (Path.stay p) (q32 q40) (Clock.t c) :); have q43 := (@legal_auto _ _ _
                            (@NSA.instAllLegalEl _) q14 q31 :); have q44 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.1.2 → ρ.1.1.2) q43 q33 :); have q45 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (Clock.t c) q31 :);
                            have q46 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q42 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q44 q45) :); have q47 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ (fun i => walk p (q32 i)
                            (Clock.t c)) (@legal_auto _ _ _ q9 q10 q31) q46 :); have q48 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q47 (@legal_auto _ _ _ (NSA.instAllLegalEl I) i q31) :); have q49 := (@Plot.app _ _ _ _ _ _ _ _
                            (Plot.app (Plot.app (ly q31) q35) q36) (fun i_1 => HEquiv.eval (walk p (q32 i_1) (Clock.t c)) i) (@Transfer.Prog.plot_read _ _ _ _ _ _ q39 q48) :); (Plot.app q34 q49 :)
                          have q51 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => S i
                            (Y 0 x (HEquiv.eval (walk p i_1 (Clock.t c)) i))) q50
                          have q52 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q27) (fun i_1 => S i (Y 0 x (HEquiv.eval (walk p i_1 (Clock.t c)) i))) q51
                          have q53 := @Grow.refl (Scale.R G) Scale.instFieldR Scale.instLinearOrderR (Clock.d c) 1
                          have q54 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q28 q29 _ (@instSupportSupp q3 q27)
                          have q55 := @Scale.instIsStrictOrderedRingR G
                          have q56 := @instDisplayRElRexpectOfNat _ G _ q28
                          exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostLEOfDisplay ravg false (Clock.d c)) _ _ _ _ q30 q52 q53 q0)); intro z
  let j := walk p z c.t i
  change S i (F j) ≤ₐ[c.d] S i (Y 0 x j)
  have k := lip i (F j) (Y 0 x j)
  rw [Flag.d_comm] at k
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _ _ _
   let q2 := Y 0 x j
   have q4 := @Scale.instIsStrictOrderedRingR G
   let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
   let q6 := Flag.d q2 (F j) ^ 2
   let q8 := S i (F j) - S i q2
   let q9 := max q8 0
   let q10 := Tropic.Step.zero q5
   let q11 := Tropic.Op.sub q5 q9 q10
   let q12 := L * Flag.d q2 (F j)
   let q13 := Tropic.Step.one q5
   let q14 := Tropic.Op.sub q5 q8 q12
   let q15 : (Tropic.Basis q5) := { base := 29, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q13) (Tropic.fork q5 2 (fun h => q9) (Tropic.fork q5 3 (fun h => L) fun h => Arena.Pt.d (Flag.finePt q2)
                                      (Flag.finePt (F j))))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q12) (Tropic.fork q5 6 (fun h => q11) fun h => Tropic.Op.sub q5 q9 q8)) (Tropic.fork q5 8 (fun h => q8) (Tropic.fork q5 9 (fun h =>
     q10) fun h => q14))) }
   have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q15 6 q11 29 rfl rfl) _ _ (Tropic.spot_intro q5 q15 9 q10 29 rfl rfl) _ _ (Tropic.spot_intro q5 q15 2 q9 29 rfl rfl) (Tropic.Op.subRow q5 q9 q10)
   have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q15 10 q14 29 rfl rfl) _ _ (Tropic.spot_intro q5 q15 5 q12 29 rfl rfl) _ _ (Tropic.spot_intro q5 q15 8 q8 29 rfl rfl) (Tropic.Op.subRow q5 q8 q12)
   have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ q17
   have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 7 _ 29 rfl rfl) q8 _ (@Tropic.spot_intro q5 _ 8 q8 29 rfl rfl) q9 _ (@Tropic.spot_intro q5 _ 2 q9 29 rfl rfl) (@Tropic.Op.subRow q5 q9 q8)) _ q18
   have q20 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) q10)
   have q21 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q5 q15 9 q10 29 rfl rfl) q20
   have q22 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q19) (Tropic.Pack.spot (Nat.pow 29 9)) q21
   let q25 := Tropic.Step.two q5
   let q27 := Scale.res G (hnatCast (Clock.q c))
   have q29 := @Iff.mp _ (¬Tropic.Cmp q5 q27 q13 q6) (@Iff.refl _) (@Cast.zero G kx C V I J _ c _ _ _ F Y m x j)
   have q31 := Tropic.Lin.ofGood _ _ false q9 false _ _ (Tropic.spot_intro q5 q15 9 q10 29 rfl rfl) rfl
   have q35 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot (Nat.pow 29 6)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 2)) 1))) 29 rfl rfl
   have q43 := @Iff.mp _ (Tropic.Good q5 true true q14) (Tropic.Op.leSub q5 q8 q12) k
   have q44 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q5 q15 10 q14 29 rfl rfl) q43
   have q57 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q15 1 q13 29 rfl rfl)
   have q58 := Tropic.Mag.ofUnit _ _ q27 _ (Tropic.Mag.negUnit _ _ _ q57)
   have q73 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 29 3)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 4)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))))) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 6)))) 2))))) 29 rfl rfl
   have q75 := fun (q1 : ¬AlmostLE (Clock.d c) (S i (F j)) (S i q2)) => have q28 := (fun (q26 : ¬Tropic.Cmp q5 q27 q13 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q26) :); have q30 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28)
     (Tropic.Step.cmp_z _ _ _ _ q29) :); have q37 := (fun (q24 : ¬Tropic.Cmp q5 q25 q9 q11) => have q32 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q15 6 q11 29 rfl rfl) q24 :); have q33 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 29 9)) q31 (Tropic.Pack.spot (Nat.pow 29 6)) q32 :); have q34 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q15 _ q9 _ (Tropic.Lin.rzNeg _ _ _ q16)) _ q33 :); (Tropic.Lin.finish q5 q15 false q9 false
     (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.spot_intro q5 q15 2 q9 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot (Nat.pow 29 6)))) q34 0 q35 q30 :) :); have q39 := (fun (q23 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q9 q8)) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q30 (Tropic.Op.maxComp q5 q8 q10 q23) :); have q40 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q39) :); have q41 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _
     (@Tropic.spot_intro q5 q15 7 _ 29 rfl rfl) q40 :); have q50 := (fun (q47 : Tropic.Good q5 true true q11) => have q48 := (Tropic.Step.sign_zero _ q11 (Tropic.Op.maxY q5 q8 q10) q47 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q37) q30 q48 :) :); have q52 := (fun (q7 : ¬Tropic.Promo q5 true q11 q12) => have q42 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q15 5 q12 29 rfl rfl) q7 :);
     have q45 := (Tropic.Lin.plus q5 q15 true q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))) q42 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))) q44 :); have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 29 7))) q41 _ q45 :); (Tropic.Lin.finish q5 q15 true q11 true (Tropic.Pack.spot (Nat.pow 29 6)) (@Tropic.spot_intro q5 _ 6 q11 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 5)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8)))))) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10)))))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q46) 0 (@Tropic.checked q5 q15 _ 29 rfl rfl) q50 :) :); have q53 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q52) :);
     have q54 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q30 :); have q56 := (fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.cmp_link _ q25 _ _ q53 q54 (@Tropic.Step.prod_right q5 L _ q12 rfl (@Iff.mp _ _
     (@Tropic.Step.pow_zero_link q5 _ q6 1 rfl) q3)) :); have q59 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q5 q15 q27 _ (@Tropic.Mag.ofMul q5 q15 L _ (@Tropic.spot_intro q5 q15 3 L 29 rfl rfl) _ _
     (@Tropic.spot_intro q5 q15 4 _ 29 rfl rfl) q12 _ (Tropic.spot_intro q5 q15 5 q12 29 rfl rfl) rfl (@Tropic.Step.cmp_link q5 q25 q11 q12 q53 q54))) 2 :); have q60 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q15 q27 _
     (@Tropic.Mag.weak q5 q15 q27 q27 q13 _ (Tropic.spot_intro q5 q15 1 q13 29 rfl rfl) q9 _ (Tropic.spot_intro q5 q15 2 q9 29 rfl rfl) (Classical.byContradiction q28) (Tropic.Step.cmp_z _ _ _ _ q29)
     (@Tropic.Mag.rootMark q5 q27)) 2) _ q59 :); have q63 := (fun (q61 : Tropic.Good q5 false false L) => Tropic.Step.cmp_link _ q25 _ _ q53 q54 (@Tropic.Step.prod_left q5 L _ q12 rfl q61) :); have q64 := (Tropic.Mag.weak q5 q15 q27 q27 L
     (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.spot_intro q5 q15 3 L 29 rfl rfl) q13 (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.spot_intro q5 q15 1 q13 29 rfl rfl) mod q63 (Tropic.Mag.rootMark q5 q27) :); have q67 := (fun
     (q65 : Tropic.Good q5 false false (Arena.Pt.d (Flag.finePt q2) (Flag.finePt (F j)))) => Tropic.Step.cmp_link _ q25 _ _ q53 q54 (@Tropic.Step.prod_right q5 L _ q12 rfl q65) :); have q68 := (Tropic.Mag.ofPow _ _ _ _
     (@Tropic.spot_intro q5 q15 4 _ 29 rfl rfl) _ _ (Tropic.spot_intro q5 q15 0 q6 29 rfl rfl) _ rfl q67 :); have q69 := (Tropic.Mag.ofUnit _ _ q27 _ (Tropic.Mag.negUnit _ _ _ q68) :); have q70 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.times _ _ _ _ q64 2) _ q69 :); have q71 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q15 q27 _ (@Tropic.Mag.weak q5 q15 q27 q25 q9 _ (Tropic.spot_intro q5 q15 2 q9 29 rfl rfl) q11 _
     (Tropic.spot_intro q5 q15 6 q11 29 rfl rfl) (Classical.byContradiction q37) q30 (@Tropic.Mag.twoMark q5 q27)) 2) _ (@Tropic.Mag.times q5 q15 q27 _ (@Tropic.Mag.weak q5 q15 q27 q25 q11 _ (Tropic.spot_intro q5 q15 6 q11 29 rfl rfl) q12 _
     (Tropic.spot_intro q5 q15 5 q12 29 rfl rfl) q53 q54 (@Tropic.Mag.twoMark q5 q27)) 2) :); have q72 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q58 _ q60) _ (Tropic.Mag.plus _ _ _ _ q70 _ q71) :);
     have q74 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q6 29 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q13 29 rfl rfl) q29 q56 _ q72 q73 :); (Tropic.Mag.finish _ _ q74 :)
   exact Classical.byContradiction q75)

end OAI.NumberTheory.EllipticRank.SAM
