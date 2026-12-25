-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Current.Charge

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Kayak
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current

variable {I : NSA.Obj.{0}} [Testable I] [Nonempty I] {x y z w : I → V.Flag}

def d2 (x y : I → V.Flag) := ravg fun i => e (x i) (y i)
theorem legal_d2 : Legal (@d2 G κ C) := by unfold d2; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => plot_fun fun J_5 r_4 x_5 a =>
                                             Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_5) (Plot.app (Plot.asLegal ‹Plot x_1› J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app
                                             (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (plot_proof fun i => x_2 (ieval r_2 (ieval r_3 (ieval r_4 i))))) (plot_proof fun i => instHFiniteOfTestable))
                                             (plot_proof fun i => x_3 (ieval r_3 (ieval r_4 i)))) (plot_fun fun J_6 r_5 x_6 a => Plot.app (Plot.app (Plot.app (legal_e J_6) (Plot.app (Plot.asLegal ‹Plot x› J_6) (Plot.app
  (legal_ieval_const r J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))))))
  (Plot.app (Plot.app (Plot.asLegal ‹Plot x_4› J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))) ‹Plot x_6›)) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_5› J_6) (Plot.app
  (legal_ieval_const r_5 J_6) (plot_id J_6))) ‹Plot x_6›))

@[simp] theorem d2_self : d2 x x = 0 := by simp [d2]
theorem d2_sym (x y : I → V.Flag) : d2 x y = d2 y x := by
  unfold d2; congr 1; funext; rw [e_comm]

theorem d2_nn (lx : Legal x) (ly : Legal y) : 0 ≤ d2 x y := by
  unfold d2; (suffices q0 : ∀ (i : NSA.Obj.El I), 0 ≤ e (x i) (y i) from (by
                 set_option backward.isDefEq.respectTransparency false in
                 rename_i qi1 qi2
                 have q1 := @instHFiniteOfTestable _ qi1
                 have q2 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif I)) qi1
                 have q3 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q2) 0 rfl
                 have q9 := fun (q4 : Probe) (q5 : NSA.Obj.El q4.obj → NSA.Obj.El I) (q6 : Plot q5) => have q7 := (Plot.app (@legal_e G κ C q4) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q4) :);
                   (Plot.app (Plot.app q7 (Plot.app (lx q4) q6)) (Plot.app (ly q4) q6) :)
                 have q10 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (x i) (y i)) q9
                 have q11 := @instModMassMeasure I G (HDist.unif I)
                 have q12 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval (HDist.measure (HDist.unif I))) (fun i => e (x i) (y i)) q10
                 have q13 := @instSupportSupp I (HDist.measure (HDist.unif I))
                 have q14 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q2 q11 _ q13
                 have q15 := @Scale.instIsStrictOrderedRingR G
                 exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q3 q12 True.intro q0)); intro; exact e_nonneg ..

theorem via (x y z : I → V.Flag)
    (lx : Legal x) (ly : Legal y) (lz : Legal z) :
    d2 x z ≤ 2*d2 x y + 2*d2 y z := by unfold d2; (suffices q0 : ∀ (i : NSA.Obj.El I), e (x i) (z i) ≤ 2 * e (x i) (y i) + 2 * e (y i) (z i) from (by
                                                      set_option backward.isDefEq.respectTransparency false in
                                                      rename_i qi1 qi2
                                                      have q6 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q4 := (Plot.app (@legal_e G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :);
                                                        (Plot.app (Plot.app q4 (Plot.app (lx q1) q3)) (Plot.app (lz q1) q3) :)
                                                      let q7 : (Space.{1}) := Space.witness (internalSpace Dyn)
                                                      have q8 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) q7 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (x i)
                                                        (z i)) q6
                                                      have q9 := @instHFiniteOfTestable _ qi1
                                                      let q10 := HDist.measure (HDist.unif I)
                                                      have q11 := @HMeasure.slim_of_testable _ q10 qi1
                                                      have q12 := @instModMassMeasure I G (HDist.unif I)
                                                      have q13 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q10) (fun i => e (x i) (z i)) q8
                                                      have q19 := fun (q14 : Probe) (q15 : NSA.Obj.El q14.obj → NSA.Obj.El I) (q16 : Plot q15) => have q17 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q14 :); have q18 := (Plot.app
                                                        (Plot.app (@legal_e G κ C q14) q17) (Plot.app (lx q14) q16) :); (Plot.app q18 (Plot.app (ly q14) q16) :)
                                                      have q20 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) q7 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (x i)
                                                        (y i)) q19
                                                      have q21 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q10) (fun i => e (x i) (y i)) q20
                                                      have q22 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                      have q28 := fun (q23 : Probe) (q24 : NSA.Obj.El q23.obj → NSA.Obj.El I) (q25 : Plot q24) => have q26 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q23 :); have q27 := (Plot.app
                                                        (Plot.app (@legal_e G κ C q23) q26) (Plot.app (ly q23) q25) :); (Plot.app q27 (Plot.app (lz q23) q25) :)
                                                      have q29 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) q7 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (y i)
                                                        (z i)) q28
                                                      have q30 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q10) (fun i => e (y i) (z i)) q29
                                                      have q31 := Sums.add _ (Sums.mul_left _ 2 q21) (Sums.mul_left _ 2 q30)
                                                      have q32 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q11 q12 _ (@instSupportSupp I q10)
                                                      have q33 := @Scale.instIsStrictOrderedRingR G
                                                      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q13 q31 True.intro q0)); intro; exact e_via ..

theorem compose (x y : I → V.Flag) (p : HPerm I)
    (lx : Legal x) (ly : Legal y) :
    d2 (fun i => x (p i)) (fun i => y (p i)) = d2 x y :=
  ravg_equiv (hf := by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (legal_e J) (legal_auto V J)) (Plot.app (lx J) ‹Plot x_1›)) (Plot.app (ly J) ‹Plot x_1›)) p (fun i => e (x i) (y i))

theorem cost_via (x y : I → V.Flag) (p : HPerm I)
    (lx : Legal x) (ly : Legal y) :
    cost x p ≤ 4*cost y p + 6*d2 x y := by
  change d2 x (fun i => x (p i)) ≤ 4*d2 y (fun i => y (p i)) + _
  have e := via (lx := by exact fun I => ly I) (ly := by exact fun I_1 => plot_fun fun J r x a => Plot.app (ly J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2)
    (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I I)
    (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) p) J) ‹Plot x›)))
    (lz := by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (lx J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
    (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) p) J) ‹Plot x_1›))) y (fun i => y (p i)) (fun i => x (p i))
  rw [compose (lx := by exact fun I => ly I) (ly := by exact fun I => lx I) y x p,d2_sym y x] at e
  linarith only [via (lx := by exact fun I => lx I) (ly := by exact fun I => ly I) (lz := by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (lx J) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto
    (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty I) I) p) J) ‹Plot x_1›))) x y (fun i => x (p i)),e]

private theorem young {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {t a b p q : K} (ht : 0 < t) (l : a-b ≤ p+q) (r : b-a ≤ p+q) :
    |a^2-b^2| ≤ (a^2+b^2)/t + t * (p^2+q^2) := by
  have h := sq_le_sq' (show -(p+q) ≤ a-b by linarith) l
  rw [abs_le]
  constructor <;> field_simp
  · linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg t),
      sq_nonneg (t*(a-b)+(a+b)), sq_nonneg (a-b),sq_nonneg (t*(p-q))]
  · linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg t),
      sq_nonneg (t*(a-b)-(a+b)), sq_nonneg (a-b),sq_nonneg (t*(p-q))]

theorem via_soft {t : G.R} (ht : 0 < t) (x y z w : I → V.Flag)
    (lx : Legal x) (ly : Legal y)
    (lz : Legal z) (lw : Legal w) :
    |d2 x y - d2 z w| ≤ (d2 x y + d2 z w)/t + t * (d2 x z + d2 y w) := by
  have h i : |e (x i) (y i) - e (z i) (w i)| ≤ (e (x i) (y i) + e (z i) (w i))/t
      + t * (e (x i) (z i) + e (y i) (w i)) := by
    apply young ht
    · linarith only [(x i).d_triangle (z i) (y i),(z i).d_triangle (w i) (y i),(w i).d_comm (y i)]
    · linarith only [(z i).d_triangle (x i) (w i),(x i).d_triangle (y i) (w i),(z i).d_comm (x i)]
  unfold d2; rw [abs_le]; constructor
  · (suffices q0 : ∀ (i : NSA.Obj.El I), -((e (x i) (y i) + e (z i) (w i)) / t + t * (e (x i) (z i) + e (y i) (w i))) ≤ e (x i) (y i) - e (z i) (w i) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2
        let q4 : (Space.{1}) := internalSpace Dyn
        have q7 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q5 := (Plot.app (@legal_e G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :);
          (Plot.app (Plot.app q5 (Plot.app (lx q1) q3)) (Plot.app (ly q1) q3) :)
        let q8 := Space.witness q4
        have q9 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (x i) (y i)) q7
        have q10 := @instHFiniteOfTestable _ qi1
        let q11 := HDist.measure (HDist.unif I)
        have q12 := @HMeasure.slim_of_testable _ q11 qi1
        have q13 := @instModMassMeasure I G (HDist.unif I)
        have q14 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q11) (fun i => e (x i) (y i)) q9
        have q20 := fun (q15 : Probe) (q16 : NSA.Obj.El q15.obj → NSA.Obj.El I) (q17 : Plot q16) => have q18 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q15 :); have q19 := (Plot.app (Plot.app (@legal_e G κ C q15) q18) (Plot.app
          (lz q15) q17) :); (Plot.app q19 (Plot.app (lw q15) q17) :)
        have q21 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (z i) (w i)) q20
        have q22 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q11) (fun i => e (z i) (w i)) q21
        have q28 := fun (q23 : Probe) (q24 : NSA.Obj.El q23.obj → NSA.Obj.El I) (q25 : Plot q24) => have q26 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q23 :); have q27 := (Plot.app (Plot.app (@legal_e G κ C q23) q26) (Plot.app
          (lx q23) q25) :); (Plot.app q27 (Plot.app (lz q23) q25) :)
        have q29 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (x i) (z i)) q28
        have q30 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q11) (fun i => e (x i) (z i)) q29
        have q36 := fun (q31 : Probe) (q32 : NSA.Obj.El q31.obj → NSA.Obj.El I) (q33 : Plot q32) => have q34 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q31 :); have q35 := (Plot.app (Plot.app (@legal_e G κ C q31) q34) (Plot.app
          (ly q31) q33) :); (Plot.app q35 (Plot.app (lw q31) q33) :)
        have q37 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (y i) (w i)) q36
        have q38 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q11) (fun i => e (y i) (w i)) q37
        have q39 := Sums.add _ (Sums.div _ t (Sums.add _ q14 q22)) (Sums.mul_left _ t (Sums.add _ q30 q38))
        have q40 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q12 q13 _ (@instSupportSupp I q11)
        have q41 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ (Sums.neg _ q39) (Sums.sub _ q14 q22) True.intro q0)); intro i; exact (abs_le.mp (h i)).1
  · (suffices q0 : ∀ (i : NSA.Obj.El I), e (x i) (y i) - e (z i) (w i) ≤ (e (x i) (y i) + e (z i) (w i)) / t + t * (e (x i) (z i) + e (y i) (w i)) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2
        let q4 : (Space.{1}) := internalSpace Dyn
        have q7 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q5 := (Plot.app (@legal_e G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :);
          (Plot.app (Plot.app q5 (Plot.app (lx q1) q3)) (Plot.app (ly q1) q3) :)
        let q8 := Space.witness q4
        have q9 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (x i) (y i)) q7
        have q10 := @instHFiniteOfTestable _ qi1
        let q11 := HDist.measure (HDist.unif I)
        have q12 := @HMeasure.slim_of_testable _ q11 qi1
        have q13 := @instModMassMeasure I G (HDist.unif I)
        have q14 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q11) (fun i => e (x i) (y i)) q9
        have q20 := fun (q15 : Probe) (q16 : NSA.Obj.El q15.obj → NSA.Obj.El I) (q17 : Plot q16) => have q18 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q15 :); have q19 := (Plot.app (Plot.app (@legal_e G κ C q15) q18) (Plot.app
          (lz q15) q17) :); (Plot.app q19 (Plot.app (lw q15) q17) :)
        have q21 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (z i) (w i)) q20
        have q22 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q11) (fun i => e (z i) (w i)) q21
        have q28 := fun (q23 : Probe) (q24 : NSA.Obj.El q23.obj → NSA.Obj.El I) (q25 : Plot q24) => have q26 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q23 :); have q27 := (Plot.app (Plot.app (@legal_e G κ C q23) q26) (Plot.app
          (lx q23) q25) :); (Plot.app q27 (Plot.app (lz q23) q25) :)
        have q29 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (x i) (z i)) q28
        have q30 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q11) (fun i => e (x i) (z i)) q29
        have q36 := fun (q31 : Probe) (q32 : NSA.Obj.El q31.obj → NSA.Obj.El I) (q33 : Plot q32) => have q34 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q31 :); have q35 := (Plot.app (Plot.app (@legal_e G κ C q31) q34) (Plot.app
          (ly q31) q33) :); (Plot.app q35 (Plot.app (lw q31) q33) :)
        have q37 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (y i) (w i)) q36
        have q38 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q11) (fun i => e (y i) (w i)) q37
        have q39 := Sums.add _ (@Sums.div _ _ _ _ _ t _ _ (@Sums.add _ _ _ _ _ _ _ _ _ q14 q22)) (Sums.mul_left _ t (Sums.add _ q30 q38))
        have q40 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q12 q13 _ (@instSupportSupp I q11)
        have q41 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ (Sums.sub _ q14 q22) q39 True.intro q0)); intro i; exact (abs_le.mp (h i)).2

def gap (x y z w : I → V.Flag) :=
  d2 x y + d2 y z + d2 z w + d2 w x - d2 x z - d2 y w

theorem legal_gap : Legal (@gap G κ C) := by unfold gap; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => plot_fun
                                               fun J_5 r_4 x_5 a => plot_fun fun J_6 r_5 x_6 a => plot_fun fun J_7 r_6 x_7 a => Plot.app (Plot.app (Scale.legal_sub J_7) (Plot.app (Plot.app (Scale.legal_sub J_7) (Plot.app (Plot.app
  (Scale.legal_add J_7) (Plot.app (Plot.app (Scale.legal_add J_7) (Plot.app (Plot.app (Scale.legal_add J_7) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_d2 J_7) (Plot.app (Plot.asLegal ‹Plot x› J_7) (Plot.app
  (legal_ieval_const r J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app
  (legal_ieval_const r_6 J_7) (plot_id J_7)))))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app
  (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))))) (plot_proof fun i => x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 i))))))) (plot_proof fun i =>
  x_3 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 i)))))) (Plot.app (Plot.asLegal ‹Plot x_4› J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))) (Plot.app
  (Plot.asLegal ‹Plot x_5› J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_d2 J_7) (Plot.app (Plot.asLegal ‹Plot x› J_7)
  (Plot.app (legal_ieval_const r J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app
  (legal_ieval_const r_6 J_7) (plot_id J_7)))))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app
  (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))))) (plot_proof fun i => x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 i))))))) (plot_proof fun i =>
  x_3 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 i)))))) (Plot.app (Plot.asLegal ‹Plot x_5› J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))) (Plot.app (Plot.asLegal ‹Plot x_6› J_7)
  (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_d2 J_7) (Plot.app (Plot.asLegal ‹Plot x› J_7) (Plot.app (legal_ieval_const r J_7) (Plot.app
  (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7)
                                                        (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7)
                                                          (plot_id J_7)))))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))))) (plot_proof fun i => x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 i))))))) (plot_proof fun i => x_3 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 i)))))) (Plot.app (Plot.asLegal ‹Plot x_6› J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))) ‹Plot x_7›))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_d2 J_7) (Plot.app (Plot.asLegal ‹Plot x› J_7) (Plot.app (legal_ieval_const r J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))))) (plot_proof fun i => x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 i))))))) (plot_proof fun i => x_3 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 i)))))) ‹Plot x_7›) (Plot.app (Plot.asLegal ‹Plot x_4› J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_d2 J_7) (Plot.app (Plot.asLegal ‹Plot x› J_7) (Plot.app (legal_ieval_const r J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))))) (plot_proof fun i => x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 i))))))) (plot_proof fun i => x_3 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 i)))))) (Plot.app (Plot.asLegal ‹Plot x_4› J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))) (Plot.app (Plot.asLegal ‹Plot x_6› J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))) (Plot.app (Plot.app (Plot.app
  (Plot.app (Plot.app (Plot.app (legal_d2 J_7) (Plot.app (Plot.asLegal ‹Plot x› J_7) (Plot.app (legal_ieval_const r J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7)
     (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app
     (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))))) (plot_proof fun i => x_2
    (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 i))))))) (plot_proof fun i => x_3 (ieval r_3 (ieval r_4 (ieval r_5
    (ieval r_6 i)))))) (Plot.app (Plot.asLegal ‹Plot x_5› J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))) ‹Plot x_7›)

theorem gap_nn (lx : Legal x) (ly : Legal y)
    (lz : Legal z) (lw : Legal w) : 0 ≤ gap x y z w := by
  unfold gap d2; (suffices q0 : ∀ (i : NSA.Obj.El I), 0 ≤ e (x i) (y i) + e (y i) (z i) + e (z i) (w i) + e (w i) (x i) - e (x i) (z i) - e (y i) (w i) from (by
                     set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1 qi2
                     have q1 := @instHFiniteOfTestable _ qi1
                     let q2 := HDist.measure (HDist.unif I)
                     have q3 := @instDisplayRElRexpectOfNat _ G _ (@HMeasure.slim_of_testable _ q2 qi1)
                     let q7 : (Space.{1}) := internalSpace Dyn
                     have q10 := fun (q4 : Probe) (q5 : NSA.Obj.El q4.obj → NSA.Obj.El I) (q6 : Plot q5) => have q8 := (Plot.app (@legal_e G κ C q4) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q4) :);
                       (Plot.app (Plot.app q8 (Plot.app (lx q4) q6)) (Plot.app (ly q4) q6) :)
                     let q11 := Space.witness q7
                     have q12 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q7 q11 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (x i) (y i)) q10
                     have q13 := @HMeasure.slim_of_testable _ q2 qi1
                     have q14 := @instModMassMeasure I G (HDist.unif I)
                     have q15 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q2) (fun i => e (x i) (y i)) q12
                     have q21 := fun (q16 : Probe) (q17 : NSA.Obj.El q16.obj → NSA.Obj.El I) (q18 : Plot q17) => have q19 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q16 :); have q20 := (Plot.app (Plot.app (@legal_e G κ C q16) q19)
                       (Plot.app (ly q16) q18) :); (Plot.app q20 (Plot.app (lz q16) q18) :)
                     have q22 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q7 q11 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (y i) (z i)) q21
                     have q23 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q2) (fun i => e (y i) (z i)) q22
                     have q29 := fun (q24 : Probe) (q25 : NSA.Obj.El q24.obj → NSA.Obj.El I) (q26 : Plot q25) => have q27 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q24 :); have q28 := (Plot.app (Plot.app (@legal_e G κ C q24) q27)
                       (Plot.app (lz q24) q26) :); (Plot.app q28 (Plot.app (lw q24) q26) :)
                     have q30 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q7 q11 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (z i) (w i)) q29
                     have q31 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q2) (fun i => e (z i) (w i)) q30
                     have q37 := fun (q32 : Probe) (q33 : NSA.Obj.El q32.obj → NSA.Obj.El I) (q34 : Plot q33) => have q35 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q32 :); have q36 := (Plot.app (Plot.app (@legal_e G κ C q32) q35)
                       (Plot.app (lw q32) q34) :); (Plot.app q36 (Plot.app (lx q32) q34) :)
                     have q38 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q7 q11 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (w i) (x i)) q37
                     have q39 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q2) (fun i => e (w i) (x i)) q38
                     have q40 := Sums.add _ (Sums.add _ (Sums.add _ q15 q23) q31) q39
                     have q46 := fun (q41 : Probe) (q42 : NSA.Obj.El q41.obj → NSA.Obj.El I) (q43 : Plot q42) => have q44 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q41 :); have q45 := (Plot.app (Plot.app (@legal_e G κ C q41) q44)
                       (Plot.app (lx q41) q43) :); (Plot.app q45 (Plot.app (lz q41) q43) :)
                     have q47 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q7 q11 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (x i) (z i)) q46
                     have q48 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q2) (fun i => e (x i) (z i)) q47
                     have q54 := fun (q49 : Probe) (q50 : NSA.Obj.El q49.obj → NSA.Obj.El I) (q51 : Plot q50) => have q52 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q49 :); have q53 := (Plot.app (Plot.app (@legal_e G κ C q49) q52)
                       (Plot.app (ly q49) q51) :); (Plot.app q53 (Plot.app (lw q49) q51) :)
                     have q55 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q7 q11 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (y i) (w i)) q54
                     have q56 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q2) (fun i => e (y i) (w i)) q55
                     have q57 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q13 q14 _ (@instSupportSupp I q2)
                     have q58 := @Scale.instIsStrictOrderedRingR G
                     exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ (@Display.probability _ _ _ _ _ _ q3 0 rfl) (Sums.sub _ (Sums.sub _ q40 q48) q56) True.intro q0)); intro; exact Flag.quadGap_nonneg ..

theorem gap_step (dim : V.dim = 1) {ε : G.R} {a b : I → V.Flag}
    (ha : ∀ i, (a i).Within 0 1) (hb : ∀ i, (b i).Within 0 1)
    (ma : ∀ i, (a i).d ((x i).mid (w i)) ≤ ε)
    (mb : ∀ i, (b i).d ((y i).mid (z i)) ≤ ε)
    (la : Legal a) (lb : Legal b)
    (lx : Legal x) (ly : Legal y)
    (lz : Legal z) (lw : Legal w) :
    d2 a b ≤ (d2 x y + d2 w z)/2 - gap x y z w/4 + 4*ε := by
  unfold gap d2
  (suffices q0 : ∀ (i : NSA.Obj.El I), e (a i) (b i) ≤ (e (x i) (y i) + e (w i) (z i)) / 2 - (e (x i) (y i) + e (y i) (z i) + e (z i) (w i) + e (w i) (x i) - e (x i) (z i) - e (y i) (w i)) / 4 + 4 * ε from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2
      let q4 : (Space.{1}) := internalSpace Dyn
      have q7 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q5 := (Plot.app (@legal_e G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :);
        (Plot.app (Plot.app q5 (Plot.app (la q1) q3)) (Plot.app (lb q1) q3) :)
      let q8 := Space.witness q4
      have q9 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (a i) (b i)) q7
      have q10 := @instHFiniteOfTestable _ qi1
      let q11 := HDist.measure (HDist.unif I)
      have q12 := @HMeasure.slim_of_testable _ q11 qi1
      have q13 := @instModMassMeasure I G (HDist.unif I)
      have q14 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q11) (fun i => e (a i) (b i)) q9
      have q20 := fun (q15 : Probe) (q16 : NSA.Obj.El q15.obj → NSA.Obj.El I) (q17 : Plot q16) => have q18 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q15 :); have q19 := (Plot.app (Plot.app (@legal_e G κ C q15) q18) (Plot.app
        (lx q15) q17) :); (Plot.app q19 (Plot.app (ly q15) q17) :)
      have q21 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (x i) (y i)) q20
      have q22 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q11) (fun i => e (x i) (y i)) q21
      have q28 := fun (q23 : Probe) (q24 : NSA.Obj.El q23.obj → NSA.Obj.El I) (q25 : Plot q24) => have q26 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q23 :); have q27 := (Plot.app (Plot.app (@legal_e G κ C q23) q26) (Plot.app
        (lw q23) q25) :); (Plot.app q27 (Plot.app (lz q23) q25) :)
      have q29 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (w i) (z i)) q28
      have q30 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q11) (fun i => e (w i) (z i)) q29
      have q31 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q37 := fun (q32 : Probe) (q33 : NSA.Obj.El q32.obj → NSA.Obj.El I) (q34 : Plot q33) => have q35 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q32 :); have q36 := (Plot.app (Plot.app (@legal_e G κ C q32) q35) (Plot.app
        (ly q32) q34) :); (Plot.app q36 (Plot.app (lz q32) q34) :)
      have q38 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (y i) (z i)) q37
      have q39 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q11) (fun i => e (y i) (z i)) q38
      have q45 := fun (q40 : Probe) (q41 : NSA.Obj.El q40.obj → NSA.Obj.El I) (q42 : Plot q41) => have q43 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q40 :); have q44 := (Plot.app (Plot.app (@legal_e G κ C q40) q43) (Plot.app
        (lz q40) q42) :); (Plot.app q44 (Plot.app (lw q40) q42) :)
      have q46 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (z i) (w i)) q45
      have q47 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q11) (fun i => e (z i) (w i)) q46
      have q53 := fun (q48 : Probe) (q49 : NSA.Obj.El q48.obj → NSA.Obj.El I) (q50 : Plot q49) => have q51 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q48 :); have q52 := (Plot.app (Plot.app (@legal_e G κ C q48) q51) (Plot.app
        (lw q48) q50) :); (Plot.app q52 (Plot.app (lx q48) q50) :)
      have q54 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (w i) (x i)) q53
      have q55 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q11) (fun i => e (w i) (x i)) q54
      have q56 := Sums.add _ (Sums.add _ (Sums.add _ q22 q39) q47) q55
      have q62 := fun (q57 : Probe) (q58 : NSA.Obj.El q57.obj → NSA.Obj.El I) (q59 : Plot q58) => have q60 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q57 :); have q61 := (Plot.app (Plot.app (@legal_e G κ C q57) q60) (Plot.app
        (lx q57) q59) :); (Plot.app q61 (Plot.app (lz q57) q59) :)
      have q63 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (x i) (z i)) q62
      have q64 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q11) (fun i => e (x i) (z i)) q63
      have q70 := fun (q65 : Probe) (q66 : NSA.Obj.El q65.obj → NSA.Obj.El I) (q67 : Plot q66) => have q68 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q65 :); have q69 := (Plot.app (Plot.app (@legal_e G κ C q65) q68) (Plot.app
        (ly q65) q67) :); (Plot.app q69 (Plot.app (lw q65) q67) :)
      have q71 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q8 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (y i) (w i)) q70
      have q72 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q11) (fun i => e (y i) (w i)) q71
      have q73 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
      have q74 := Sums.div _ 4 (Sums.sub _ (Sums.sub _ q56 q64) q72)
      have q75 := Sums.sub _ (Sums.div _ 2 (Sums.add _ q22 q30)) q74
      have q76 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q12) (4 * ε) rfl
      have q77 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q12 q13 _ (@instSupportSupp I q11)
      have q78 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q14 (Sums.add _ q75 q76) True.intro q0)); intro i
  have k := perturb dim (ha i) (hb i) (add_le_add (ma i) (mb i))
  have m := (x i).d_mid_quad (y i) (w i) (z i)
  unfold Flag.quadGap at m
  rw [(z i).d_comm (x i)] at m
  unfold e at *
  rw [(z i).d_comm (w i),(w i).d_comm (x i)]
  linarith only [k,m]
