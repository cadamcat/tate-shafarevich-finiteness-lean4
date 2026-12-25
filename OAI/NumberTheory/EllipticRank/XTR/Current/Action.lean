-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Current.Energy
public import OAI.NumberTheory.RankCircuits.NSA.IPredSum

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Current
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM

variable {I : NSA.Obj.{0}} [Nonempty I] [Testable I] {X : I → V.Flag} (lx : Legal X)

@[simp] theorem cost_one : cost X 1 = 0 := by simp [cost]

include lx

theorem cost_nonneg (g : HPerm I) : 0 ≤ cost X g := by
  unfold cost; (suffices q0 : ∀ (i : NSA.Obj.El I), 0 ≤ e (X i) (X (HEquiv.eval g i)) from (by
                   set_option backward.isDefEq.respectTransparency false in
                   rename_i qi1 qi2
                   have q1 := @instHFiniteOfTestable _ qi2
                   have q2 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif I)) qi2
                   have q3 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q2) 0 rfl
                   have q10 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))
                   have q14 := fun (q4 : Probe) (q5 : NSA.Obj.El q4.obj → NSA.Obj.El I) (q6 : Plot q5) => have q7 := (Plot.app (@legal_e G κ C q4) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q4) :); have q9 := (fun
                     (q8 : NSA.Obj.El q4.obj) => @HEquiv.eval._proof_1 I I g (q5 q8) :); have q11 := (@legal_auto _ _ _ q10 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I I) (Transfer.Prog.push
                     ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) g) q4 :); have q12 := (Transfer.Prog.plot_push _
                     (fun ρ => ρ.1.1.2) q11 q6 :); have q13 := (@Plot.app _ _ _ _ _ _ _ _ (lx q4) (fun i => HEquiv.eval g (q5 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q9 q12) :); (Plot.app (Plot.app q7 (Plot.app (lx q4) q6)) q13 :)
                   have q15 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (X i) (X
                     (HEquiv.eval g i))) q14
                   have q16 := @instModMassMeasure I G (HDist.unif I)
                   have q17 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval (HDist.measure (HDist.unif I))) (fun i => e (X i) (X (HEquiv.eval g i))) q15
                   have q18 := @instSupportSupp I (HDist.measure (HDist.unif I))
                   have q19 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q2 q16 _ q18
                   have q20 := @Scale.instIsStrictOrderedRingR G
                   exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q3 q17 True.intro q0)); intro; exact e_nonneg ..

theorem cost_inv (g : HPerm I) : cost X g⁻¹ = cost X g := by
  unfold cost; conv_lhs => rw [← ravg_equiv (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_e J) (legal_auto V J)) (Plot.app (lx J) ‹Plot x›)) (Plot.app (lx J) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto
    (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty I) I) g⁻¹) J) ‹Plot x›)))) g _]
  (suffices q0 : ∀ (i : NSA.Obj.El I), e (X (HEquiv.eval g i)) (X (HEquiv.eval g⁻¹ (HEquiv.eval g i))) = e (X i) (X (HEquiv.eval g i)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2
      have q7 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))
      let q8 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I
      let q9 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I I) q8 g
      have q18 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q4 := (Plot.app (@legal_e G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q6 := (fun (q5 : NSA.Obj.El q1.obj) =>
        @HEquiv.eval._proof_1 I I g (q2 q5) :); have q10 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) (@legal_auto _ _ _ q7 q9 q1) q3 :); have q11 := (@Plot.app _ _ _ _ _ _ _ _ (lx q1) (fun i => HEquiv.eval g (q2 i))
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q6 q10) :); have q14 := (fun (q12 : NSA.Obj.El q1.obj) => @HEquiv.eval._proof_1 I I (g⁻¹) (HEquiv.eval g (q2 q12)) :); have q15 := (@legal_auto _ _ _ q7 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I I) q8 g⁻¹) q1 :); have q16 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.1.2) _ _ (fun i => HEquiv.eval g (q2 i)) q15
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q6 q10) :); have q17 := (@Plot.app _ _ _ _ _ _ _ _ (lx q1) (fun i => HEquiv.eval g⁻¹ (HEquiv.eval g (q2 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q14 q16) :); (Plot.app (Plot.app q4 q11) q17 :)
      have q19 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (X (HEquiv.eval g i)) (X
        (HEquiv.eval g⁻¹ (HEquiv.eval g i)))) q18
      have q20 := @instHFiniteOfTestable _ qi2
      let q21 := HDist.measure (HDist.unif I)
      have q22 := @HMeasure.slim_of_testable _ q21 qi2
      have q23 := @instModMassMeasure I G (HDist.unif I)
      have q24 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q21) (fun i => e (X (HEquiv.eval g i)) (X (HEquiv.eval g⁻¹ (HEquiv.eval g i)))) q19
      have q34 := fun (q25 : Probe) (q26 : NSA.Obj.El q25.obj → NSA.Obj.El I) (q27 : Plot q26) => have q28 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q25 :); have q29 := (Plot.app (Plot.app (@legal_e G κ C q25) q28) (Plot.app
        (lx q25) q27) :); have q31 := (fun (q30 : NSA.Obj.El q25.obj) => @HEquiv.eval._proof_1 I I g (q26 q30) :); have q32 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) (@legal_auto _ _ _ q7 q9 q25) q27 :);
        have q33 := (@Plot.app _ _ _ _ _ _ _ _ (lx q25) (fun i => HEquiv.eval g (q26 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q31 q32) :); (Plot.app q29 q33 :)
      have q35 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (X i) (X
        (HEquiv.eval g i))) q34
      have q36 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q21) (fun i => e (X i) (X (HEquiv.eval g i))) q35
      have q37 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q22 q23 _ (@instSupportSupp I q21)
      have q38 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ q24 q36 True.intro q0)); intro; simp; rw [e_comm]

theorem cost_comp (g h : HPerm I) :
    cost X (g*h) ≤ 2 * cost X g + 2 * cost X h := by
  rw [add_comm]
  unfold cost; conv_rhs => rhs; rw [← ravg_equiv (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_e J) (legal_auto V J)) (Plot.app (lx J) ‹Plot x›)) (Plot.app (lx J) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto
    (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty I) I) g) J) ‹Plot x›)))) h _]
  (suffices q0 : ∀ (i : NSA.Obj.El I), e (X i) (X (HEquiv.eval (g * h) i)) ≤ 2 * e (X i) (X (HEquiv.eval h i)) + 2 * e (X (HEquiv.eval h i)) (X (HEquiv.eval g (HEquiv.eval h i))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2
      have q7 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))
      let q8 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I
      have q12 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q4 := (Plot.app (@legal_e G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q6 := (fun (q5 : NSA.Obj.El q1.obj) =>
        @HEquiv.eval._proof_1 I I (g * h) (q2 q5) :); have q9 := (@legal_auto _ _ _ q7 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I I) q8 (g * h)) q1 :); have q10 := (Transfer.Prog.plot_push _
        (fun ρ => ρ.1.1.2) q9 q3 :); have q11 := (@Plot.app _ _ _ _ _ _ _ _ (lx q1) (fun i => HEquiv.eval (g * h) (q2 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q6 q10) :); (Plot.app (Plot.app q4 (Plot.app (lx q1) q3)) q11 :)
      let q13 : (Space.{1}) := Space.witness (internalSpace Dyn)
      have q14 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) q13 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (X i) (X (HEquiv.eval (g * h) i))) q12
      have q15 := @instHFiniteOfTestable _ qi2
      let q16 := HDist.measure (HDist.unif I)
      have q17 := @HMeasure.slim_of_testable _ q16 qi2
      have q18 := @instModMassMeasure I G (HDist.unif I)
      have q19 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q16) (fun i => e (X i) (X (HEquiv.eval (g * h) i))) q14
      let q27 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I I) q8 h
      have q30 := fun (q20 : Probe) (q21 : NSA.Obj.El q20.obj → NSA.Obj.El I) (q22 : Plot q21) => have q23 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q20 :); have q24 := (Plot.app (Plot.app (@legal_e G κ C q20) q23) (Plot.app
        (lx q20) q22) :); have q26 := (fun (q25 : NSA.Obj.El q20.obj) => @HEquiv.eval._proof_1 I I h (q21 q25) :); have q28 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) (@legal_auto _ _ _ q7 q27 q20) q22 :);
        have q29 := (@Plot.app _ _ _ _ _ _ _ _ (lx q20) (fun i => HEquiv.eval h (q21 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q26 q28) :); (Plot.app q24 q29 :)
      have q31 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) q13 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (X i) (X (HEquiv.eval h i))) q30
      have q32 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q16) (fun i => e (X i) (X (HEquiv.eval h i))) q31
      have q33 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q49 := fun (q34 : Probe) (q35 : NSA.Obj.El q34.obj → NSA.Obj.El I) (q36 : Plot q35) => have q37 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q34 :); have q39 := (fun (q38 : NSA.Obj.El q34.obj) => @HEquiv.eval._proof_1 I I h
        (q35 q38) :); have q40 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) (@legal_auto _ _ _ q7 q27 q34) q36 :); have q41 := (@Plot.app _ _ _ _ _ _ _ _ (lx q34) (fun i => HEquiv.eval h (q35 i))
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q39 q40) :); have q44 := (fun (q42 : NSA.Obj.El q34.obj) => @HEquiv.eval._proof_1 I I g (HEquiv.eval h (q35 q42)) :); have q45 := (@legal_auto _ _ _ q7 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I I) q8 g) q34 :); have q46 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.1.2) _ _ (fun i => HEquiv.eval h (q35 i)) q45
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q39 q40) :); have q47 := (@Plot.app _ _ _ _ _ _ _ _ (lx q34) (fun i => HEquiv.eval g (HEquiv.eval h (q35 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q44 q46) :);
        (Plot.app (Plot.app (Plot.app (@legal_e G κ C q34) q37) q41) q47 :)
      have q50 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) q13 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (X (HEquiv.eval h i)) (X (HEquiv.eval g
        (HEquiv.eval h i)))) q49
      have q51 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q16) (fun i => e (X (HEquiv.eval h i)) (X (HEquiv.eval g (HEquiv.eval h i)))) q50
      have q52 := Sums.add _ (Sums.mul_left _ 2 q32) (Sums.mul_left _ 2 q51)
      have q53 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q17 q18 _ (@instSupportSupp I q16)
      have q54 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q19 q52 True.intro q0)); intro; rw [HPerm.mul_apply]
  exact e_via ..

theorem cost_enflo (g h : HPerm I)
    (inv : ∀ i, h (h i) = i)
    (comm : ∀ i, h (g i) = g (h i)) :
    cost X (g*h) ≤ cost X g + cost X h := by
  have m : cost X (g*h) + cost X (g*h) ≤
      cost X g + cost X h + cost X g + cost X h := by
    unfold cost
    conv_lhs => rhs; rw [← ravg_equiv (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_e J) (legal_auto V J)) (Plot.app (lx J) ‹Plot x›)) (Plot.app (lx J) (Transfer.Prog.plot_read
      ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto
      (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty I) I) (g * h)) J) ‹Plot x›)))) h _]
    conv_rhs => lhs; lhs; rhs; rw [← ravg_equiv (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_e J) (legal_auto V J)) (Plot.app (lx J) ‹Plot x›)) (Plot.app (lx J) (Transfer.Prog.plot_read
      ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto
      (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty I) I) h) J) ‹Plot x›)))) g _]
    conv_rhs => lhs; rhs; rw [← ravg_equiv (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_e J) (legal_auto V J)) (Plot.app (lx J) ‹Plot x›)) (Plot.app (lx J) (Transfer.Prog.plot_read
      ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto
      (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty I) I) g) J) ‹Plot x›)))) h _]
    (suffices q0 : ∀ (i : NSA.Obj.El I), e (X i) (X (HEquiv.eval (g * h) i)) + e (X (HEquiv.eval h i)) (X (HEquiv.eval (g * h) (HEquiv.eval h i))) ≤ e (X i) (X (HEquiv.eval g i)) + e (X (HEquiv.eval g i)) (X (HEquiv.eval h
       (HEquiv.eval g i))) + e (X (HEquiv.eval h i)) (X (HEquiv.eval g (HEquiv.eval h i))) + e (X i) (X (HEquiv.eval h i)) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2
        let q4 : (Space.{1}) := internalSpace Dyn
        have q8 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))
        let q9 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I
        let q10 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I I) q9 (g * h)
        have q13 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q5 := (Plot.app (@legal_e G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q7 := (fun (q6 : NSA.Obj.El q1.obj) =>
          @HEquiv.eval._proof_1 I I (g * h) (q2 q6) :); have q11 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) (@legal_auto _ _ _ q8 q10 q1) q3 :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ (lx q1) (fun i => HEquiv.eval (g * h) (q2 i))
          (@Transfer.Prog.plot_read _ _ _ _ _ _ q7 q11) :); (Plot.app (Plot.app q5 (Plot.app (lx q1) q3)) q12 :)
        let q14 := Space.witness q4
        have q15 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q14 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (X i) (X (HEquiv.eval (g * h) i))) q13
        have q16 := @instHFiniteOfTestable _ qi2
        let q17 := HDist.measure (HDist.unif I)
        have q18 := @HMeasure.slim_of_testable _ q17 qi2
        have q19 := @instModMassMeasure I G (HDist.unif I)
        have q20 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q17) (fun i => e (X i) (X (HEquiv.eval (g * h) i))) q15
        let q27 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I I) q9 h
        have q36 := fun (q21 : Probe) (q22 : NSA.Obj.El q21.obj → NSA.Obj.El I) (q23 : Plot q22) => have q24 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q21 :); have q26 := (fun (q25 : NSA.Obj.El q21.obj) =>
          @HEquiv.eval._proof_1 I I h (q22 q25) :); have q28 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) (@legal_auto _ _ _ q8 q27 q21) q23 :); have q29 := (@Plot.app _ _ _ _ _ _ _ _ (lx q21) (fun i => HEquiv.eval h (q22 i))
          (@Transfer.Prog.plot_read _ _ _ _ _ _ q26 q28) :); have q32 := (fun (q30 : NSA.Obj.El q21.obj) => @HEquiv.eval._proof_1 I I (g * h) (HEquiv.eval h (q22 q30)) :); have q33 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.1.2) _ _
          (fun i => HEquiv.eval h (q22 i)) (@legal_auto _ _ _ q8 q10 q21) (@Transfer.Prog.plot_read _ _ _ _ _ _ q26 q28) :); have q34 := (@Plot.app _ _ _ _ _ _ _ _ (lx q21) (fun i => HEquiv.eval (g * h) (HEquiv.eval h (q22 i)))
          (@Transfer.Prog.plot_read _ _ _ _ _ _ q32 q33) :); (Plot.app (Plot.app (Plot.app (@legal_e G κ C q21) q24) q29) q34 :)
        have q37 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q14 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (X (HEquiv.eval h i)) (X (HEquiv.eval (g * h) (HEquiv.eval h i)))) q36
        have q38 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q17) (fun i => e (X (HEquiv.eval h i)) (X (HEquiv.eval (g * h) (HEquiv.eval h i)))) q37
        let q46 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I I) q9 g
        have q49 := fun (q39 : Probe) (q40 : NSA.Obj.El q39.obj → NSA.Obj.El I) (q41 : Plot q40) => have q42 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q39 :); have q43 := (Plot.app (Plot.app (@legal_e G κ C q39) q42) (Plot.app
          (lx q39) q41) :); have q45 := (fun (q44 : NSA.Obj.El q39.obj) => @HEquiv.eval._proof_1 I I g (q40 q44) :); have q47 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) (@legal_auto _ _ _ q8 q46 q39) q41 :);
          have q48 := (@Plot.app _ _ _ _ _ _ _ _ (lx q39) (fun i => HEquiv.eval g (q40 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q45 q47) :); (Plot.app q43 q48 :)
        have q50 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q14 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (X i) (X (HEquiv.eval g i))) q49
        have q51 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q17) (fun i => e (X i) (X (HEquiv.eval g i))) q50
        have q66 := fun (q52 : Probe) (q53 : NSA.Obj.El q52.obj → NSA.Obj.El I) (q54 : Plot q53) => have q55 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q52 :); have q57 := (fun (q56 : NSA.Obj.El q52.obj) =>
          @HEquiv.eval._proof_1 I I g (q53 q56) :); have q58 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) (@legal_auto _ _ _ q8 q46 q52) q54 :); have q59 := (@Plot.app _ _ _ _ _ _ _ _ (lx q52) (fun i => HEquiv.eval g (q53 i))
          (@Transfer.Prog.plot_read _ _ _ _ _ _ q57 q58) :); have q62 := (fun (q60 : NSA.Obj.El q52.obj) => @HEquiv.eval._proof_1 I I h (HEquiv.eval g (q53 q60)) :); have q63 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.1.2) _ _ (fun i =>
          HEquiv.eval g (q53 i)) (@legal_auto _ _ _ q8 q27 q52) (@Transfer.Prog.plot_read _ _ _ _ _ _ q57 q58) :); have q64 := (@Plot.app _ _ _ _ _ _ _ _ (lx q52) (fun i => HEquiv.eval h (HEquiv.eval g (q53 i)))
          (@Transfer.Prog.plot_read _ _ _ _ _ _ q62 q63) :); (Plot.app (Plot.app (Plot.app (@legal_e G κ C q52) q55) q59) q64 :)
        have q67 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q14 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (X (HEquiv.eval g i)) (X (HEquiv.eval h (HEquiv.eval g i)))) q66
        have q68 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q17) (fun i => e (X (HEquiv.eval g i)) (X (HEquiv.eval h (HEquiv.eval g i)))) q67
        have q83 := fun (q69 : Probe) (q70 : NSA.Obj.El q69.obj → NSA.Obj.El I) (q71 : Plot q70) => have q72 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q69 :); have q74 := (fun (q73 : NSA.Obj.El q69.obj) =>
          @HEquiv.eval._proof_1 I I h (q70 q73) :); have q75 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) (@legal_auto _ _ _ q8 q27 q69) q71 :); have q76 := (@Plot.app _ _ _ _ _ _ _ _ (lx q69) (fun i => HEquiv.eval h (q70 i))
          (@Transfer.Prog.plot_read _ _ _ _ _ _ q74 q75) :); have q79 := (fun (q77 : NSA.Obj.El q69.obj) => @HEquiv.eval._proof_1 I I g (HEquiv.eval h (q70 q77)) :); have q80 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.1.2) _ _ (fun i =>
          HEquiv.eval h (q70 i)) (@legal_auto _ _ _ q8 q46 q69) (@Transfer.Prog.plot_read _ _ _ _ _ _ q74 q75) :); have q81 := (@Plot.app _ _ _ _ _ _ _ _ (lx q69) (fun i => HEquiv.eval g (HEquiv.eval h (q70 i)))
          (@Transfer.Prog.plot_read _ _ _ _ _ _ q79 q80) :); (Plot.app (Plot.app (Plot.app (@legal_e G κ C q69) q72) q76) q81 :)
        have q84 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q14 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (X (HEquiv.eval h i)) (X (HEquiv.eval g (HEquiv.eval h i)))) q83
        have q85 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q17) (fun i => e (X (HEquiv.eval h i)) (X (HEquiv.eval g (HEquiv.eval h i)))) q84
        have q95 := fun (q86 : Probe) (q87 : NSA.Obj.El q86.obj → NSA.Obj.El I) (q88 : Plot q87) => have q89 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q86 :); have q90 := (Plot.app (Plot.app (@legal_e G κ C q86) q89) (Plot.app
          (lx q86) q88) :); have q92 := (fun (q91 : NSA.Obj.El q86.obj) => @HEquiv.eval._proof_1 I I h (q87 q91) :); have q93 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) (@legal_auto _ _ _ q8 q27 q86) q88 :);
          have q94 := (@Plot.app _ _ _ _ _ _ _ _ (lx q86) (fun i => HEquiv.eval h (q87 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q92 q93) :); (Plot.app q90 q94 :)
        have q96 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q14 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (X i) (X (HEquiv.eval h i))) q95
        have q97 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q17) (fun i => e (X i) (X (HEquiv.eval h i))) q96
        have q98 := Sums.add _ (Sums.add _ (Sums.add _ q51 q68) q85) q97
        have q99 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q18 q19 _ (@instSupportSupp I q17)
        have q100 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ (Sums.add _ q20 q38) q98 True.intro q0)); intro i
    simp only [HPerm.mul_apply, inv, comm]
    rw [e_comm (X (h i)) (X (g (h i))), e_comm (X i) (X (h i)), e_comm (X (h i)) (X (g i))]
    have z := (X i).quadGap_nonneg (X (g i)) (X (g (h i))) (X (h i))
    unfold Flag.quadGap at z
    unfold e
    linarith only [z]
  linarith only [m]

open IPred hiding cost

theorem cost_sections {J : NSA.Obj.{0}} [G.Small J] (g : IPred J → HPerm I) (h : J → HPerm I)
    (z : g emptyP = 1) (inv : ∀ j i, h j (h j i) = i)
    (c : ∀ s j, j ∉ s → ∀ i,
      g (plus j s) i = g s (h j i) ∧ g (plus j s) i = h j (g s i))
    (lg : Legal g) (lh : Legal h) :
    cost X (g fullP) ≤ Scale.sum (fun j => cost X (h j)) := by
  have b := ipred_le_sum (hμ := by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_cost J_1) (legal_auto V J_1)) (legal_auto I J_1)) (plot_proof fun i => ‹Testable I›))
                                     (plot_proof fun i => ‹Nonempty (NSA.Obj.El I)›)) (lx J_1)) (Plot.app (lg J_1) ‹Plot x›))
    (hf := by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_cost J_1) (legal_auto V J_1)) (legal_auto I J_1)) (plot_proof fun i => ‹Testable I›)) (plot_proof fun i => ‹Nonempty
                (NSA.Obj.El I)›)) (lx J_1)) (Plot.app (lh J_1) ‹Plot x›)) (fun s => cost X (g s)) (fun j => cost X (h j)) ?_
  · simpa [z] using b
  · intro s j m
    rw [show g (plus j s) = g s * h j from HEquiv.ext fun i => by simp [(c s j m i).1]]
    exact cost_enflo lx _ _ (inv j) fun i => by rw [← (c s j m i).2, (c s j m i).1]

theorem cost_shift {J : NSA.Obj.{0}} [Testable J] [Nonempty J]
    (g : J → HPerm I) (p : HPerm J) (h : HPerm I) (c : ∀ j, g (p j) = h * g j)
    (lg : Legal g) :
    cost X h ≤ 4 * ravg (fun j => cost X (g j)) := by
  rw [show 4 = (2:G.R)+2 by norm_num, add_mul]
  conv_rhs => lhs; rw [← ravg_equiv (hf := by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_cost J_1) (legal_auto V J_1)) (legal_auto I J_1)) (plot_proof fun i => ‹Testable I›))
                                                (plot_proof fun i => ‹Nonempty (NSA.Obj.El I)›)) (lx J_1)) (Plot.app (lg J_1) ‹Plot x›)) p _]
  (suffices q0 : ∀ (i : NSA.Obj.El J), cost X h ≤ 2 * cost X (g (HEquiv.eval p i)) + 2 * cost X (g i) from (by
      rename_i qi1 qi2 qi3 qi4
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @instHFiniteOfTestable _ qi3
      let q2 := HDist.measure (HDist.unif J)
      have q3 := @instDisplayRElRexpectOfNat _ G _ (@HMeasure.slim_of_testable _ q2 qi3)
      have q4 := @Display.probability _ _ _ _ _ _ q3 (cost X h) rfl
      have q18 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))
      have q22 := fun (q5 : Probe) (q6 : NSA.Obj.El q5.obj → NSA.Obj.El J) (q7 : Plot q6) => have q8 := (Plot.app (@legal_cost G κ C q5) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q5) :); have q9 := (@legal_auto _ _ _
        (NSA.instAllLegalEl (GermKit.U.standard Type)) I q5 :); have q11 := (plot_proof (fun (q10 : NSA.Obj.El q5.obj) => qi2) :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q8 q9) (fun (q10 : NSA.Obj.El q5.obj) => qi2) q11 :);
        have q14 := (plot_proof (fun (q13 : NSA.Obj.El q5.obj) => qi1) :); have q15 := (@Plot.app _ _ _ _ _ _ _ _ q12 (fun (q13 : NSA.Obj.El q5.obj) => qi1) q14 :); have q17 := (fun (q16 : NSA.Obj.El q5.obj) => @HEquiv.eval._proof_1 J J p
        (q6 q16) :); have q19 := (@legal_auto _ _ _ q18 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv J J) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) J) p) q5 :); have q20 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q19 q7 :); have q21 := (@Plot.app _ _ _ _ _ _ _ _ (lg q5)
        (fun i => HEquiv.eval p (q6 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q17 q20) :); (Plot.app (Plot.app q15 (lx q5)) q21 :)
      have q23 := @legal_fun (NSA.Obj.El J) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn J) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => cost X (g
        (HEquiv.eval p i))) q22
      have q24 := @HMeasure.slim_of_testable _ q2 qi3
      have q25 := @instModMassMeasure J G (HDist.unif J)
      have q26 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El J) ravg (instSummatorRElReval q2) (fun i => cost X (g (HEquiv.eval p i))) q23
      have q27 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q41 := fun (q28 : Probe) (q29 : NSA.Obj.El q28.obj → NSA.Obj.El J) (q30 : Plot q29) => have q31 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q28 :); have q32 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (GermKit.U.standard Type)) I q28 :); have q33 := (Plot.app (Plot.app (@legal_cost G κ C q28) q31) q32 :); have q35 := (plot_proof (fun (q34 : NSA.Obj.El q28.obj) => qi2) :); have q36 := (@Plot.app _ _ _ _ _ _ _ _ q33 (fun
        (q34 : NSA.Obj.El q28.obj) => qi2) q35 :); have q38 := (plot_proof (fun (q37 : NSA.Obj.El q28.obj) => qi1) :); have q39 := (@Plot.app _ _ _ _ _ _ _ _ q36 (fun (q37 : NSA.Obj.El q28.obj) => qi1) q38 :);
        (Plot.app (Plot.app q39 (lx q28)) (Plot.app (lg q28) q30) :)
      have q42 := @legal_fun (NSA.Obj.El J) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn J) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => cost X (g i)) q41
      have q43 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El J) ravg (instSummatorRElReval q2) (fun i => cost X (g i)) q42
      have q44 := Sums.add _ (Sums.mul_left _ 2 q26) (Sums.mul_left _ 2 q43)
      have q45 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q24 q25 _ (@instSupportSupp J q2)
      have q46 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q4 q44 True.intro q0)); intro j
  have a := cost_comp lx (g (p j)) (g j)⁻¹
  rw [cost_inv lx, show g (p j) * (g j)⁻¹ = h by rw [c,mul_inv_cancel_right]] at a
  exact a
