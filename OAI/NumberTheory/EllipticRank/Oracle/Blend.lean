-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Oracle.Base
public import OAI.NumberTheory.RankCircuits.NSA.REval

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Growth

namespace Oracle

/-! ## Averaging readers -/

open HMeasure hiding eval

variable {S : Site} {full : Prop} (ω : Observer full)
variable {G : Scale} {I : Obj} (μ : HMeasure I) (r : I ⟶ᵢ Read)

def blend : Read := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type _) × FMeasure (delta% ρ.2)) × ((delta% (delta% ρ.1).2) → World → ℝ)) (fun ρ => World → ℝ) (fun ρ w => (delta% (delta% ρ.1).2).eval fun i => (delta% ρ.2) i w)
  (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type _) × FMeasure (delta% ρ.2)) (fun ρ => (delta% (delta% ρ.1).2) → World → ℝ) (Arr I Read) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => FMeasure (delta% ρ.2)) (HMeasure I)
  (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) μ) r) Read (by
                        (set_option backward.isDefEq.respectTransparency false in
                         have q28 := fun (q1 : ShelfModel.Stage) => have q26 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 I q2) => have q24 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → FMeasure (q2 (q4.run i)))
                           (q6 : Rep q4.stage μ q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                           have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage Type World) :);
                           have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q8 (@Transfer.tr_std q4.stage Type ℝ) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ =>
                           ρ.1.2 → ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Read _ (fun i => World → ℝ) q7 q10 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ =>
                           ρ.1.2 → ρ.2) _ _ q11 :); have q23 := (fun (q13 : Reidx q4.stage) (q14 : (i : ShelfModel.Sample) → q2 (q4.run (q13.run i)) → World → ℝ) (q15 : Rep q13.stage r q14) => have q16 := (Transfer.Prog.models_push _
                           (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q2 (q4.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q4) q13) :); have q17 := (Transfer.Prog.models_push _
                           (fun ρ => FMeasure ρ.2) (HMeasure I) _ μ _ (fun i => q5 (q13.run i)) q16 (Rep.reidx q6 q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → World → ℝ) (Arr I Read) _ r _ q14 q17 q15 :);
                           have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q13.stage) (@Transfer.tr_std q13.stage Type World) :);
                           have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q19 (@Transfer.tr_std q13.stage Type ℝ) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ =>
                           ρ.1.2 → ρ.2) _ _ q20 :); have q22 := (Transfer.Prog.fits _ (fun ρ => World → ℝ) (fun ρ w => ρ.1.2.eval fun i => ρ.2 i w) _ Read _ q18 q21 :); (Transfer.doneBase q13.stage _ q22 :) :); (Transfer.discharge _ _
                           (Arr I Read) _ _ q12 q23 :) :); (Transfer.discharge _ _ (HMeasure I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2
                           (@Transfer.Prog.models_empty q1) q3)) q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type _) (Type _)) q26 :)
                         exact Transfer.doneClose _ _ q28))

@[simp] theorem blend_apply (w : Worlds) :
    blend μ r w = heval μ (fun i => r i w) := by
  (suffices q0 : ∀ {I : Type u_1} (μ : FMeasure I) (r : I → World → ℝ) (w : World), (fun w => μ.eval fun i => r i w) w = μ.eval fun i => r i w from (by
      set_option backward.isDefEq.respectTransparency false in
      let q16 := Arr I Read
      have q46 := fun (q19 : ShelfModel.Stage) => have q44 := (fun (q20 : ShelfModel.Sample → Type u_1) (q21 : Rep q19 I q20) => have q42 := (fun (q22 : Reidx q19) (q23 : (i : ShelfModel.Sample) → FMeasure (q20 (q22.run i)))
        (q24 : Rep q22.stage μ q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q20 (q22.run i)) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q21 q22) :);
        have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q22.stage) (@Transfer.tr_std q22.stage Type World) :);
        have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q26 (@Transfer.tr_std q22.stage Type ℝ) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q27 :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Read _ (fun i => World → ℝ) q25 q28 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q29 :); have q41 := (fun
        (q31 : Reidx q22.stage) (q32 : (i : ShelfModel.Sample) → q20 (q22.run (q31.run i)) → World → ℝ) (q33 : Rep q31.stage r q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _
        (fun i => q20 (q22.run (q31.run i))) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx q21 q22) q31) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure I) _ μ _ (fun i => q23 (q31.run i)) q34
        (Rep.reidx q24 q31) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → World → ℝ) q16 _ r _ q32 q35 q33 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World)
        (@Transfer.Prog.models_empty q31.stage) (@Transfer.tr_std q31.stage Type World) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q37
        (@Transfer.tr_std q31.stage Type ℝ) :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q38 :); have q40 := (Transfer.Prog.fits _ (fun ρ => World → ℝ) (fun ρ w => ρ.1.2.eval fun i =>
        ρ.2 i w) _ Read _ q36 q39 :); (Transfer.doneBase q31.stage _ q40 :) :); (Transfer.discharge _ _ q16 _ _ q30 q41 :) :); (Transfer.discharge _ _ (HMeasure I) _ _ (@Transfer.Prog.rep_readType q19 _ _ _ _ (@Transfer.Prog.models_push q19
        (PUnit.{1}) _ _ _ I _ q20 (@Transfer.Prog.models_empty q19) q21)) q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 (Type (u_1 + 1)) (Type u_1)) q44 :)
      let q56 := opackOn (HFinset.pred (supp μ)) fun i => ieval (ieval r i) w
      have q88 := fun (q1 : ShelfModel.Stage) => have q86 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q84 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → FMeasure (q2 (q4.run i)))
        (q6 : Rep q4.stage μ q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
        have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage Type World) :); have q9 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q8 (@Transfer.tr_std q4.stage Type ℝ) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ Read _ (fun i => World → ℝ) q7 q10 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q83 := (fun (q13 : Reidx q4.stage)
        (q14 : (i : ShelfModel.Sample) → q2 (q4.run (q13.run i)) → World → ℝ) (q15 : Rep q13.stage r q14) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run
        (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q4) q13) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure I) _ μ _ (fun i => q5 (q13.run i)) q47 (Rep.reidx q6 q13) :);
        have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → World → ℝ) q16 _ r _ q14 q48 q15 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q46) _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q13.stage) (@Transfer.tr_std q13.stage Type World) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
        (fixed ℝ) _ (fun i => ℝ) q51 (@Transfer.tr_std q13.stage Type ℝ) :); have q53 := (@Transfer.Prog.models_push q13.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Worlds (fixed ℝ)) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Worlds) (fixed ℝ)) (blend μ r) (fun i => ⟨⟨PUnit.unit, World⟩, ℝ⟩)
        (fun i w => (q5 (q13.run i)).eval fun i_1 => q14 i i_1 w) q52 q50 :); have q81 := (fun (q17 : ShelfModel.Sample → World) (q18 : Rep q13.stage w q17) => have q54 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) Worlds _ w _ q17 q53 q18 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Worlds (fixed ℝ) (blend μ r) w) _ q54 :); have q72 := (fun (q57 : Obj.El I) (q58 : Reidx q13.stage)
        (q59 : (i : ShelfModel.Sample) → q2 (q4.run (q13.run (q58.run i)))) (q60 : Rep q58.stage q57 q59) => have q61 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run (q13.run
        (q58.run i)))) (@Transfer.Prog.models_empty q58.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q13) q58) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World)
        (@Transfer.Prog.models_empty q58.stage) (@Transfer.tr_std q58.stage Type World) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q62
        (@Transfer.tr_std q58.stage Type ℝ) :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Read _ (fun i =>
        World → ℝ) q61 q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q16 _ r _ (fun i => q14 (q58.run i)) q65 (@Rep.reidx _ q16 _ r q14 q15 q58) :); have q67 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) I _ q57 _ q59 q66 q60 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I Read r q57) _ q67 :); have q69 := (@Transfer.Prog.models_push q58.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2)
        (Arr Worlds (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Worlds) (fixed ℝ))
        (ieval r q57) (fun i => ⟨⟨PUnit.unit, World⟩, ℝ⟩) (fun i => q14 (q58.run i) (q59 i)) q63 q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Worlds _ w _ (fun i => q17 (q58.run i)) q69 (Rep.reidx q18 q58) :);
        (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Worlds (fixed ℝ) (ieval r q57) w) _ q70 :) :); have q73 := (opackOn_rep _ _ (fun i => ieval (ieval r i) w) _ _ (fun i i_1 => q14 i i_1 (q17 i)) (Rep.reidx (Rep.reidx q3 q4) q13)
        (@Transfer.tr_std q13.stage Type ℝ) q72 (HFinset.pred (supp μ)) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr I (fixed ℝ)) _ q56 _ (fun i i_1 => q14 i i_1 (q17 i)) q48 q73 :);
        have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (@eval._proof_1 I μ q56) _ q74 :); have q76 := (Transfer.tr_eq _ _ (ieval (blend μ r) w) (heval μ fun i => ieval (ieval r i) w) _ _ q55 q75 :); have q79 := (fun
        (q77 : ShelfModel.Sample) => @q0 (q2 (q4.run (q13.run q77))) (q5 (q13.run q77)) (q14 q77) (q17 q77) :); (Transfer.doneBase q13.stage _ (Transfer.finish _ _ q76 q79) :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q13.stage Type World) q81 :) :); (Transfer.discharge _ _ q16 _ _ q12 q83 :) :); (Transfer.discharge _ _ (HMeasure I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q84 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q86 :)
      exact Transfer.doneClose _ _ q88); clear I μ r blend_apply w; intro I μ r w); rfl

variable [SlimSupport μ]

/-- Oracle commutes with internal integration (slim supports). -/
@[simp] theorem Observer.eval_blend :
    ω.eval (blend μ r) = heval μ (fun i => ω.eval (r i)) := by
  have := SlimSupport.test (μ := μ)
  obtain ⟨s,rfl'⟩ : IsInternal (fun x : SupportObj μ => r (ival x)) := by (set_option backward.isDefEq.respectTransparency false in
                                                                           let q20 := HFinset.pred (supp μ)
                                                                           let q23 := SupportObj μ
                                                                           let q31 := Arr q23 Read
                                                                           have q80 := fun (q1 : ShelfModel.Stage) => have q78 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q76 := (fun (q4 : Reidx q1)
                                                                             (q5 : (i : ShelfModel.Sample) → FMeasure (q2 (q4.run i))) (q6 : Rep q4.stage μ q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
                                                                             (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _
                                                                             (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage Type World) :);
                                                                             have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q8 (@Transfer.tr_std q4.stage Type ℝ) :);
                                                                             have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                             (GermKit.U.standard Type) _ Read _ (fun i => World → ℝ) q7 q10 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q75 := (fun
                                                                             (q13 : Reidx q4.stage) (q14 : (i : ShelfModel.Sample) → q2 (q4.run (q13.run i)) → World → ℝ) (q15 : Rep q13.stage r q14) =>
                                                                             have q16 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run (q13.run i)))
                                                                             (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q4) q13) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@supp._proof_1 I μ) _
                                                                             (@Transfer.Prog.models_push _ _ _ _ _ μ _ _ q16 (@Rep.reidx _ _ _ μ q5 q6 q13)) :); have q18 := (@Transfer.Prog.models_push q13.stage ((_ : PUnit.{1}) × Type u_1)
                                                                             (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) (supp μ) (fun i =>
                                                                             ⟨PUnit.unit, q2 (q4.run (q13.run i))⟩) (fun i => FMeasure.supp (q5 (q13.run i))) q16 q17 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                             (@HFinset.pred._proof_1 I (supp μ)) _ q18 :); have q21 := (@Transfer.Prog.models_push q13.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (IPred I)
                                                                             (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) q20 (fun i => ⟨PUnit.unit, q2 (q4.run (q13.run i))⟩)
                                                                             (fun i i_1 => i_1 ∈ FMeasure.supp (q5 (q13.run i))) q16 q19 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q21 :);
                                                                             have q24 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ q23 _ (fun i => ↥(FMeasure.supp (q5 (q13.run i))))
                                                                             (@Transfer.Prog.models_empty q13.stage) q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World)
                                                                             (@Transfer.Prog.models_empty q13.stage) (@Transfer.tr_std q13.stage Type World) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                             (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q25 (@Transfer.tr_std q13.stage Type ℝ) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                             ρ.1.2 → ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Read _ (fun i => World → ℝ) q24 q27 :);
                                                                             have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q28 :); have q69 := (fun (q30 : Obj.El q31) (q32 : Reidx q13.stage)
                                                                             (q33 : (i : ShelfModel.Sample) → ↥(FMeasure.supp (q5 (q13.run (q32.run i)))) → World → ℝ) (q34 : Rep q32.stage q30 q33) => have q35 := (Transfer.Prog.models_push _
                                                                             (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run (q13.run (q32.run i)))) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx
                                                                             (Rep.reidx (Rep.reidx q3 q4) q13) q32) :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@supp._proof_1 I μ) _ (@Transfer.Prog.models_push _ _ _ _ _ μ _ _ q35
                                                                             (@Rep.reidx _ _ _ μ _ (@Rep.reidx _ _ _ μ q5 q6 q13) q32)) :); have q37 := (@Transfer.Prog.models_push q32.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2)
                                                                             (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) (supp μ) (fun i => ⟨PUnit.unit, q2 (q4.run
                                                                             (q13.run (q32.run i)))⟩) (fun i => FMeasure.supp (q5 (q13.run (q32.run i)))) q35 q36 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 I
                                                                             (supp μ)) _ q37 :); have q39 := (@Transfer.Prog.models_push q32.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (IPred I)
                                                                             (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) q20 (fun i => ⟨PUnit.unit, q2 (q4.run (q13.run
                                                                             (q32.run i)))⟩) (fun i i_1 => i_1 ∈ FMeasure.supp (q5 (q13.run (q32.run i)))) q35 q38 :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                             Subtype ρ.2) _ _ q39 :); have q67 := (fun (q41 : Obj.El q23) (q42 : Reidx q32.stage) (q43 : (i : ShelfModel.Sample) → ↥(FMeasure.supp (q5 (q13.run (q32.run
                                                                             (q42.run i)))))) (q44 : Rep q42.stage q41 q43) => have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World)
                                                                             (@Transfer.Prog.models_empty q42.stage) (@Transfer.tr_std q42.stage Type World) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                             (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q45 (@Transfer.tr_std q42.stage Type ℝ) :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                             ρ.1.2 → ρ.2) _ _ q46 :); have q48 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q13) q32) q42 :); have q49 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                             Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run (q13.run (q32.run (q42.run i))))) (@Transfer.Prog.models_empty q42.stage) q48 :);
                                                                             have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Read _ (fun i => World → ℝ) q49 q47 :);
                                                                             have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I Read) _ r _ (fun i => q14 (q32.run (q42.run i))) q50 (@Rep.reidx _ _ _ r _
                                                                             (@Rep.reidx _ _ _ r q14 q15 q32) q42) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure I) _ μ _ (fun i => q5 (q13.run (q32.run
                                                                             (q42.run i)))) q49 (@Rep.reidx _ _ _ μ _ (@Rep.reidx _ _ _ μ _ (@Rep.reidx _ _ _ μ q5 q6 q13) q32) q42) :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                             (@supp._proof_1 I μ) _ q52 :); have q54 := (@Transfer.Prog.models_push q42.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) (HFinset I)
                                                                             (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) (supp μ) (fun i => ⟨PUnit.unit, q2 (q4.run (q13.run
                                                                             (q32.run (q42.run i))))⟩) (fun i => FMeasure.supp (q5 (q13.run (q32.run (q42.run i))))) q49 q53 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                             (@HFinset.pred._proof_1 I (supp μ)) _ q54 :); have q56 := (@Transfer.Prog.models_push q42.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (IPred I)
                                                                             (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) q20 (fun i => ⟨PUnit.unit, q2 (q4.run (q13.run (q32.run
                                                                             (q42.run i))))⟩) (fun i i_1 => i_1 ∈ FMeasure.supp (q5 (q13.run (q32.run (q42.run i))))) q49 q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                             Subtype ρ.2) (ISub q20) _ q41 _ q43 q56 q44 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 I q20 q41) _ q57 :);
                                                                             have q59 := (@Transfer.Prog.models_push q42.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I (Transfer.Prog.push
                                                                             ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I Read) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type)
                                                                             (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) Read) r) (ival q41) (fun i =>
                                                                             ⟨⟨⟨PUnit.unit, q2 (q4.run (q13.run (q32.run (q42.run i))))⟩, World → ℝ⟩, q14 (q32.run (q42.run i))⟩) (fun i => (q43 i).val) q51 q58 :);
                                                                             have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I Read r (ival q41)) _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
                                                                             (GermKit.U.standard (Type u_1)) _ q23 _ (fun i => ↥(FMeasure.supp (q5 (q13.run (q32.run (q42.run i)))))) (@Transfer.Prog.models_empty q42.stage)
                                                                             (@Transfer.Prog.rep_readType _ _ _ _ _ q56) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Read _ (fun i =>
                                                                             World → ℝ) q61 q47 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q31 _ q30 _ (fun i => q33 (q42.run i)) q62 (Rep.reidx q34 q42) :);
                                                                             have q64 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q23 _ q41 _ q43 q63 q44 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                             (@ieval._proof_1 q23 Read q30 q41) _ q64 :); (Transfer.tr_eq _ _ (ieval r (ival q41)) (ieval q30 q41) _ _ q60 q65 :) :); (@Transfer.tr_all q32.stage q23 (fun i =>
                                                                             ↥(FMeasure.supp (q5 (q13.run (q32.run i))))) (fun i => ieval r (ival i) = ieval q30 i) (fun i i_1 => q14 (q32.run i) i_1.val = q33 i i_1) q40 q67 :) :);
                                                                             have q70 := (@Transfer.tr_ex q13.stage q31 (fun i => ↥(FMeasure.supp (q5 (q13.run i))) → World → ℝ) (fun g => ∀ (i : Obj.El q23), ieval r (ival i) = ieval g i)
                                                                             (fun i g => ∀ (i_1 : ↥(FMeasure.supp (q5 (q13.run i)))), q14 i i_1.val = g i_1) q29 q69 :); have q73 := (fun (q71 : ShelfModel.Sample) => @AutoInt.solve
                                                                             (↥(FMeasure.supp (q5 (q13.run q71)))) (World → ℝ) (fun i => q14 q71 i.val) :); (Transfer.doneBase q13.stage _ (Transfer.finish _ _ q70 q73) :) :);
                                                                             (Transfer.discharge _ _ (Arr I Read) _ _ q12 q75 :) :); (Transfer.discharge _ _ (HMeasure I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                                                             (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q76 :) :);
                                                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q78 :)
                                                                           exact AutoInt.of_spec (Transfer.doneClose _ _ q80))
  obtain ⟨σ,e,h⟩ := ((ω.see (blend μ r)).and (ω.seeAll s)).exists
  rw [← rfl'] at h
  have e' : heval μ (fun i => ω.eval (r i)) = heval μ (fun i => applyForm σ (r i)) := by
    refine heval_congr _ (by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (legal_eval ω J) (Plot.app (legal_ieval_const r J) ‹Plot x›))
      (by exact fun I_1 => plot_fun fun J r_1 x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × Form) × (World → ℝ)) (fun ρ => ℝ) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Form) (fun ρ => World → ℝ) (legal_auto
      (Transfer.Prog.push PUnit.{1} (fun ρ => Form) (fixed Form) Transfer.Prog.empty σ) J) (Plot.app (legal_ieval_const r J) ‹Plot x›))) (fun i hi => ?_)
    simpa using h (isub i (HFinset.mem_pred.mpr hi))
  rw [e,e']
  (suffices q0 : ∀ (σ : Form) {I : Type u_1} (μ : FMeasure I) (r : I → World → ℝ), (DFunLike.coe σ fun w => μ.eval fun i => r i w) = μ.eval fun i => DFunLike.coe σ (r i) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q18 := Arr I Read
      have q47 := fun (q20 : ShelfModel.Stage) => have q45 := (fun (q21 : ShelfModel.Sample → Type u_1) (q22 : Rep q20 I q21) => have q43 := (fun (q23 : Reidx q20) (q24 : (i : ShelfModel.Sample) → FMeasure (q21 (q23.run i)))
        (q25 : Rep q23.stage μ q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q21 (q23.run i)) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx q22 q23) :);
        have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q23.stage) (@Transfer.tr_std q23.stage Type World) :);
        have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q27 (@Transfer.tr_std q23.stage Type ℝ) :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q28 :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Read _ (fun i => World → ℝ) q26 q29 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :); have q42 := (fun
        (q32 : Reidx q23.stage) (q33 : (i : ShelfModel.Sample) → q21 (q23.run (q32.run i)) → World → ℝ) (q34 : Rep q32.stage r q33) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _
        (fun i => q21 (q23.run (q32.run i))) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx (Rep.reidx q22 q23) q32) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure I) _ μ _ (fun i => q24 (q32.run i)) q35
        (Rep.reidx q25 q32) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → World → ℝ) q18 _ r _ q33 q36 q34 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World)
        (@Transfer.Prog.models_empty q32.stage) (@Transfer.tr_std q32.stage Type World) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q38
        (@Transfer.tr_std q32.stage Type ℝ) :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q39 :); have q41 := (Transfer.Prog.fits _ (fun ρ => World → ℝ) (fun ρ w => ρ.1.2.eval fun i =>
        ρ.2 i w) _ Read _ q37 q40 :); (Transfer.doneBase q32.stage _ q41 :) :); (Transfer.discharge _ _ q18 _ _ q31 q42 :) :); (Transfer.discharge _ _ (HMeasure I) _ _ (@Transfer.Prog.rep_readType q20 _ _ _ _ (@Transfer.Prog.models_push q20
        (PUnit.{1}) _ _ _ I _ q21 (@Transfer.Prog.models_empty q20) q22)) q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 (Type (u_1 + 1)) (Type u_1)) q45 :)
      let q54 := opackOn (HFinset.pred (supp μ)) fun i => applyForm σ (ieval r i)
      have q86 := fun (q1 : ShelfModel.Stage) => have q84 := (fun (q2 : ShelfModel.Sample → Form) (q3 : Rep q1 σ q2) => have q82 := (fun (q4 : ShelfModel.Sample → Type u_1) (q5 : Rep q1 I q4) => have q80 := (fun (q6 : Reidx q1)
        (q7 : (i : ShelfModel.Sample) → FMeasure (q4 (q6.run i))) (q8 : Rep q6.stage μ q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q4 (q6.run i))
        (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q5 q6) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q6.stage)
        (@Transfer.tr_std q6.stage Type World) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q10 (@Transfer.tr_std q6.stage Type ℝ) :);
        have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Read _ (fun i => World → ℝ) q9 q12 :);
        have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q79 := (fun (q15 : Reidx q6.stage) (q16 : (i : ShelfModel.Sample) → q4 (q6.run (q15.run i)) → World → ℝ) (q17 : Rep q15.stage r q16) =>
        have q19 := (Transfer.Prog.models_push _ (fun ρ => Form) (fixed Form) _ σ _ (fun i => q2 (q6.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q6) q15) :); have q48 := (Transfer.Prog.models_push _
        (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q4 (q6.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q5 q6) q15) :); have q49 := (Transfer.Prog.models_push _ (fun ρ =>
        FMeasure ρ.2) (HMeasure I) _ μ _ (fun i => q7 (q15.run i)) q48 (Rep.reidx q8 q15) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → World → ℝ) q18 _ r _ q16 q49 q17 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q47) _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => World → ℝ) Read _ (blend μ r) _ (fun i w => (q7 (q15.run i)).eval fun i_1 => q16 i i_1 w) q19 q51 :);
        have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (applyForm._proof_1 σ (blend μ r)) _ q52 :); have q70 := (fun (q55 : Obj.El I) (q56 : Reidx q15.stage) (q57 : (i : ShelfModel.Sample) → q4 (q6.run (q15.run (q56.run i))))
        (q58 : Rep q56.stage q55 q57) => have q59 := (Transfer.Prog.models_push _ (fun ρ => Form) (fixed Form) _ σ _ (fun i => q2 (q6.run (q15.run (q56.run i)))) (@Transfer.Prog.models_empty q56.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q6) q15) q56) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q4 (q6.run (q15.run (q56.run i)))) (@Transfer.Prog.models_empty q56.stage) (Rep.reidx
        (Rep.reidx (Rep.reidx q5 q6) q15) q56) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q56.stage)
        (@Transfer.tr_std q56.stage Type World) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q61 (@Transfer.tr_std q56.stage Type ℝ) :);
        have q63 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Read _ (fun i => World → ℝ) q60 q63 :);
        have q65 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q18 _ r _ (fun i => q16 (q56.run i)) q64 (@Rep.reidx _ q18 _ r q16 q17 q56) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q55 _ q57 q65 q58 :);
        have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I Read r q55) _ q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => World → ℝ) Read _ (ieval r q55) _ (fun i => q16 (q56.run i) (q57 i)) q59 q67 :);
        (Transfer.Prog.rep_read _ _ _ _ _ (applyForm._proof_1 σ (ieval r q55)) _ q68 :) :); have q71 := (opackOn_rep _ _ (fun i => applyForm σ (ieval r i)) _ _ (fun i i_1 => DFunLike.coe (q2 (q6.run (q15.run i))) (q16 i i_1)) (Rep.reidx
        (Rep.reidx q5 q6) q15) (@Transfer.tr_std q15.stage Type ℝ) q70 (HFinset.pred (supp μ)) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr I (fixed ℝ)) _ q54 _ (fun i i_1 => DFunLike.coe (q2 (q6.run (q15.run i)))
        (q16 i i_1)) q49 q71 :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (@eval._proof_1 I μ q54) _ q72 :); have q74 := (Transfer.tr_eq _ _ (applyForm σ (blend μ r)) (heval μ fun i => applyForm σ (ieval r i)) _ _ q53 q73 :);
        have q77 := (fun (q75 : ShelfModel.Sample) => @q0 (q2 (q6.run (q15.run q75))) (q4 (q6.run (q15.run q75))) (q7 (q15.run q75)) (q16 q75) :); (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q74 q77) :) :);
        (Transfer.discharge _ _ q18 _ _ q14 q79 :) :); (Transfer.discharge _ _ (HMeasure I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q4 (@Transfer.Prog.models_empty q1) q5)) q80 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q82 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Form) q84 :)
      exact Transfer.doneClose _ _ q86); rename_i qc0; clear I μ r qc0 eval_blend this s rfl' σ e h e'; intro σ I μ r)
  have e : (fun w => μ.eval (fun i => r i w)) =
      ∑ i ∈ μ.supp, μ.weight i • r i := by
    funext w
    rw [μ.eval_eq, Finset.sum_apply]
    rfl
  rw [e, map_sum, μ.eval_eq]
  exact Finset.sum_congr rfl fun i _ => σ.map_smul _ _

theorem safe_blend [G.ModMass μ] (h : ∀ i ∈ supp μ, Safe S G (r i)) :
    Safe S G (blend μ r) where
  guard l ω hw := by
    rw [Observer.eval_blend]
    rcases heval_bounds μ (f:=fun i => ω.eval (r i)) (by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Observer.legal_eval ω J) (Plot.app (legal_ieval_const r J) ‹Plot x›)) with b|⟨pos,i,hi,j,hj,b⟩
    · (set_option backward.isDefEq.respectTransparency false in
       let q2 := heval μ fun i => ω.eval (ieval r i)
       have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
       let q5 := max q2 0
       let q6 := Tropic.Step.zero q4
       let q7 := Tropic.Op.sub q4 q5 q6
       let q8 := Tropic.Step.cost q4 q5
       let q9 := Tropic.Step.one q4
       let q10 := Tropic.Step.cost q4 q2
       have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q12 := Tropic.Op.sub q4 2 precision
       let q13 : (Tropic.Basis q4) := { base := 27, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q5 q2) (Tropic.fork q4 1 (fun h => q2) fun h => q5)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h =>
                                          q7) fun h => q6) (Tropic.fork q4 5 (fun h => q8) fun h => q9))) (Tropic.fork q4 9 (Tropic.fork q4 7 (fun h => precision) (Tropic.fork q4 8 (fun h => q10) fun h => ceiling)) (Tropic.fork q4 11
         (Tropic.fork q4 10 (fun h => q12) fun h => 2) (Tropic.fork q4 12 (fun h => 2 * precision) fun h => Tropic.Op.sub q4 (2 * precision) ceiling))) }
       have q14 := Tropic.spot_intro q4 q13 0 (Tropic.Op.sub q4 q5 q2) 27 rfl rfl
       have q15 := Tropic.Lin.radd _ _ _ _ q14 _ _ (Tropic.spot_intro q4 q13 1 q2 27 rfl rfl) _ _ (Tropic.spot_intro q4 q13 2 q5 27 rfl rfl) (Tropic.Op.subRow q4 q5 q2)
       have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q13 3 q7 27 rfl rfl) _ _ (Tropic.spot_intro q4 q13 4 q6 27 rfl rfl) _ _ (Tropic.spot_intro q4 q13 2 q5 27 rfl rfl) (Tropic.Op.subRow q4 q5 q6)
       have q17 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.rzNeg _ _ _ q16)
       have q18 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q6)
       have q19 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q4 q13 4 q6 27 rfl rfl) q18
       have q20 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q17) (Tropic.Pack.spot (Nat.pow 27 4)) q19
       have q21 := Tropic.Step.of_zero q4 q2 true (@And.right _ _ b)
       have q22 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q4 q13 1 q2 27 rfl rfl) q21
       let q25 := Tropic.Step.two q4
       have q30 := fun (q28 : Tropic.Good q4 false false q10) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q28)
       have q32 := fun (q27 : ¬Tropic.Cmp q4 q25 q10 q9) => Tropic.Step.cmp_link _ q25 _ _ (Tropic.Step.cost_ub _ _ q27) q30 (@And.right _ _ b)
       have q33 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) q30
       have q37 := Tropic.spot_intro q4 q13 12 (2 * precision) 27 rfl rfl
       have q38 := Tropic.Op.scaleMul q4 2 precision (2 * precision) 1 2 rfl (Tropic.Op.castRow q4 2)
       have q39 := Tropic.Lin.rscale _ _ _ _ q37 _ _ (Tropic.spot_intro q4 q13 7 precision 27 rfl rfl) _ _ q38
       have q40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q4 q13 _ (@Tropic.Lin.rscale q4 q13 _ _ (@Tropic.spot_intro q4 q13 11 _ 27 rfl rfl) q9 _ (Tropic.spot_intro q4 q13 6 q9 27 rfl rfl) 1 2 (@Tropic.Op.castRow q4 2)) 2) _ q39
       have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q13 _ _ (@Tropic.spot_intro q4 q13 13 _ 27 rfl rfl) _ _ (Tropic.spot_intro q4 q13 9 ceiling 27 rfl rfl) _ _ q37 (@Tropic.Op.subRow q4 _ _)) _ (@Tropic.Lin.rzTimes q4 q13 _
         (@Tropic.Lin.radd q4 q13 q12 _ (@Tropic.spot_intro q4 q13 10 q12 27 rfl rfl) _ _ (Tropic.spot_intro q4 q13 7 precision 27 rfl rfl) _ _ (@Tropic.spot_intro q4 q13 11 _ 27 rfl rfl) (@Tropic.Op.subRow q4 _ _)) 2)
       have q42 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q40 _ q41)
       have q45 := @Iff.mp _ (Tropic.Good q4 true true q12) (Tropic.Op.leSub q4 2 precision) precision_ge
       have q46 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q4 q13 10 q12 27 rfl rfl) q45
       have q47 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))) q46 2
       have q48 := Tropic.spot_intro q4 q13 13 (Tropic.Op.sub q4 (2 * precision) ceiling) 27 rfl rfl
       have q49 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (2 * precision) ceiling)) (Tropic.Op.leSub q4 (2 * precision) ceiling) ceiling_ge
       have q50 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q48 q49) _ q47
       have q52 := fun (q36 : ¬Tropic.Promo q4 true q9 ceiling) => have q43 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q13 9 ceiling 27 rfl rfl) q36 :); have q44 := (Tropic.Lin.plus _ _ _ _ _ q42 (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 27 9))) q43 :); (Tropic.Lin.finish q4 q13 true q9 true (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.spot_intro q4 q13 6 q9 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 6)) 2))) 2)
                                                       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 7)) 2)))) (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))) (Tropic.Pack.times
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))) 2))) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 27 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))) 2)))
                                                       (Tropic.Lin.plus _ _ _ _ _ q44 _ q50) 3 (@Tropic.checked q4 q13 _ 27 rfl rfl) (Tropic.Step.pos_one q4) :)
       have q53 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q52)
       have q54 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q13 6 q9 27 rfl rfl)
       have q55 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q54)
       have q56 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 8 q10 27 rfl rfl) _ _ (Tropic.spot_intro q4 q13 6 q9 27 rfl rfl) (Classical.byContradiction q32) q30 (Tropic.Mag.twoMark q4 (Scale.v G))
       have q57 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q13 8 q10 27 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q55 _ q56) (@Tropic.checked q4 q13 _ 27 rfl rfl)
       have q60 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q13 _ (@Tropic.Lin.rscale q4 q13 _ _ (@Tropic.spot_intro q4 q13 11 _ 27 rfl rfl) q9 _ (Tropic.spot_intro q4 q13 6 q9 27 rfl rfl) 1 2 (Tropic.Op.castRow q4 2))) _
         (@Tropic.Lin.rzNeg q4 q13 _ (@Tropic.Lin.radd q4 q13 q12 _ (Tropic.spot_intro q4 q13 10 q12 27 rfl rfl) _ _ (Tropic.spot_intro q4 q13 7 precision 27 rfl rfl) _ _ (@Tropic.spot_intro q4 q13 11 _ 27 rfl rfl)
         (@Tropic.Op.subRow q4 _ _)))
       have q62 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) precision q9) (Iff.refl (¬Grow (Scale.v G) precision 1)) l
       have q65 := fun (q61 : Tropic.Cmp q4 q25 precision q9) => have q63 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 7 precision 27 rfl rfl) _ _ (Tropic.spot_intro q4 q13 6 q9 27 rfl rfl) q61 (Tropic.Step.cmp_z _ _ _ _ q62)
         (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q13 6 q9 27 rfl rfl) _ _ (Tropic.spot_intro q4 q13 7 precision 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) l) q33 _ q63
         (@Tropic.checked q4 q13 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q64 :)
       have q66 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q13 6 q9 27 rfl rfl) q65
       have q67 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) q66 2
       have q72 := fun (q59 : ¬Tropic.Cmp q4 q25 precision q12) => have q68 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q13 10 q12 27 rfl rfl) q59 :); have q69 := (Tropic.Lin.plus _ _ _ _ _ q67 (Tropic.Pack.spot
         (Nat.pow 27 10)) q68 :); have q70 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false precision _ q60) _ q69 :);
         (Tropic.Lin.finish q4 q13 false precision true (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.spot_intro q4 q13 7 precision 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
            (Tropic.Pack.spot (Nat.pow 27 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 6)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot
            (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) 2) (Tropic.Pack.spot (Nat.pow 27 10)))) q70 0
            (@Tropic.checked q4 q13 _ 27 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q62) :)
       have q73 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 7 precision 27 rfl rfl) _ _ (Tropic.spot_intro q4 q13 10 q12 27 rfl rfl) (Classical.byContradiction q72) (Tropic.Step.cmp_z _ _ _ _ q62) (Tropic.Mag.twoMark q4
         (Scale.v G))
       have q77 := fun (q75 : ¬Tropic.Good q4 true false q9) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q75)
       have q78 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q4 q13 6 q9 27 rfl rfl) (Classical.byContradiction q77)
       have q79 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 6)) q78 4
       have q80 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q13 _ q12 _ (Tropic.Lin.rzPlus _ _ _ q40 _ q41)) _ q79
       have q85 := fun (q83 : Tropic.Good q4 true false q12) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q72) (Tropic.Step.cmp_z _ _ _ _ q62) (Tropic.Step.sign_zero _ _ q83 q45)
       have q87 := fun (q74 : ¬Tropic.Cmp q4 q25 q12 ceiling) => have q81 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q13 9 ceiling 27 rfl rfl) q74 :); have q82 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 27 9))) q81 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))) (@Tropic.Lin.ofGood q4 q13 _ q12 _ _ _ q48 q49) :);
         (Tropic.Lin.finish q4 q13 true q12 false (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.spot_intro q4 q13 10 q12 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
            (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 6)) 2))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 12)) 1) (Tropic.Pack.swap
            (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 7)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot
            (Nat.pow 27 12)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))) 2))) (Tropic.Pack.times
            (Tropic.Pack.spot (Nat.pow 27 6)) 4)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))))) (Tropic.Lin.plus _ _ _ _ _ q80 _ q82) 1
            (@Tropic.checked q4 q13 _ 27 rfl rfl) q85 :)
       have q88 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q72) (Tropic.Step.cmp_z _ _ _ _ q62)
       have q89 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 10 q12 27 rfl rfl) _ _ (Tropic.spot_intro q4 q13 9 ceiling 27 rfl rfl) (Classical.byContradiction q87) q88 (Tropic.Mag.twoMark q4 (Scale.v G))
       have q92 := fun (q35 : Tropic.Cmp q4 q2 ceiling q9) => have q58 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 9 ceiling 27 rfl rfl) _ _ (Tropic.spot_intro q4 q13 6 q9 27 rfl rfl) q35
         (Tropic.Step.cmp_link _ q25 _ _ q53 q33) q57 :); have q90 := (Tropic.Mag.plus _ _ _ _ q58 _ (Tropic.Mag.plus _ _ _ _ q73 _ q89) :); have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q13 6 q9 27 rfl rfl) _ _
         (Tropic.spot_intro q4 q13 7 precision 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) l) q33 _ q90 (@Tropic.checked q4 q13 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q91 :)
       have q93 := @Iff.mpr _ (¬Tropic.Cmp q4 q2 ceiling q9) (Iff.refl (¬Grow q2 ceiling 1)) q92
       have q98 := fun (q96 : Tropic.Good q4 false false q8) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q96)
       have q105 := Tropic.Lin.ofGood _ _ false q5 false _ _ (Tropic.spot_intro q4 q13 4 q6 27 rfl rfl) rfl
       have q109 := Tropic.checked q4 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 2)) 1))) 27 rfl rfl
       have q121 := fun (q1 : ¬Guarded q2) => have q95 := (fun (q34 : ¬Tropic.Cmp q4 q5 precision q9) => have q94 := (@And.intro (Thin q2) (Much q5 1 precision) q93 (@Iff.mpr _ _ (@Iff.refl _) q34) :); (q1 q94 :) :); have q103 := (fun
         (q26 : Tropic.Cmp q4 q25 q8 q9) => have q99 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 5 q8 27 rfl rfl) _ _ (Tropic.spot_intro q4 q13 6 q9 27 rfl rfl) q26 q98 (Tropic.Mag.twoMark q4 (Scale.v G)) :);
         have q100 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q13 5 q8 27 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q55 _ q99) (@Tropic.checked q4 q13 _ 27 rfl rfl) :); have q101 := (Tropic.Mag.weak _ _ _ _ _ _
         (Tropic.spot_intro q4 q13 7 precision 27 rfl rfl) _ _ (Tropic.spot_intro q4 q13 6 q9 27 rfl rfl) (Classical.byContradiction q95) (Tropic.Step.cmp_z _ _ _ _ q62) q100 :); have q102 := (Tropic.Mag.forceOut _ _ _ _ _ _
         (Tropic.spot_intro q4 q13 6 q9 27 rfl rfl) _ _ (Tropic.spot_intro q4 q13 7 precision 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) l) q33 _ q101 (@Tropic.checked q4 q13 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q102 :) :);
         have q104 := (Tropic.Step.cmp_link _ q25 _ _ (Tropic.Step.cost_ub _ _ q103) q98 :); have q111 := (fun (q24 : ¬Tropic.Cmp q4 q25 q5 q7) => have q106 := (Tropic.Lin.ofSmall _ _ false _ false _ _
         (Tropic.spot_intro q4 q13 3 q7 27 rfl rfl) q24 :); have q107 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 4)) q105 (Tropic.Pack.spot (Nat.pow 27 3)) q106 :); have q108 := (Tropic.Lin.plus _ _ _ _ _
         (@Tropic.Lin.ofZero q4 q13 _ q5 _ (Tropic.Lin.rzNeg _ _ _ q16)) _ q107 :); (Tropic.Lin.finish q4 q13 false q5 false (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.spot_intro q4 q13 2 q5 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot
         (Nat.pow 27 3)))) q108 0 q109 q104 :) :); have q113 := (fun (q23 : ¬Tropic.Good q4 false false (Tropic.Op.sub q4 q5 q2)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q111) q104 (Tropic.Op.maxComp q4 q2 q6 q23) :);
         have q114 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q113) :); have q115 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))) q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))
         (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q14 q114) :); have q119 := (fun (q116 : Tropic.Good q4 true true q7) => have q117 := (Tropic.Step.sign_zero _ q7 (Tropic.Op.maxY q4 q2 q6) q116 :); (Tropic.Step.cmp_link _ _ _ _
         (Classical.byContradiction q111) q104 q117 :) :); (Tropic.Lin.finish q4 q13 true q7 true (Tropic.Pack.spot (Nat.pow 27 3)) (@Tropic.spot_intro _ _ 3 _ 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.swap
                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))))) (Tropic.Pack.spot
                                                              (Nat.pow 27 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))))
                                                              (Tropic.Lin.plus _ _ _ _ _ q20 _ q115) 0 (@Tropic.checked q4 q13 _ 27 rfl rfl) q119 :)
       exact Classical.byContradiction q121)
    · (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1
       let q2 := heval μ fun i => ω.eval (ieval r i)
       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
       let q6 := mass μ
       let q7 := Tropic.Step.zero q5
       have q9 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q7 q6) pos (Tropic.Step.of_zero q5 q6 true q3)
       let q10 := Tropic.Step.one q5
       have q11 := Tropic.Step.cmp_link q5 (Scale.v G) q6 q10 (@Scale.mod_mass _ _ _ qi1) q9
       let q13 := max q2 0
       let q17 := ω.eval (ieval r j)
       have q18 := @Iff.mp _ (¬Tropic.Cmp q5 q17 ceiling q10) (@Iff.refl _) (And.left (Safe.guard (h _ hj) l _ hw))
       let q20 := Tropic.Step.two q5
       let q21 := Tropic.Step.cost q5 q2
       let q23 := Tropic.Step.cost q5 q13
       let q24 := ω.eval (ieval r i)
       let q25 := max q24 0
       have q26 := @Iff.mp _ (¬Tropic.Cmp q5 q25 precision q10) (@Iff.refl _) (And.right (Safe.guard (h _ hi) l _ hw))
       let q29 := max q17 0
       let q30 := Tropic.Op.sub q5 q13 q7
       have q31 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q32 := Tropic.Op.sub q5 2 precision
       let q33 := Tropic.Op.sub q5 q13 q2
       let q34 : (Tropic.Basis q5) := { base := 27, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q23) (Tropic.fork q5 1 (fun h => q10) fun h => q13)) (Tropic.fork q5 3 (fun h => q6)
                                          (Tropic.fork q5 4 (fun h => q17) fun h => q6 * q17))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 q29) (Tropic.fork q5 7 (fun h => q29) fun h => q30)) (Tropic.fork q5 9
                                          (fun h => precision) (Tropic.fork q5 10 (fun h => q21) fun h => q2)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => ceiling) (Tropic.fork q5 13 (fun h => q32) fun h => q7))
         (Tropic.fork q5 15 (fun h => q33) (Tropic.fork q5 16 (fun h => Tropic.Op.sub q5 (q6 * q24) q2) fun h => q6 * q24))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => 2) (Tropic.fork q5 19 (fun h => 2 * precision) fun h =>
         Tropic.Op.sub q5 (2 * precision) ceiling)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => q24) fun h => Tropic.Step.cost q5 q24) (Tropic.fork q5 23 (fun h => Tropic.Op.sub q5 q2 (q6 * q17)) fun h => Tropic.Op.sub q5 q29 q17)))) }
       have q35 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q34 1 q10 27 rfl rfl)
       have q36 := Tropic.Mag.ofUnit _ _ q24 _ (Tropic.Mag.negUnit _ _ _ q35)
       have q39 := fun (q37 : Tropic.Good q5 false false q21) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q37)
       have q43 := @Iff.mp _ (¬Tropic.Cmp q5 q24 ceiling q10) (@Iff.refl _) (@And.left _ _ (Safe.guard (h _ hi) l _ hw))
       have q44 := Tropic.checked q5 q34 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 27 12))))) 27 rfl rfl
       have q50 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) precision q10) (Iff.refl (¬Grow (Scale.v G) precision 1)) l
       have q51 := Tropic.Mag.ofUnit _ _ q25 _ (Tropic.Mag.negUnit _ _ _ q35)
       have q54 := fun (q52 : Tropic.Good q5 false false q23) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q52)
       have q63 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q34 15 q33 27 rfl rfl) _ _ (Tropic.spot_intro q5 q34 11 q2 27 rfl rfl) _ _ (Tropic.spot_intro q5 q34 2 q13 27 rfl rfl) (Tropic.Op.subRow q5 q13 q2)
       have q64 := Tropic.Lin.rzPlus _ _ _ q63 _ (@Tropic.Lin.rzNeg q5 q34 _ (@Tropic.Lin.radd q5 q34 q30 _ (Tropic.spot_intro q5 q34 8 q30 27 rfl rfl) q7 _ (@Tropic.spot_intro q5 q34 14 q7 27 rfl rfl) q13 _
         (Tropic.spot_intro q5 q34 2 q13 27 rfl rfl) (@Tropic.Op.subRow q5 q13 q7)))
       have q65 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q7)
       have q66 := Tropic.Lin.ofGood _ _ _ q30 _ _ _ (Tropic.spot_intro q5 q34 14 q7 27 rfl rfl) q65
       have q67 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q30 _ q64) (Tropic.Pack.spot (Nat.pow 27 14)) q66
       have q71 := Tropic.Lin.ofZero _ _ false q13 _ (@Tropic.Lin.rzNeg q5 q34 _ (@Tropic.Lin.radd q5 q34 q30 _ (Tropic.spot_intro q5 q34 8 q30 27 rfl rfl) q7 _ (Tropic.spot_intro q5 q34 14 q7 27 rfl rfl) q13 _
         (Tropic.spot_intro q5 q34 2 q13 27 rfl rfl) (@Tropic.Op.subRow q5 q13 q7)))
       have q72 := Tropic.Lin.ofGood _ _ false q13 false _ _ (Tropic.spot_intro q5 q34 14 q7 27 rfl rfl) rfl
       have q99 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q34 0 q23 27 rfl rfl) (Tropic.Mag.rootMark q5 q13)
       have q101 := Tropic.Lin.ofZero _ _ true q30 _ (@Tropic.Lin.rzNeg q5 q34 _ (@Tropic.Lin.radd q5 q34 q30 _ (Tropic.spot_intro q5 q34 8 q30 27 rfl rfl) q7 _ (Tropic.spot_intro q5 q34 14 q7 27 rfl rfl) q13 _
         (Tropic.spot_intro q5 q34 2 q13 27 rfl rfl) (@Tropic.Op.subRow q5 q13 q7)))
       have q106 := Tropic.Lin.ofZero _ _ false q2 _ (@Tropic.Lin.rzPlus q5 q34 _ (@Tropic.Lin.rzNeg q5 q34 _ q63) _ (@Tropic.Lin.radd q5 q34 q30 _ (Tropic.spot_intro q5 q34 8 q30 27 rfl rfl) q7 _
         (Tropic.spot_intro q5 q34 14 q7 27 rfl rfl) q13 _ (Tropic.spot_intro q5 q34 2 q13 27 rfl rfl) (@Tropic.Op.subRow q5 q13 q7)))
       have q107 := Tropic.Lin.ofGood _ _ false q2 true _ _ (Tropic.spot_intro q5 q34 14 q7 27 rfl rfl) rfl
       have q108 := Tropic.Lin.plus _ _ _ _ _ q106 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14))) q107
       have q115 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q34 _ q63) _ (@Tropic.Lin.rzPlus q5 q34 _ (@Tropic.Lin.radd q5 q34 q30 _ (Tropic.spot_intro q5 q34 8 q30 27 rfl rfl) q7 _ (Tropic.spot_intro q5 q34 14 q7 27 rfl rfl) q13 _
         (Tropic.spot_intro q5 q34 2 q13 27 rfl rfl) (@Tropic.Op.subRow q5 q13 q7)) _ (@Tropic.Lin.radd q5 q34 _ _ (@Tropic.spot_intro q5 q34 16 _ 27 rfl rfl) q2 _ (Tropic.spot_intro q5 q34 11 q2 27 rfl rfl) _ _
         (@Tropic.spot_intro q5 q34 17 _ 27 rfl rfl) (@Tropic.Op.subRow q5 _ q2)))
       have q116 := Tropic.Step.of_zero _ _ true (@Eq.refl (Obj.El (fixed ℝ)) q7)
       have q117 := Tropic.Lin.ofGood _ _ _ q33 _ _ _ (Tropic.spot_intro q5 q34 14 q7 27 rfl rfl) q116
       have q118 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q33 _ q115) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14))) q117
       have q123 := Tropic.spot_intro q5 q34 16 (Tropic.Op.sub q5 (q6 * q24) q2) 27 rfl rfl
       have q124 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (q6 * q24) q2)) (@Tropic.Op.leSub q5 _ q2) (@And.left _ _ b)
       let q135 := Tropic.Mag.join q5 (Scale.v G) q24
       have q136 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q5 q135)
       have q137 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q34 22 _ 27 rfl rfl) q136
       have q144 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q135)
       have q145 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q34 3 q6 27 rfl rfl) _ _ (Tropic.spot_intro q5 q34 1 q10 27 rfl rfl) (@Scale.mod_mass _ _ _ qi1) q9 q144
       have q150 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q34 _ (@Tropic.Lin.rscale q5 q34 _ _ (@Tropic.spot_intro q5 q34 18 _ 27 rfl rfl) q10 _ (Tropic.spot_intro q5 q34 1 q10 27 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2))) _
         (@Tropic.Lin.rzNeg q5 q34 _ (@Tropic.Lin.radd q5 q34 q32 _ (Tropic.spot_intro q5 q34 13 q32 27 rfl rfl) _ _ (Tropic.spot_intro q5 q34 9 precision 27 rfl rfl) _ _ (@Tropic.spot_intro q5 q34 18 _ 27 rfl rfl)
         (@Tropic.Op.subRow q5 _ _)))
       have q153 := fun (q151 : Tropic.Cmp q5 q20 precision q10) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q5 q34 q25 q25 q10 _ (Tropic.spot_intro q5 q34 1 q10 27 rfl rfl) _ _ (Tropic.spot_intro q5 q34 9 precision 27 rfl rfl) q26 q11 _
         (@Tropic.Mag.weak q5 q34 q25 q20 _ _ (Tropic.spot_intro q5 q34 9 precision 27 rfl rfl) q10 _ (Tropic.spot_intro q5 q34 1 q10 27 rfl rfl) q151 (Tropic.Step.cmp_z _ _ _ _ q50) (Tropic.Mag.twoMark q5 q25))
         (@Tropic.checked q5 q34 _ 27 rfl rfl))
       have q154 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q34 1 q10 27 rfl rfl) q153
       have q155 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))) q154 2
       have q160 := fun (q149 : ¬Tropic.Cmp q5 q20 precision q32) => have q156 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q34 13 q32 27 rfl rfl) q149 :); have q157 := (Tropic.Lin.plus _ _ _ _ _ q155 (Tropic.Pack.spot
         (Nat.pow 27 13)) q156 :); have q158 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false precision _ q150) _ q157 :);
         (Tropic.Lin.finish q5 q34 false precision true (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.spot_intro q5 q34 9 precision 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
            (Tropic.Pack.spot (Nat.pow 27 18)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot
            (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))) 2) (Tropic.Pack.spot (Nat.pow 27 13)))) q158 0
            (@Tropic.checked q5 q34 _ 27 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q50) :)
       have q161 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q34 9 precision 27 rfl rfl) _ _ (Tropic.spot_intro q5 q34 13 q32 27 rfl rfl) (Classical.byContradiction q160) (Tropic.Step.cmp_z _ _ _ _ q50) (Tropic.Mag.twoMark q5 q135)
       have q163 := Tropic.spot_intro q5 q34 19 (2 * precision) 27 rfl rfl
       have q164 := Tropic.Op.scaleMul q5 2 precision (2 * precision) 1 2 rfl (Tropic.Op.castRow q5 2)
       have q165 := Tropic.Lin.rscale _ _ _ _ q163 _ _ (Tropic.spot_intro q5 q34 9 precision 27 rfl rfl) _ _ q164
       have q166 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q5 q34 _ (@Tropic.Lin.rscale q5 q34 _ _ (@Tropic.spot_intro q5 q34 18 _ 27 rfl rfl) q10 _ (Tropic.spot_intro q5 q34 1 q10 27 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) 2) _ q165
       have q167 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q34 _ _ (@Tropic.spot_intro q5 q34 20 _ 27 rfl rfl) _ _ (Tropic.spot_intro q5 q34 12 ceiling 27 rfl rfl) _ _ q163 (@Tropic.Op.subRow q5 _ _)) _ (@Tropic.Lin.rzTimes q5 q34 _
         (@Tropic.Lin.radd q5 q34 q32 _ (Tropic.spot_intro q5 q34 13 q32 27 rfl rfl) _ _ (Tropic.spot_intro q5 q34 9 precision 27 rfl rfl) _ _ (@Tropic.spot_intro q5 q34 18 _ 27 rfl rfl) (@Tropic.Op.subRow q5 _ _)) 2)
       have q168 := Tropic.Lin.ofZero _ _ true q32 _ (Tropic.Lin.rzPlus _ _ _ q166 _ q167)
       have q171 := fun (q169 : ¬Tropic.Good q5 true false q10) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q169)
       have q172 := Tropic.Lin.ofGood _ _ _ q32 _ _ _ (Tropic.spot_intro q5 q34 1 q10 27 rfl rfl) (Classical.byContradiction q171)
       have q173 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 1)) q172 4
       have q175 := Tropic.spot_intro q5 q34 20 (Tropic.Op.sub q5 (2 * precision) ceiling) 27 rfl rfl
       have q176 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (2 * precision) ceiling)) (Tropic.Op.leSub q5 (2 * precision) ceiling) ceiling_ge
       have q182 := fun (q179 : Tropic.Good q5 true false q32) => have q180 := (Tropic.Step.sign_zero _ _ q179 (@Iff.mp _ _ (@Tropic.Op.leSub q5 _ _) precision_ge) :);
         (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q160) (Tropic.Step.cmp_z _ _ _ _ q50) q180 :)
       have q184 := fun (q162 : ¬Tropic.Promo q5 true q32 ceiling) => have q174 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q34 12 ceiling 27 rfl rfl) q162 :); have q177 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 27 12))) q174 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 20))) (Tropic.Lin.ofGood _ _ _ q32 _ _ _ q175 q176) :); have q178 := (Tropic.Lin.plus _ _ _ _ _
         (Tropic.Lin.plus _ _ _ _ _ q168 _ q173) _ q177 :); (Tropic.Lin.finish q5 q34 true q32 false (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.spot_intro q5 q34 13 q32 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 18)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                               (Nat.pow 27 1)) 2))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 19)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 9)) 2))))
                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 20)) (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 27 19)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 27 18)))) 2))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 1)) 4)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 20))))) q178 1 (@Tropic.checked q5 q34 _ 27 rfl rfl) q182 :)
       have q185 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q184)
       have q186 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q160) (Tropic.Step.cmp_z _ _ _ _ q50)
       have q187 := Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q5 q34 13 q32 27 rfl rfl) _ _ (Tropic.spot_intro q5 q34 12 ceiling 27 rfl rfl) q185 q186 (Tropic.Mag.twoMark q5 q135)
       let q228 := Tropic.Mag.join q5 (Scale.v G) q29
       have q232 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q34 _ (@Tropic.Lin.radd q5 q34 q30 _ (Tropic.spot_intro q5 q34 8 q30 27 rfl rfl) q7 _ (Tropic.spot_intro q5 q34 14 q7 27 rfl rfl) q13 _
         (Tropic.spot_intro q5 q34 2 q13 27 rfl rfl) (@Tropic.Op.subRow q5 q13 q7))) _ (@Tropic.Lin.radd q5 q34 _ _ (@Tropic.spot_intro q5 q34 23 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q5 q34 5 _ 27 rfl rfl) q2 _
         (Tropic.spot_intro q5 q34 11 q2 27 rfl rfl) (@Tropic.Op.subRow q5 q2 _))
       have q233 := Tropic.Lin.ofZero _ _ true q30 _ (Tropic.Lin.rzPlus _ _ _ q63 _ q232)
       have q234 := Tropic.Lin.plus _ _ _ _ _ q233 (Tropic.Pack.spot (Nat.pow 27 14)) q66
       have q241 := Tropic.spot_intro q5 q34 23 (Tropic.Op.sub q5 q2 (q6 * q17)) 27 rfl rfl
       have q242 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (q6 * q17))) (@Tropic.Op.leSub q5 q2 _) (@And.right _ _ b)
       have q249 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q5 q228)
       have q250 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q34 6 _ 27 rfl rfl) q249
       have q253 := Tropic.Lin.ofZero _ _ true q17 _ (@Tropic.Lin.rzNeg q5 q34 _ (@Tropic.Lin.radd q5 q34 _ _ (@Tropic.spot_intro q5 q34 24 _ 27 rfl rfl) q17 _ (Tropic.spot_intro q5 q34 4 q17 27 rfl rfl) q29 _
         (Tropic.spot_intro q5 q34 7 q29 27 rfl rfl) (@Tropic.Op.subRow q5 q29 q17)))
       have q255 := Tropic.Lin.ofGood _ _ true q17 false _ _ (@Tropic.spot_intro q5 q34 24 _ 27 rfl rfl) (Tropic.Op.maxX q5 q17 q7)
       have q260 := fun (q258 : ¬Tropic.Good q5 true false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q7 q6) pos (Tropic.Step.sign_cover _ _ q258)
       have q271 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q228)
       have q272 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q34 3 q6 27 rfl rfl) _ _ (Tropic.spot_intro q5 q34 1 q10 27 rfl rfl) (@Scale.mod_mass _ _ _ qi1) q9 q271
       have q276 := Tropic.checked q5 q34 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 14))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 14)) (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 2)) 1))) 27 rfl rfl
       have q285 := Tropic.checked q5 q34 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 27 9))))) 27 rfl rfl
       have q288 := fun (q1 : ¬Guarded q2) => have q97 := (fun (q19 : Tropic.Cmp q5 q20 q21 q10) => have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q34 10 q21 27 rfl rfl) _ _
         (Tropic.spot_intro q5 q34 1 q10 27 rfl rfl) q19 q39 (Tropic.Mag.twoMark q5 q24) :); have q41 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 10 q21 27 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q36 _ q40)
         (@Tropic.checked q5 q34 _ 27 rfl rfl) :); have q46 := (fun (q28 : Tropic.Cmp q5 q2 ceiling q10) => have q42 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q34 12 ceiling 27 rfl rfl) _ _
         (Tropic.spot_intro q5 q34 1 q10 27 rfl rfl) q28 (Tropic.Step.cmp_z _ _ _ _ q18) q41 :); have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q34 1 q10 27 rfl rfl) _ _
         (Tropic.spot_intro q5 q34 12 ceiling 27 rfl rfl) q43 q11 _ q42 q44 :); (Tropic.Mag.finish _ _ q45 :) :); have q47 := (@Iff.mpr _ (¬Tropic.Cmp q5 q2 ceiling q10) (Iff.refl (¬Grow q2 ceiling 1)) q46 :); have q49 := (fun
         (q27 : ¬Tropic.Cmp q5 q13 precision q10) => have q48 := (@And.intro (Thin q2) (Much q13 1 precision) q47 (@Iff.mpr _ _ (@Iff.refl _) q27) :); (q1 q48 :) :); have q59 := (fun (q22 : Tropic.Cmp q5 q20 q23 q10) =>
         have q55 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q34 0 q23 27 rfl rfl) _ _ (Tropic.spot_intro q5 q34 1 q10 27 rfl rfl) q22 q54 (Tropic.Mag.twoMark q5 q25) :); have q56 := (Tropic.Mag.forceMark _ _ _ _ _
         (Tropic.spot_intro q5 q34 0 q23 27 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q51 _ q55) (@Tropic.checked q5 q34 _ 27 rfl rfl) :); have q57 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q34 9 precision 27 rfl rfl) _ _
         (Tropic.spot_intro q5 q34 1 q10 27 rfl rfl) (Classical.byContradiction q49) (Tropic.Step.cmp_z _ _ _ _ q50) q56 :); have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q10 27 rfl rfl) _ _
         (@Tropic.spot_intro q5 _ 9 _ 27 rfl rfl) q26 q11 _ q57 (@Tropic.checked q5 q34 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q58 :) :); have q60 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q34 10 q21 27 rfl rfl) _
         (@Tropic.Mag.plus q5 q34 q20 _ (@Tropic.Mag.ofUnit q5 q34 q20 _ (Tropic.Mag.negUnit _ _ _ q35)) _ (@Tropic.Mag.weak q5 q34 q20 q20 q21 _ (Tropic.spot_intro q5 q34 10 q21 27 rfl rfl) q10 _
         (Tropic.spot_intro q5 q34 1 q10 27 rfl rfl) q19 q39 (@Tropic.Mag.rootMark q5 q20))) (@Tropic.checked q5 q34 _ 27 rfl rfl) :); have q61 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q34 10 q21 27 rfl rfl) q60 :);
         have q75 := (Tropic.Step.cmp_link _ q20 _ _ (Tropic.Step.cost_ub _ _ q59) q54 :); have q77 := (fun (q70 : ¬Tropic.Cmp q5 q20 q13 q30) => have q73 := (Tropic.Lin.ofSmall _ _ false _ false _ _
         (Tropic.spot_intro q5 q34 8 q30 27 rfl rfl) q70 :); have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 14)) q72 (Tropic.Pack.spot (Nat.pow 27 8)) q73 :); (Tropic.Lin.finish q5 q34 false q13 false (Tropic.Pack.spot
         (Nat.pow 27 2)) (Tropic.spot_intro q5 q34 2 q13 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 14))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 14)) (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Lin.plus _ _ _ _ _ q71 _ q74) 0 (@Tropic.checked q5 q34 _ 27 rfl rfl) q75 :) :); have q79 := (fun
         (q69 : ¬Tropic.Good q5 false false q33) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q77) q75 (Tropic.Op.maxComp q5 q2 q7 q69) :); have q80 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q79) :);
         have q81 := (Tropic.Lin.ofGood _ _ _ q30 _ _ _ (Tropic.spot_intro q5 q34 15 q33 27 rfl rfl) q80 :); have q86 := (fun (q83 : Tropic.Good q5 true true q30) => have q84 := (Tropic.Step.sign_zero _ q30 (Tropic.Op.maxY q5 q2 q7) q83 :);
         (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q77) q75 q84 :) :); have q88 := (fun (q62 : ¬Tropic.Promo q5 true q30 q2) => have q68 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
         (Tropic.spot_intro q5 q34 11 q2 27 rfl rfl) q62 :); have q82 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) q68 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))) q81 :);
         (Tropic.Lin.finish q5 q34 true q30 true (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.spot_intro q5 q34 8 q30 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
         (Nat.pow 27 15)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 14)))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))))) (Tropic.Pack.spot (Nat.pow 27 14))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15)))))
         (Tropic.Lin.plus _ _ _ _ _ q67 _ q82) 0 (@Tropic.checked q5 q34 _ 27 rfl rfl) q86 :) :); have q89 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q88) :); have q90 := (Tropic.Step.cmp_link _ _ _ _
         (Classical.byContradiction q77) q75 :); have q91 := (Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q5 q34 11 q2 27 rfl rfl) _ _ (Tropic.spot_intro q5 q34 10 q21 27 rfl rfl) (Tropic.Step.cost_lb q5 q2)
         (Tropic.Step.cmp_link _ q20 _ _ q89 q90) (Tropic.Mag.rootMark q5 q20) :); have q92 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q61 _ q91) _ (@Tropic.Mag.plus q5 q34 q20 _ (@Tropic.Mag.weak q5 q34 q20 q20 q23 _
         (Tropic.spot_intro q5 q34 0 q23 27 rfl rfl) q13 _ (Tropic.spot_intro q5 q34 2 q13 27 rfl rfl) (Tropic.Step.cost_ub _ _ q59) q54 (Tropic.Mag.rootMark q5 q20)) _ (@Tropic.Mag.plus q5 q34 q20 _ (@Tropic.Mag.weak q5 q34 q20 q20 q13 _
         (Tropic.spot_intro q5 q34 2 q13 27 rfl rfl) q30 _ (Tropic.spot_intro q5 q34 8 q30 27 rfl rfl) (Classical.byContradiction q77) q75 (Tropic.Mag.rootMark q5 q20)) _ (@Tropic.Mag.weak q5 q34 q20 q20 q30 _
         (Tropic.spot_intro q5 q34 8 q30 27 rfl rfl) q2 _ (Tropic.spot_intro q5 q34 11 q2 27 rfl rfl) q89 q90 (Tropic.Mag.rootMark q5 q20)))) :); have q93 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q34 0 q23 27 rfl rfl) _ q92
         (@Tropic.checked q5 q34 _ 27 rfl rfl) :); have q94 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q34 0 q23 27 rfl rfl) q93 :); have q95 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q35) _ q94 :);
         have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q10 27 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 0 _ 27 rfl rfl) q59 q11 _ q95 (@Tropic.checked q5 q34 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q96 :) :);
         have q98 := (Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q5 q34 10 q21 27 rfl rfl) _ _ (Tropic.spot_intro q5 q34 11 q2 27 rfl rfl) (Tropic.Step.cost_ub _ _ q97) q39 (Tropic.Mag.twoMark q5 q13) :);
         have q119 := (Tropic.Step.cmp_link _ q20 _ _ (Tropic.Step.cost_ub _ _ q97) q39 :); have q203 := (fun (q109 : Tropic.Cmp q5 q20 q2 q33) => have q120 := (Tropic.Op.maxComp q5 q2 q7 (Tropic.Step.cmp_link _ _ _ _ q109 q119) :);
         have q121 := (Tropic.Lin.ofGood _ _ _ q33 _ _ _ (Tropic.spot_intro q5 q34 8 q30 27 rfl rfl) (Tropic.Step.of_zero _ q30 true q120) :); have q129 := (fun (q127 : Tropic.Good q5 true true q33) =>
         have q128 := (Tropic.Step.sign_zero _ q33 (Tropic.Op.maxX q5 q2 q7) q127 :); (Tropic.Step.cmp_link _ _ _ _ q109 q119 q128 :) :); have q131 := (fun (q114 : ¬Tropic.Promo q5 false q33 (q6 * q24)) =>
         have q122 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q5 q34 17 _ 27 rfl rfl) q114 :); have q125 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 17)) q122 (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 27 16))) (Tropic.Lin.ofGood _ _ _ q33 _ _ _ q123 q124) :); have q126 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) q121 _ q125 :); (Tropic.Lin.finish q5 q34 true q33 true
         (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.spot_intro q5 q34 15 q33 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 15))
         (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 14)))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 16)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 17))))))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 17)) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 27 16)))))) (Tropic.Lin.plus _ _ _ _ _ q118 _ q126) 0 (@Tropic.checked q5 q34 _ 27 rfl rfl) q129 :) :); have q132 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q131) :);
         have q133 := (Tropic.Step.cmp_link _ q20 _ _ q132 (Tropic.Step.cmp_link _ _ _ _ q109 q119) :); have q134 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q34 3 q6 27 rfl rfl) _ _ (Tropic.spot_intro q5 q34 21 q24 27 rfl rfl) _ _
         (@Tropic.spot_intro q5 q34 17 _ 27 rfl rfl) rfl q133 :); have q138 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q135 _ q134) _ q137 :); have q139 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q34 _ _
         (@Tropic.Mag.ofUnit q5 q34 _ _ (Tropic.Mag.negUnit _ _ _ q35)) _ (@Tropic.Mag.weak q5 q34 _ q20 q21 _ (Tropic.spot_intro q5 q34 10 q21 27 rfl rfl) q2 _ (Tropic.spot_intro q5 q34 11 q2 27 rfl rfl) (Tropic.Step.cost_ub _ _ q97) q39
         (@Tropic.Mag.twoMark q5 _))) _ q138 :); have q142 := (fun (q140 : Tropic.Good q5 false false q24) => Tropic.Step.cmp_link _ q20 _ _ q132 (Tropic.Step.cmp_link _ _ _ _ q109 q119) (@Tropic.Step.prod_right q5 q6 q24 _ rfl q140) :);
         have q143 := (Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q5 q34 21 q24 27 rfl rfl) _ _ (@Tropic.spot_intro q5 q34 22 _ 27 rfl rfl) (Tropic.Step.cost_lb q5 q24) q142 (Tropic.Mag.twoMark q5 q135) :);
         have q146 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q143 _ q145) _ (@Tropic.Mag.plus q5 q34 q135 _ (@Tropic.Mag.weak q5 q34 q135 q20 q2 _ (Tropic.spot_intro q5 q34 11 q2 27 rfl rfl) q33 _
         (Tropic.spot_intro q5 q34 15 q33 27 rfl rfl) q109 q119 (Tropic.Mag.twoMark q5 q135)) _ (@Tropic.Mag.weak q5 q34 q135 q20 q33 _ (Tropic.spot_intro q5 q34 15 q33 27 rfl rfl) _ _ (@Tropic.spot_intro q5 q34 17 _ 27 rfl rfl) q132
         (Tropic.Step.cmp_link _ _ _ _ q109 q119) (Tropic.Mag.twoMark q5 q135))) :); have q147 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q34 10 q21 27 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q139 _ q146)
         (@Tropic.checked q5 q34 _ 27 rfl rfl) :); have q191 := (fun (q113 : Tropic.Cmp q5 q2 ceiling q10) => have q148 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q34 12 ceiling 27 rfl rfl) _ _
         (Tropic.spot_intro q5 q34 1 q10 27 rfl rfl) q113 (Tropic.Step.cmp_z _ _ _ _ q18) q147 :); have q188 := (Tropic.Mag.plus _ _ _ _ q148 _ (Tropic.Mag.plus _ _ _ _ q161 _ q187) :); have q189 := (Tropic.Mag.forceOut _ _ _ _ _ _
         (Tropic.spot_intro q5 q34 1 q10 27 rfl rfl) _ _ (Tropic.spot_intro q5 q34 9 precision 27 rfl rfl) q50 q11 _ q188 (@Tropic.checked q5 q34 _ 27 rfl rfl) :); have q190 := (Tropic.Mag.joinOut _ _ _ _ q189
         (@Tropic.Mag.forceOut q5 q34 q135 q24 q10 _ (Tropic.spot_intro q5 q34 1 q10 27 rfl rfl) _ _ (Tropic.spot_intro q5 q34 12 ceiling 27 rfl rfl) q43 q11 _ q148 q44) :); (Tropic.Mag.finish _ _ q190 :) :); have q192 := (@Iff.mpr _
         (¬Tropic.Cmp q5 q2 ceiling q10) (Iff.refl (¬Grow q2 ceiling 1)) q191 :); have q194 := (fun (q112 : ¬Tropic.Cmp q5 q13 precision q10) => have q193 := (@And.intro (Thin q2) (Much q13 1 precision) q192 (@Iff.mpr _ _
         (@Iff.refl _) q112) :); (q1 q193 :) :); have q197 := (fun (q111 : Tropic.Cmp q5 q20 q23 q10) => have q195 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q34 9 precision 27 rfl rfl) _ _
         (Tropic.spot_intro q5 q34 1 q10 27 rfl rfl) (Classical.byContradiction q194) (Tropic.Step.cmp_z _ _ _ _ q50) (@Tropic.Mag.forceMark q5 q34 q25 q13 _ (Tropic.spot_intro q5 q34 0 q23 27 rfl rfl) _ (@Tropic.Mag.plus q5 q34 q25 _ q51 _
         (@Tropic.Mag.weak q5 q34 q25 q20 q23 _ (Tropic.spot_intro q5 q34 0 q23 27 rfl rfl) q10 _ (Tropic.spot_intro q5 q34 1 q10 27 rfl rfl) q111 q54 (Tropic.Mag.twoMark q5 q25))) (@Tropic.checked q5 q34 _ 27 rfl rfl)) :);
         have q196 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q34 1 q10 27 rfl rfl) _ _ (Tropic.spot_intro q5 q34 9 precision 27 rfl rfl) q26 q11 _ q195 (@Tropic.checked q5 q34 _ 27 rfl rfl) :);
         (Tropic.Mag.finish _ _ q196 :) :); have q198 := (Tropic.Step.cmp_link _ q20 _ _ (Tropic.Step.cost_ub _ _ q197) q54 :); have q199 := (fun (q110 : Tropic.Cmp q5 q20 q13 q30) => Tropic.Step.cmp_link _ _ _ _ q110 q198 q120 :);
         have q200 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q34 8 q30 27 rfl rfl) q199 :); have q201 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 14)) q72 (Tropic.Pack.spot (Nat.pow 27 8)) q200 :);
         (Tropic.Lin.finish q5 q34 false q13 false (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.spot_intro q5 q34 2 q13 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8))
         (Tropic.Pack.spot (Nat.pow 27 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 14)) (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Lin.plus _ _ _ _ _ q71 _ q201) 0
         (@Tropic.checked q5 q34 _ 27 rfl rfl) q198 :) :); have q204 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q34 15 q33 27 rfl rfl) q203 :); have q208 := (fun (q105 : ¬Tropic.Cmp q5 q20 q2 q30) =>
         have q205 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q34 8 q30 27 rfl rfl) q105 :); have q206 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 15)) q204 (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 27 8))) q205 :); (Tropic.Lin.finish q5 q34 false q2 true (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.spot_intro q5 q34 11 q2 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8))
         (Tropic.Pack.spot (Nat.pow 27 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 27 8))))) (Tropic.Lin.plus _ _ _ _ _ q108 _ q206) 0 (@Tropic.checked q5 q34 _ 27 rfl rfl) q119 :) :); have q211 := (fun (q104 : Tropic.Good q5 true true q30) => have q209 := (Tropic.Step.sign_zero _ q30
         (Tropic.Op.maxY q5 q2 q7) q104 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q208) q119 q209 :) :); have q213 := (fun (q100 : ¬Tropic.Promo q5 true q30 q13) => have q102 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
         (Tropic.spot_intro q5 q34 2 q13 27 rfl rfl) q100 :); have q103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 14)) q66 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))) q102 :); (Tropic.Lin.finish q5 q34 true q30 true
         (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.spot_intro q5 q34 8 q30 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 14)))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Lin.plus _ _ _ _ _ q101 _ q103) 0
         (@Tropic.checked q5 q34 _ 27 rfl rfl) q211 :) :); have q214 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q213) :); have q215 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q208) q119 :);
         have q216 := (Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q5 q34 2 q13 27 rfl rfl) _ _ (Tropic.spot_intro q5 q34 0 q23 27 rfl rfl) (Tropic.Step.cost_lb q5 q13) (Tropic.Step.cmp_link _ q20 _ _ q214 q215)
         (Tropic.Mag.twoMark q5 q13) :); have q217 := (Tropic.Mag.plus _ _ _ _ q216 _ (@Tropic.Mag.plus q5 q34 q13 _ (@Tropic.Mag.weak q5 q34 q13 q20 q2 _ (Tropic.spot_intro q5 q34 11 q2 27 rfl rfl) q30 _
         (Tropic.spot_intro q5 q34 8 q30 27 rfl rfl) (Classical.byContradiction q208) q119 (Tropic.Mag.twoMark q5 q13)) _ (@Tropic.Mag.weak q5 q34 q13 q20 q30 _ (Tropic.spot_intro q5 q34 8 q30 27 rfl rfl) q13 _
         (Tropic.spot_intro q5 q34 2 q13 27 rfl rfl) q214 q215 (Tropic.Mag.twoMark q5 q13))) :); have q218 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q98 _ q99) _ q217 :); have q219 := (Tropic.Mag.forceMark _ _ _ _ _
         (@Tropic.spot_intro q5 _ 10 _ 27 rfl rfl) _ q218 (@Tropic.checked q5 q34 _ 27 rfl rfl) :); have q223 := (fun (q12 : ¬Tropic.Cmp q5 q13 precision q10) => have q16 := (fun (q14 : ¬Tropic.Cmp q5 q2 ceiling q10) => q1 (@And.intro _ _
         (@Iff.mpr _ _ (@Iff.refl _) q14) (@Iff.mpr _ _ (@Iff.refl _) q12)) :); have q220 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q34 12 ceiling 27 rfl rfl) _ _ (Tropic.spot_intro q5 q34 1 q10 27 rfl rfl)
         (Classical.byContradiction q16) (Tropic.Step.cmp_z _ _ _ _ q18) q219 :); have q221 := (Tropic.Mag.plus _ _ _ _ q220 _ (@Tropic.Mag.plus q5 q34 q13 _ (@Tropic.Mag.weak q5 q34 q13 q20 _ _
         (Tropic.spot_intro q5 q34 9 precision 27 rfl rfl) q32 _ (Tropic.spot_intro q5 q34 13 q32 27 rfl rfl) (Classical.byContradiction q160) (Tropic.Step.cmp_z _ _ _ _ q50) (Tropic.Mag.twoMark q5 q13)) _
         (@Tropic.Mag.weak q5 q34 q13 q20 q32 _ (Tropic.spot_intro q5 q34 13 q32 27 rfl rfl) _ _ (Tropic.spot_intro q5 q34 12 ceiling 27 rfl rfl) q185 q186 (Tropic.Mag.twoMark q5 q13))) :); have q222 := (Tropic.Mag.forceOut _ _ _ _ _ _
         (@Tropic.spot_intro q5 _ 1 q10 27 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 9 _ 27 rfl rfl) q12 q11 _ q221 (@Tropic.checked q5 q34 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q222 :) :); have q227 := (fun
         (q224 : Tropic.Cmp q5 q20 q23 q10) => have q225 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q34 9 precision 27 rfl rfl) _ _ (Tropic.spot_intro q5 q34 1 q10 27 rfl rfl) (Classical.byContradiction q223)
         (Tropic.Step.cmp_z _ _ _ _ q50) (@Tropic.Mag.forceMark q5 q34 q25 q13 _ (Tropic.spot_intro q5 q34 0 q23 27 rfl rfl) _ (@Tropic.Mag.plus q5 q34 q25 _ q51 _ (@Tropic.Mag.weak q5 q34 q25 q20 q23 _
         (Tropic.spot_intro q5 q34 0 q23 27 rfl rfl) q10 _ (Tropic.spot_intro q5 q34 1 q10 27 rfl rfl) q224 q54 (Tropic.Mag.twoMark q5 q25))) (@Tropic.checked q5 q34 _ 27 rfl rfl)) :); have q226 := (Tropic.Mag.forceOut _ _ _ _ _ _
         (Tropic.spot_intro q5 q34 1 q10 27 rfl rfl) _ _ (Tropic.spot_intro q5 q34 9 precision 27 rfl rfl) q26 q11 _ q225 (@Tropic.checked q5 q34 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q226 :) :);
         have q229 := (Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q5 q34 0 q23 27 rfl rfl) _ _ (Tropic.spot_intro q5 q34 2 q13 27 rfl rfl) (Tropic.Step.cost_ub _ _ q227) q54 (Tropic.Mag.twoMark q5 q228) :);
         have q230 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q34 _ _ (Tropic.Mag.negUnit _ _ _ q35)) _ q229 :); have q237 := (fun (q235 : ¬Tropic.Good q5 false false q33) => Tropic.Step.cmp_link _ _ _ _
         (Classical.byContradiction q208) q119 (Tropic.Op.maxComp q5 q2 q7 q235) :); have q238 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q237) :); have q239 := (Tropic.Lin.ofGood _ _ _ q30 _ _ _
         (Tropic.spot_intro q5 q34 15 q33 27 rfl rfl) q238 :); have q246 := (fun (q231 : ¬Tropic.Promo q5 true q30 (q6 * q17)) => have q240 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q5 q34 5 _ 27 rfl rfl) q231 :);
         have q243 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) q240 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 23))) (Tropic.Lin.ofGood _ _ _ q30 _ _ _ q241 q242) :);
         have q244 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))) q239 _ q243 :); (Tropic.Lin.finish q5 q34 true q30 true (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.spot_intro q5 q34 8 q30 27 rfl rfl)
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))
         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 23)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))))) (Tropic.Pack.spot (Nat.pow 27 14))) (Tropic.Pack.plus (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 27 15))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 23)))))) (Tropic.Lin.plus _ _ _ _ _ q234 _ q244) 0
         (@Tropic.checked q5 q34 _ 27 rfl rfl) q211 :) :); have q247 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q246) :); have q248 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q34 3 q6 27 rfl rfl) _ _
         (Tropic.spot_intro q5 q34 4 q17 27 rfl rfl) _ _ (@Tropic.spot_intro q5 q34 5 _ 27 rfl rfl) rfl (Tropic.Step.cmp_link _ q20 _ _ q247 q215) :); have q251 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q228 _ q248) _ q250 :);
         have q263 := (fun (q257 : Tropic.Good q5 true true q17) => have q261 := (Tropic.Step.prod_sign q5 q6 q17 (q6 * q17) rfl false true (Classical.byContradiction q260) q257 :); (Tropic.Step.promo_sign _ _ _ _
         (Classical.byContradiction q246) q261 :) :); have q265 := (fun (q252 : ¬Tropic.Promo q5 true q17 q29) => have q254 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q34 7 q29 27 rfl rfl) q252 :);
         have q256 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) q254 (Tropic.Pack.spot (Nat.pow 27 24)) q255 :); (Tropic.Lin.finish q5 q34 true q17 true (Tropic.Pack.spot (Nat.pow 27 4))
         (Tropic.spot_intro q5 q34 4 q17 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 24)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 27 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.spot (Nat.pow 27 24)))) (Tropic.Lin.plus _ _ _ _ _ q253 _ q256) 0 (@Tropic.checked q5 q34 _ 27 rfl rfl) q263 :) :);
         have q266 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q265) :); have q269 := (fun (q267 : Tropic.Good q5 false false q17) => Tropic.Step.cmp_link _ q20 _ _ q247 q215
         (@Tropic.Step.prod_right q5 q6 q17 _ rfl q267) :); have q270 := (Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q5 q34 7 q29 27 rfl rfl) _ _ (@Tropic.spot_intro q5 q34 6 _ 27 rfl rfl) (Tropic.Step.cost_lb q5 q29)
         (Tropic.Step.cmp_link _ q20 _ _ q266 q269) (Tropic.Mag.twoMark q5 q228) :); have q278 := (fun (q273 : ¬Tropic.Cmp q5 q20 q13 q30) => have q274 := (Tropic.Lin.ofSmall _ _ false _ false _ _
         (Tropic.spot_intro q5 q34 8 q30 27 rfl rfl) q273 :); have q275 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 14)) q72 (Tropic.Pack.spot (Nat.pow 27 8)) q274 :); (Tropic.Lin.finish q5 q34 false q13 false
         (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.spot_intro q5 q34 2 q13 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 14)))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 14)) (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Lin.plus _ _ _ _ _ q71 _ q275) 0 q276
         (Tropic.Step.cmp_link _ q20 _ _ q214 q215) :) :); have q279 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q34 2 q13 27 rfl rfl) _ _ (Tropic.spot_intro q5 q34 8 q30 27 rfl rfl) (Classical.byContradiction q278)
         (Tropic.Step.cmp_link _ q20 _ _ q214 q215) (Tropic.Mag.twoMark q5 q228) :); have q280 := (Tropic.Mag.plus _ _ _ _ q279 _ (@Tropic.Mag.plus q5 q34 q228 _ (@Tropic.Mag.weak q5 q34 q228 q20 q30 _
         (Tropic.spot_intro q5 q34 8 q30 27 rfl rfl) _ _ (@Tropic.spot_intro q5 q34 5 _ 27 rfl rfl) q247 q215 (Tropic.Mag.twoMark q5 q228)) _ (@Tropic.Mag.weak q5 q34 q228 q20 q17 _ (Tropic.spot_intro q5 q34 4 q17 27 rfl rfl) q29 _
         (Tropic.spot_intro q5 q34 7 q29 27 rfl rfl) q266 q269 (Tropic.Mag.twoMark q5 q228))) :); have q281 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q270 _ q272) _ q280 :); have q282 := (Tropic.Mag.plus _ _ _ _
         (Tropic.Mag.plus _ _ _ _ q230 _ q251) _ q281 :); have q283 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q34 0 q23 27 rfl rfl) _ q282 (@Tropic.checked q5 q34 _ 27 rfl rfl) :); have q284 := (Tropic.Mag.weak _ _ _ _ _ _
         (Tropic.spot_intro q5 q34 9 precision 27 rfl rfl) _ _ (Tropic.spot_intro q5 q34 1 q10 27 rfl rfl) (Classical.byContradiction q223) (Tropic.Step.cmp_z _ _ _ _ q50) q283 :); have q286 := (Tropic.Mag.forceOut _ _ _ _ _ _
         (Tropic.spot_intro q5 q34 1 q10 27 rfl rfl) _ _ (Tropic.spot_intro q5 q34 9 precision 27 rfl rfl) q50 q11 _ q284 q285 :); have q287 := (Tropic.Mag.joinOut _ _ _ _ q286 (@Tropic.Mag.forceOut q5 q34 q228 q29 q10 _
         (Tropic.spot_intro q5 q34 1 q10 27 rfl rfl) _ _ (Tropic.spot_intro q5 q34 9 precision 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (Safe.guard (h _ hj) l _ hw))) q11 _ q284 q285) :); (Tropic.Mag.finish _ _ q287 :)
       exact Classical.byContradiction q288)
  const n w := by
    rw [Observer.eval_blend, blend_apply]
    exact heval_congr _ (by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Observer.legal_eval master J) (Plot.app (legal_ieval_const r J) ‹Plot x›))
      (by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval J) (legal_auto Worlds J)) (legal_auto (fixed ℝ) J)) (Plot.app (legal_ieval_const r J) ‹Plot x›)) (legal_auto w J)) fun i hi =>
      (h i hi).const n w

/-! ### Averaging menus -/

def mix (m : I ⟶ᵢ Menu) : Menu :=
  opack (fun s => truthData (∃ r : I ⟶ᵢ Read,
    (∀ i ∈ supp μ, r i ∈ m i) ∧ blend μ r = s))

omit [SlimSupport μ] in
theorem mem_mix {m : I ⟶ᵢ Menu} {s : Read} :
    s ∈ mix μ m ↔ ∃ r : I ⟶ᵢ Read, (∀ i ∈ supp μ, r i ∈ m i) ∧ blend μ r = s := by
  (suffices q0 : ∀ {I : Type u_1} (μ : FMeasure I) {m : I → (World → ℝ) → Prop} {s : World → ℝ}, (fun (s : World → ℝ) => ∃ (r : I → World → ℝ), (∀ i ∈ FMeasure.supp μ, m i (r i)) ∧ (fun (w : World) => μ.eval fun (i : I) =>
     r i w) = s) s ↔ ∃ (r : I → World → ℝ), (∀ i ∈ FMeasure.supp μ, m i (r i)) ∧ (fun (w : World) => μ.eval fun (i : I) => r i w) = s from (by
      set_option backward.isDefEq.respectTransparency false in
      let q8 := GermKit.U.standard Type
      let q13 := fixed Prop
      let q37 := Arr I Read
      have q202 := fun (q1 : ShelfModel.Stage) => have q200 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q198 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → FMeasure (q2 (q4.run i)))
        (q6 : Rep q4.stage μ q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage Type World) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _
        (fixed ℝ) _ (fun i => ℝ) q9 (@Transfer.tr_std q4.stage Type ℝ) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Read _ (fun i =>
        World → ℝ) (@Transfer.Prog.models_empty q4.stage) q11 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q13 _ (fun i => Prop) q12 (@Transfer.tr_std q4.stage Type Prop) :); have q15 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Menu _ (fun i => (World → ℝ) → Prop) q7 q15 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :);
        have q197 := (fun (q18 : Reidx q4.stage) (q19 : (i : ShelfModel.Sample) → q2 (q4.run (q18.run i)) → (World → ℝ) → Prop) (q20 : Rep q18.stage m q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Worlds _ (fun i =>
        World) (@Transfer.Prog.models_empty q18.stage) (@Transfer.tr_std q18.stage Type World) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed ℝ) _ (fun i => ℝ) q21 (@Transfer.tr_std q18.stage Type ℝ) :);
        have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :); have q110 := (fun (q26 : Obj.El Read) (q27 : Reidx q18.stage) (q28 : ShelfModel.Sample → World → ℝ) (q29 : Rep q27.stage q26 q28) =>
        have q30 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run (q18.run (q27.run i)))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q4) q18) q27) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q27.stage) (@Transfer.tr_std q27.stage Type World) :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed ℝ) _ (fun i => ℝ) q31 (@Transfer.tr_std q27.stage Type ℝ) :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q32 :);
        have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Read _ (fun i => World → ℝ) q30 q33 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q34 :); have q108 := (fun (q36 : Obj.El q37)
        (q38 : Reidx q27.stage) (q39 : (i : ShelfModel.Sample) → q2 (q4.run (q18.run (q27.run (q38.run i)))) → World → ℝ) (q40 : Rep q38.stage q36 q39) => have q41 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q18) q27) q38 :);
        have q73 := (fun (q42 : Obj.El I) (q43 : Reidx q38.stage) (q44 : (i : ShelfModel.Sample) → q2 (q4.run (q18.run (q27.run (q38.run (q43.run i)))))) (q45 : Rep q43.stage q42 q44) => have q46 := (Rep.reidx (@Rep.reidx _ _ _ μ _
        (@Rep.reidx _ _ _ μ _ (@Rep.reidx _ _ _ μ q5 q6 q18) q27) q38) q43 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run (q18.run (q27.run (q38.run
        (q43.run i)))))) (@Transfer.Prog.models_empty q43.stage) (@Rep.reidx _ _ _ I _ q41 q43) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure I) _ μ _ (fun i => q5 (q18.run (q27.run (q38.run
        (q43.run i))))) q47 q46 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (@supp._proof_1 I μ) _ q48 :); have q50 := (@Transfer.Prog.models_push q43.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) (HFinset I)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) (supp μ) (fun i => ⟨PUnit.unit, q2 (q4.run (q18.run (q27.run (q38.run (q43.run i)))))⟩) (fun i => FMeasure.supp (q5 (q18.run
        (q27.run (q38.run (q43.run i)))))) q47 q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q42 _ q44 q50 q45 :); have q52 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q51 :);
        have q53 := (@ieval._proof_1 Read q13 (ieval m q42) (ieval q36 q42) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q43.stage)
        (@Transfer.tr_std q43.stage Type World) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed ℝ) _ (fun i => ℝ) q54 (@Transfer.tr_std q43.stage Type ℝ) :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty q43.stage) q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q13 _
        (fun i => Prop) q57 (@Transfer.tr_std q43.stage Type Prop) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Menu _ (fun i => (World → ℝ) → Prop) q47 (@Transfer.Prog.rep_readType _ _ _ _ _ q58) :);
        have q60 := (Rep.reidx (@Rep.reidx _ _ _ m _ (@Rep.reidx _ _ _ m q19 q20 q27) q38) q43 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I Menu) _ m _ (fun i => q19 (q27.run (q38.run (q43.run i)))) q59 q60 :);
        have q62 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q42 _ q44 q61 q45 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I Menu m q42) _ q62 :); have q64 := (@Transfer.Prog.models_push q43.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Read q13) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty Read) q13)
        (ieval m q42) (fun i => ⟨⟨PUnit.unit, World → ℝ⟩, Prop⟩) (fun i => q19 (q27.run (q38.run (q43.run i))) (q44 i)) q58 q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Read _ (fun i => World → ℝ) q47 q56 :);
        have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q37 _ q36 _ (fun i => q39 (q43.run i)) q65 (Rep.reidx q40 q43) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q42 _ q44 q66 q45 :);
        have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I Read q36 q42) _ q67 :); have q69 := (@Transfer.Prog.models_push q43.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) Read
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Read q13) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q8 Transfer.Prog.empty Read) q13) (ieval m q42)) (ieval q36 q42) (fun i => ⟨⟨⟨PUnit.unit, World → ℝ⟩, Prop⟩, q19 (q27.run (q38.run (q43.run i))) (q44 i)⟩) (fun i => q39 (q43.run i) (q44 i)) q64 q68 :);
        have q70 := (Transfer.Prog.models_push _ (fun ρ => Prop) q13 _ (ieval (ieval m q42) (ieval q36 q42)) _ (fun i => q19 (q27.run (q38.run (q43.run i))) (q44 i) (q39 (q43.run i) (q44 i))) (@Transfer.Prog.models_empty q43.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q53 _ q69) :); have q71 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q70 :); (Transfer.tr_arrow _ (ieval q36 q42 ∈ ieval m q42) _ _ q52 q71 :) :); have q74 := (Transfer.tr_all _ _ (fun i =>
        i ∈ supp μ → ieval q36 i ∈ ieval m i) (fun i i_1 => i_1 ∈ FMeasure.supp (q5 (q18.run (q27.run (q38.run i)))) → q19 (q27.run (q38.run i)) i_1 (q39 i i_1)) q41 q73 :); have q102 := (fun (q75 : ShelfModel.Stage) => have q100 := (fun
        (q76 : ShelfModel.Sample → Type u_1) (q77 : Rep q75 I q76) => have q98 := (fun (q78 : Reidx q75) (q79 : (i : ShelfModel.Sample) → FMeasure (q76 (q78.run i))) (q80 : Rep q78.stage μ q79) => have q81 := (Transfer.Prog.models_push _
        (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q76 (q78.run i)) (@Transfer.Prog.models_empty q78.stage) (Rep.reidx q77 q78) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Worlds _ (fun i =>
        World) (@Transfer.Prog.models_empty q78.stage) (@Transfer.tr_std q78.stage Type World) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed ℝ) _ (fun i => ℝ) q82 (@Transfer.tr_std q78.stage Type ℝ) :);
        have q84 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Read _ (fun i => World → ℝ) q81 q84 :); have q86 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q85 :); have q97 := (fun (q87 : Reidx q78.stage) (q88 : (i : ShelfModel.Sample) → q76 (q78.run (q87.run i)) → World → ℝ) (q89 : Rep q87.stage q36 q88) => have q90 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
        (GermKit.U.standard (Type u_1)) _ I _ (fun i => q76 (q78.run (q87.run i))) (@Transfer.Prog.models_empty q87.stage) (Rep.reidx (Rep.reidx q77 q78) q87) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2)
        (HMeasure I) _ μ _ (fun i => q79 (q87.run i)) q90 (Rep.reidx q80 q87) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → World → ℝ) q37 _ q36 _ q88 q91 q89 :); have q93 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q8 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q87.stage) (@Transfer.tr_std q87.stage Type World) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed ℝ) _ (fun i => ℝ) q93
        (@Transfer.tr_std q87.stage Type ℝ) :); have q95 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q94 :); have q96 := (Transfer.Prog.fits _ (fun ρ => World → ℝ) (fun ρ w => ρ.1.2.eval fun i =>
        ρ.2 i w) _ Read _ q92 q95 :); (Transfer.doneBase q87.stage _ q96 :) :); (Transfer.discharge _ _ q37 _ _ q86 q97 :) :); (Transfer.discharge _ _ (HMeasure I) _ _ (@Transfer.Prog.rep_readType q75 _ _ _ _ (@Transfer.Prog.models_push q75
        (PUnit.{1}) _ _ _ I _ q76 (@Transfer.Prog.models_empty q75) q77)) q98 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q75 (Type (u_1 + 1)) (Type u_1)) q100 :) :); have q103 := (Transfer.Prog.models_push _ (fun ρ =>
        Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run (q18.run (q27.run (q38.run i))))) (@Transfer.Prog.models_empty q38.stage) q41 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2)
        (HMeasure I) _ μ _ (fun i => q5 (q18.run (q27.run (q38.run i)))) q103 (Rep.reidx (Rep.reidx (Rep.reidx q6 q18) q27) q38) :); have q105 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → World → ℝ) q37 _ q36 _ q39 q104 q40 :);
        have q106 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q102) _ q105 :); have q107 := (Transfer.tr_eq _ _ (blend μ q36) _ _ _ q106 (Rep.reidx q29 q38) :); (Transfer.tr_and _ _ _ _ q74 q107 :) :);
        have q109 := (@Transfer.tr_ex q27.stage q37 (fun i => q2 (q4.run (q18.run (q27.run i))) → World → ℝ) (fun r => (∀ i ∈ supp μ, ieval r i ∈ ieval m i) ∧ blend μ r = q26) (fun i r => (∀ i_1 ∈ FMeasure.supp (q5 (q18.run
        (q27.run i))), q19 (q27.run i) i_1 (r i_1)) ∧ (fun w => (q5 (q18.run (q27.run i))).eval fun i => r i w) = q28 i) q35 q108 :); (Transfer.rep_truthData _ _ q109 :) :); have q111 := (opack_rep Read _ (fun s => truthData
        (∃ r, (∀ i ∈ supp μ, ieval r i ∈ ieval m i) ∧ blend μ r = s)) _ _ (fun (i : ShelfModel.Sample) (s : World → ℝ) => ∃ (r : q2 (q4.run (q18.run i)) → World → ℝ), (∀ i_1 ∈ FMeasure.supp (q5 (q18.run i)), q19 i i_1 (r i_1)) ∧ (fun
        (w : World) => (q5 (q18.run i)).eval fun (i : q2 (q4.run (q18.run i))) => r i w) = s) q23 (@Transfer.tr_std q18.stage Type Prop) q110 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Read _ (fun i => World → ℝ)
        (@Transfer.Prog.models_empty q18.stage) q23 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q13 _ (fun i => Prop) q112 (@Transfer.tr_std q18.stage Type Prop) :); have q114 := (@Transfer.Prog.models_push q18.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Read q13) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty Read) q13) (mix μ m)
        (fun i => ⟨⟨PUnit.unit, World → ℝ⟩, Prop⟩) (fun (i : ShelfModel.Sample) (s : World → ℝ) => ∃ (r : q2 (q4.run (q18.run i)) → World → ℝ), (∀ i_1 ∈ FMeasure.supp (q5 (q18.run i)), q19 i i_1 (r i_1)) ∧ (fun (w : World) => (q5
        (q18.run i)).eval fun (i : q2 (q4.run (q18.run i))) => r i w) = s) q113 q111 :); have q188 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run (q18.run i)))
        (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q3 q4) q18) :); have q189 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Read _ (fun i => World → ℝ) q188 q23 :); have q190 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q189 :); have q196 := (fun (q24 : ShelfModel.Sample → World → ℝ) (q25 : Rep q18.stage s q24) => have q115 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Read _ s _ q24 q114 q25 :);
        have q116 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Read q13 (mix μ m) s) _ q115 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Prop) q13 _ (ieval (mix μ m) s) _ (fun (i : ShelfModel.Sample) => ∃ (r : q2 (q4.run
        (q18.run i)) → World → ℝ), (∀ i_1 ∈ FMeasure.supp (q5 (q18.run i)), q19 i i_1 (r i_1)) ∧ (fun (w : World) => (q5 (q18.run i)).eval fun (i : q2 (q4.run (q18.run i))) => r i w) = q24 i) (@Transfer.Prog.models_empty q18.stage) q116 :);
        have q118 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q117 :); have q187 := (fun (q119 : Obj.El q37) (q120 : Reidx q18.stage) (q121 : (i : ShelfModel.Sample) → q2 (q4.run (q18.run (q120.run i))) → World → ℝ)
        (q122 : Rep q120.stage q119 q121) => have q152 := (fun (q123 : Obj.El I) (q124 : Reidx q120.stage) (q125 : (i : ShelfModel.Sample) → q2 (q4.run (q18.run (q120.run (q124.run i))))) (q126 : Rep q124.stage q123 q125) =>
        have q127 := (Transfer.Prog.rep_read _ _ _ _ _ (@supp._proof_1 I μ) _ (@Transfer.Prog.models_push _ _ _ _ _ μ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ I _ (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q4) q18) q120) q124)) (@Rep.reidx _ _ _ μ _ (@Rep.reidx _ _ _ μ _ (Rep.reidx q6 q18) q120) q124)) :); have q128 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q18) q120) q124 :);
        have q129 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run (q18.run (q120.run (q124.run i))))) (@Transfer.Prog.models_empty q124.stage) q128 :);
        have q130 := (@Transfer.Prog.models_push q124.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) (supp μ)
        (fun i => ⟨PUnit.unit, q2 (q4.run (q18.run (q120.run (q124.run i))))⟩) (fun i => FMeasure.supp (q5 (q18.run (q120.run (q124.run i))))) q129 q127 :); have q131 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2) I _ q123 _ q125 q130 q126 :); have q132 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q131 :); have q133 := (@ieval._proof_1 Read q13 (ieval m q123) (ieval q119 q123) :); have q134 := (Transfer.Prog.models_push _
        (fun ρ => Type) q8 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q124.stage) (@Transfer.tr_std q124.stage Type World) :); have q135 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed ℝ) _ (fun i => ℝ) q134
        (@Transfer.tr_std q124.stage Type ℝ) :); have q136 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q135 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Read _ (fun i => World → ℝ)
        (@Transfer.Prog.models_empty q124.stage) q136 :); have q138 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q13 _ (fun i => Prop) q137 (@Transfer.tr_std q124.stage Type Prop) :); have q139 := (Transfer.Prog.models_push _
        (fun ρ => Type) q8 _ Menu _ (fun i => (World → ℝ) → Prop) q129 (@Transfer.Prog.rep_readType _ _ _ _ _ q138) :); have q140 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I Menu) _ m _ (fun i => q19 (q120.run
        (q124.run i))) q139 (Rep.reidx (@Rep.reidx _ _ _ m q19 q20 q120) q124) :); have q141 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q123 _ q125 q140 q126 :); have q142 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 I Menu m q123) _ q141 :); have q143 := (@Transfer.Prog.models_push q124.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Read q13) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty Read) q13) (ieval m q123) (fun i => ⟨⟨PUnit.unit, World → ℝ⟩, Prop⟩) (fun i => q19 (q120.run (q124.run i)) (q125 i)) q138 q142 :);
        have q144 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Read _ (fun i => World → ℝ) q129 q136 :); have q145 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q37 _ q119 _ (fun i => q121 (q124.run i)) q144
        (Rep.reidx q122 q124) :); have q146 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q123 _ q125 q145 q126 :); have q147 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I Read q119 q123) _ q146 :);
        have q148 := (@Transfer.Prog.models_push q124.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) Read (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Read q13)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q8 Transfer.Prog.empty Read) q13) (ieval m q123)) (ieval q119 q123) (fun i => ⟨⟨⟨PUnit.unit, World → ℝ⟩, Prop⟩, q19
        (q120.run (q124.run i)) (q125 i)⟩) (fun i => q121 (q124.run i) (q125 i)) q143 q147 :); have q149 := (Transfer.Prog.models_push _ (fun ρ => Prop) q13 _ (ieval (ieval m q123) (ieval q119 q123)) _ (fun i => q19 (q120.run (q124.run i))
        (q125 i) (q121 (q124.run i) (q125 i))) (@Transfer.Prog.models_empty q124.stage) (Transfer.Prog.rep_read _ _ _ _ _ q133 _ q148) :); have q150 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q149 :); (Transfer.tr_arrow _
        (ieval q119 q123 ∈ ieval m q123) _ _ q132 q150 :) :); have q153 := (Transfer.tr_all _ _ (fun i => i ∈ supp μ → ieval q119 i ∈ ieval m i) (fun i i_1 => i_1 ∈ FMeasure.supp (q5 (q18.run (q120.run i))) → q19 (q120.run i) i_1
        (q121 i i_1)) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q18) q120) q152 :); have q181 := (fun (q154 : ShelfModel.Stage) => have q155 := (@Transfer.tr_std q154 (Type (u_1 + 1)) (Type u_1) :); have q180 := (fun
        (q156 : ShelfModel.Sample → Type u_1) (q157 : Rep q154 I q156) => have q178 := (fun (q158 : Reidx q154) (q159 : (i : ShelfModel.Sample) → FMeasure (q156 (q158.run i))) (q160 : Rep q158.stage μ q159) =>
        have q161 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q156 (q158.run i)) (@Transfer.Prog.models_empty q158.stage) (Rep.reidx q157 q158) :);
        have q162 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q158.stage) (@Transfer.tr_std q158.stage Type World) :); have q163 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q8 _ (fixed ℝ) _ (fun i => ℝ) q162 (@Transfer.tr_std q158.stage Type ℝ) :); have q164 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q163 :); have q165 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Read _
        (fun i => World → ℝ) q161 q164 :); have q166 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q165 :); have q177 := (fun (q167 : Reidx q158.stage) (q168 : (i : ShelfModel.Sample) → q156 (q158.run
        (q167.run i)) → World → ℝ) (q169 : Rep q167.stage q119 q168) => have q170 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q156 (q158.run (q167.run i)))
        (@Transfer.Prog.models_empty q167.stage) (Rep.reidx (Rep.reidx q157 q158) q167) :); have q171 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure I) _ μ _ (fun i => q159 (q167.run i)) q170 (Rep.reidx q160 q167) :);
        have q172 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → World → ℝ) q37 _ q119 _ q168 q171 q169 :); have q173 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q167.stage)
        (@Transfer.tr_std q167.stage Type World) :); have q174 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed ℝ) _ (fun i => ℝ) q173 (@Transfer.tr_std q167.stage Type ℝ) :); have q175 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q174 :); have q176 := (Transfer.Prog.fits _ (fun ρ => World → ℝ) (fun ρ w => ρ.1.2.eval fun i => ρ.2 i w) _ Read _ q172 q175 :); (Transfer.doneBase q167.stage _ q176 :) :);
        (Transfer.discharge _ _ q37 _ _ q166 q177 :) :); (Transfer.discharge _ _ (HMeasure I) _ _ (@Transfer.Prog.rep_readType q154 _ _ _ _ (@Transfer.Prog.models_push q154 (PUnit.{1}) _ _ _ I _ q156
        (@Transfer.Prog.models_empty q154) q157)) q178 :) :); (Transfer.dischargeFixed _ _ _ _ _ q155 q180 :) :); have q182 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run
        (q18.run (q120.run i)))) (@Transfer.Prog.models_empty q120.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q18) q120) :); have q183 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure I) _ μ _ (fun i => q5 (q18.run
        (q120.run i))) q182 (Rep.reidx (Rep.reidx q6 q18) q120) :); have q184 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → World → ℝ) q37 _ q119 _ q121 q183 q122 :); have q185 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q181) _ q184 :); have q186 := (Transfer.tr_eq _ _ (blend μ q119) _ _ _ q185 (Rep.reidx q25 q120) :); (Transfer.tr_and _ _ _ _ q153 q186 :) :); have q191 := (@Transfer.tr_ex q18.stage q37 (fun i => q2 (q4.run
        (q18.run i)) → World → ℝ) (fun r => (∀ i ∈ supp μ, ieval r i ∈ ieval m i) ∧ blend μ r = s) (fun i r => (∀ i_1 ∈ FMeasure.supp (q5 (q18.run i)), q19 i i_1 (r i_1)) ∧ (fun w => (q5 (q18.run i)).eval fun i =>
        r i w) = q24 i) q190 q187 :); have q194 := (fun (q192 : ShelfModel.Sample) => @q0 (q2 (q4.run (q18.run q192))) (q5 (q18.run q192)) (q19 q192) (q24 q192) :); have q195 := (Transfer.finish _ _ (Transfer.tr_iff
        (s ∈ mix μ m) _ _ _ q118 q191) q194 :); (Transfer.doneBase q18.stage _ q195 :) :); (Transfer.dischargeFixed _ _ Read _ _ q23 q196 :) :); (Transfer.discharge _ _ (Arr I Menu) _ _ q17 q197 :) :); (Transfer.discharge _ _
        (HMeasure I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q198 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q200 :)
      exact Transfer.doneClose _ _ q202); clear I μ mem_mix m s; intro I μ m s); rfl

variable {m : I ⟶ᵢ Menu} {x : I → G.R}

/-- Simultaneous attainment on the (slim) support. -/
theorem attain_supp (o : ∀ i ∈ supp μ, Offers S (m i) (x i)) :
    ∃ p : I ⟶ᵢ Read, ∀ i ∈ supp μ, p i ∈ m i ∧ master.eval (p i) =ₐ[G.v] (x i).val := by
  have := SlimSupport.test (μ := μ)
  obtain ⟨n,en⟩ : IsInternal (fun j : SupportObj μ => m (ival j)) := by (set_option backward.isDefEq.respectTransparency false in
                                                                         let q8 := GermKit.U.standard Type
                                                                         let q24 := HFinset.pred (supp μ)
                                                                         let q27 := SupportObj μ
                                                                         let q38 := Arr q27 Menu
                                                                         have q90 := fun (q1 : ShelfModel.Stage) => have q88 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q86 := (fun (q4 : Reidx q1)
                                                                           (q5 : (i : ShelfModel.Sample) → FMeasure (q2 (q4.run i))) (q6 : Rep q4.stage μ q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
                                                                           (Type u_1)) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q9 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                           Type) q8 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage Type World) :); have q10 := (Transfer.Prog.models_push _
                                                                           (fun ρ => Type) q8 _ (fixed ℝ) _ (fun i => ℝ) q9 (@Transfer.tr_std q4.stage Type ℝ) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :);
                                                                           have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty q4.stage) q11 :);
                                                                           have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed Prop) _ (fun i => Prop) q12 (@Transfer.tr_std q4.stage Type Prop) :);
                                                                           have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Menu _ (fun i =>
                                                                           (World → ℝ) → Prop) q7 q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q85 := (fun (q17 : Reidx q4.stage)
                                                                           (q18 : (i : ShelfModel.Sample) → q2 (q4.run (q17.run i)) → (World → ℝ) → Prop) (q19 : Rep q17.stage m q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                           Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q3 q4) q17) :);
                                                                           have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@supp._proof_1 I μ) _ (@Transfer.Prog.models_push _ _ _ _ _ μ _ _ q20 (@Rep.reidx _ _ _ μ q5 q6 q17)) :);
                                                                           have q22 := (@Transfer.Prog.models_push q17.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1)
                                                                           (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) (supp μ) (fun i => ⟨PUnit.unit, q2 (q4.run (q17.run i))⟩) (fun i => FMeasure.supp (q5
                                                                           (q17.run i))) q20 q21 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 I (supp μ)) _ q22 :);
                                                                           have q25 := (@Transfer.Prog.models_push q17.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1)
                                                                           (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) q24 (fun i => ⟨PUnit.unit, q2 (q4.run (q17.run i))⟩) (fun i i_1 => i_1 ∈ FMeasure.supp (q5
                                                                           (q17.run i))) q20 q23 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q25 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
                                                                           (GermKit.U.standard (Type u_1)) _ q27 _ (fun i => ↥(FMeasure.supp (q5 (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) q26 :);
                                                                           have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Worlds _ (fun i => World) (@Transfer.Prog.models_empty q17.stage)
                                                                           (@Transfer.tr_std q17.stage Type World) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed ℝ) _ (fun i => ℝ) q29
                                                                           (@Transfer.tr_std q17.stage Type ℝ) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :); have q32 := (Transfer.Prog.models_push _
                                                                           (fun ρ => Type) q8 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty q17.stage) q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _
                                                                           (fixed Prop) _ (fun i => Prop) q32 (@Transfer.tr_std q17.stage Type Prop) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q33 :);
                                                                           have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Menu _ (fun i => (World → ℝ) → Prop) q28 q34 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                           ρ.1.2 → ρ.2) _ _ q35 :); have q79 := (fun (q37 : Obj.El q38) (q39 : Reidx q17.stage) (q40 : (i : ShelfModel.Sample) → ↥(FMeasure.supp (q5 (q17.run
                                                                           (q39.run i)))) → (World → ℝ) → Prop) (q41 : Rep q39.stage q37 q40) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
                                                                           (Type u_1)) _ I _ (fun i => q2 (q4.run (q17.run (q39.run i)))) (@Transfer.Prog.models_empty q39.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q17) q39) :);
                                                                           have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@supp._proof_1 I μ) _ (@Transfer.Prog.models_push _ _ _ _ _ μ _ _ q42 (@Rep.reidx _ _ _ μ _
                                                                           (@Rep.reidx _ _ _ μ q5 q6 q17) q39)) :); have q44 := (@Transfer.Prog.models_push q39.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) (HFinset I)
                                                                           (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) (supp μ) (fun i => ⟨PUnit.unit, q2 (q4.run (q17.run
                                                                           (q39.run i)))⟩) (fun i => FMeasure.supp (q5 (q17.run (q39.run i)))) q42 q43 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 I
                                                                           (supp μ)) _ q44 :); have q46 := (@Transfer.Prog.models_push q39.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (IPred I)
                                                                           (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) q24 (fun i => ⟨PUnit.unit, q2 (q4.run (q17.run
                                                                           (q39.run i)))⟩) (fun i i_1 => i_1 ∈ FMeasure.supp (q5 (q17.run (q39.run i)))) q42 q45 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                           Subtype ρ.2) _ _ q46 :); have q77 := (fun (q48 : Obj.El q27) (q49 : Reidx q39.stage) (q50 : (i : ShelfModel.Sample) → ↥(FMeasure.supp (q5 (q17.run (q39.run
                                                                           (q49.run i)))))) (q51 : Rep q49.stage q48 q50) => have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Worlds _ (fun i => World)
                                                                           (@Transfer.Prog.models_empty q49.stage) (@Transfer.tr_std q49.stage Type World) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed ℝ) _
                                                                           (fun i => ℝ) q52 (@Transfer.tr_std q49.stage Type ℝ) :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q53 :);
                                                                           have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Read _ (fun i => World → ℝ) (@Transfer.Prog.models_empty q49.stage) q54 :);
                                                                           have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed Prop) _ (fun i => Prop) q55 (@Transfer.tr_std q49.stage Type Prop) :);
                                                                           have q57 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q56 :); have q58 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q17) q39) q49 :);
                                                                           have q59 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run (q17.run (q39.run (q49.run i)))))
                                                                           (@Transfer.Prog.models_empty q49.stage) q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Menu _ (fun i => (World → ℝ) → Prop) q59 q57 :);
                                                                           have q61 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I Menu) _ m _ (fun i => q18 (q39.run (q49.run i))) q60 (@Rep.reidx _ _ _ m _
                                                                           (@Rep.reidx _ _ _ m q18 q19 q39) q49) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure I) _ μ _ (fun i => q5 (q17.run (q39.run
                                                                           (q49.run i)))) q59 (@Rep.reidx _ _ _ μ _ (@Rep.reidx _ _ _ μ _ (@Rep.reidx _ _ _ μ q5 q6 q17) q39) q49) :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                           (@supp._proof_1 I μ) _ q62 :); have q64 := (@Transfer.Prog.models_push q49.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) (HFinset I)
                                                                           (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) (supp μ) (fun i => ⟨PUnit.unit, q2 (q4.run (q17.run (q39.run
                                                                           (q49.run i))))⟩) (fun i => FMeasure.supp (q5 (q17.run (q39.run (q49.run i))))) q59 q63 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 I
                                                                           (supp μ)) _ q64 :); have q66 := (@Transfer.Prog.models_push q49.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (IPred I)
                                                                           (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) q24 (fun i => ⟨PUnit.unit, q2 (q4.run (q17.run (q39.run
                                                                           (q49.run i))))⟩) (fun i i_1 => i_1 ∈ FMeasure.supp (q5 (q17.run (q39.run (q49.run i))))) q59 q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Subtype ρ.2)
                                                                           (ISub q24) _ q48 _ q50 q66 q51 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 I q24 q48) _ q67 :);
                                                                           have q69 := (@Transfer.Prog.models_push q49.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I (Transfer.Prog.push
                                                                           ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I Menu) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type) q8
                                                                           (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) Menu) m) (ival q48) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run
                                                                           (q17.run (q39.run (q49.run i))))⟩, (World → ℝ) → Prop⟩, q18 (q39.run (q49.run i))⟩) (fun i => (q50 i).val) q61 q68 :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                           (@ieval._proof_1 I Menu m (ival q48)) _ q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ q27 _ (fun i =>
                                                                           ↥(FMeasure.supp (q5 (q17.run (q39.run (q49.run i)))))) (@Transfer.Prog.models_empty q49.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q66) :);
                                                                           have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ Menu _ (fun i => (World → ℝ) → Prop) q71 q57 :); have q73 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                           ρ.1.2 → ρ.2) q38 _ q37 _ (fun i => q40 (q49.run i)) q72 (Rep.reidx q41 q49) :); have q74 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                           ρ.1.1.2) q27 _ q48 _ q50 q73 q51 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q27 Menu q37 q48) _ q74 :); (Transfer.tr_eq _ _ (ieval m
                                                                           (ival q48)) (ieval q37 q48) _ _ q70 q75 :) :); (@Transfer.tr_all q39.stage q27 (fun i => ↥(FMeasure.supp (q5 (q17.run (q39.run i))))) (fun i => ieval m
                                                                           (ival i) = ieval q37 i) (fun i i_1 => q18 (q39.run i) i_1.val = q40 i i_1) q47 q77 :) :); have q80 := (@Transfer.tr_ex q17.stage q38 (fun i => ↥(FMeasure.supp (q5
                                                                           (q17.run i))) → (World → ℝ) → Prop) (fun g => ∀ (i : Obj.El q27), ieval m (ival i) = ieval g i) (fun i g => ∀ (i_1 : ↥(FMeasure.supp (q5
                                                                           (q17.run i)))), q18 i i_1.val = g i_1) q36 q79 :); have q83 := (fun (q81 : ShelfModel.Sample) => @AutoInt.solve (↥(FMeasure.supp (q5 (q17.run q81))))
                                                                           ((World → ℝ) → Prop) (fun i => q18 q81 i.val) :); (Transfer.doneBase q17.stage _ (Transfer.finish _ _ q80 q83) :) :); (Transfer.discharge _ _
                                                                           (Arr I Menu) _ _ q16 q85 :) :); (Transfer.discharge _ _ (HMeasure I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                                                           (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q86 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q88 :)
                                                                         exact AutoInt.of_spec (Transfer.doneClose _ _ q90))
  obtain ⟨s,hs⟩ := select (S:=S) n (fun j => by
    rw [← en]
    exact (o _ (HFinset.mem_pred.mp (ival_mem j))).viable)
  rw [← en] at hs
  refine ⟨icomp s m,fun i hi => ?_⟩
  have w : Winner G (m i) (s (m i)) := by
    simpa using hs (isub i (HFinset.mem_pred.mpr hi))
  rw [icomp_apply]
  exact ⟨w.mem,w.attains (o i hi)⟩

theorem offers_mix [G.ModMass μ] (o : ∀ i ∈ supp μ, Offers S (m i) (x i)) :
    Offers S (mix μ m) (reval μ x) := by
  obtain ⟨p,hp⟩ := attain_supp μ o
  have e := reval_approx_on μ (g:=fun i => master.eval (p i)) (by exact fun I_1 => plot_fun fun J r x a => Plot.app (Observer.legal_eval master J) (Plot.app (legal_ieval_const p J) ‹Plot x›))
    (fun i hi => (hp i hi).2)
  constructor
  · intro s hs
    obtain ⟨r,hr,rfl⟩ := (mem_mix μ).mp hs
    exact safe_blend _ _ (fun i hi => (o i hi).safe _ (hr i hi))
  · intro s hs
    obtain ⟨r,hr,rfl⟩ := (mem_mix μ).mp hs
    rw [Observer.eval_blend]
    refine AlmostLE.trans (heval_ale _ (G.mod_mass μ) (by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Observer.legal_eval master J) (Plot.app (legal_ieval_const r J) ‹Plot x›))
      (by exact fun I_1 => plot_fun fun J r x a => Plot.app (Observer.legal_eval master J) (Plot.app (legal_ieval_const p J) ‹Plot x›)) ?_) e.le
    exact fun i hi => ((o i hi).le _ (hr i hi)).trans (hp i hi).2.symm.le
  · exact ⟨blend μ p, (mem_mix μ).mpr ⟨p,fun i hi => (hp i hi).1,rfl⟩,
      by rw [Observer.eval_blend]; exact e⟩

end Oracle
end OAI.NumberTheory.RankCircuits.NSA
