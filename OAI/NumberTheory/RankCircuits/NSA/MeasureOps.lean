-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module

public import OAI.NumberTheory.RankCircuits.NSA.REval

/-!
# Syntax for internal discrete measure combinations
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA

open Classical

namespace FMeasure

variable {I : Type*}

instance : Zero (FMeasure I) where
  zero := {
    eval := fun _ => 0
    eval_add := by simp
    eval_mul := by simp
    mono := fun _ => le_rfl
    finite_support := ⟨∅, fun _ _ _ => rfl⟩
  }

instance : Add (FMeasure I) where
  add μ ν := {
    eval := fun f => μ.eval f + ν.eval f
    eval_add := by intros; rw [eval_add,eval_add]; exact add_add_add_comm ..
    eval_mul := by intros; rw [eval_mul,eval_mul,mul_add]
    mono := fun h => add_le_add (μ.mono h) (ν.mono h)
    finite_support := by
      obtain ⟨s,hs⟩ := μ.finite_support
      obtain ⟨t,ht⟩ := ν.finite_support
      exact ⟨s ∪ t, fun f g h => congrArg₂ (· + ·)
        (hs f g fun _ hi => h _ (Finset.mem_union_left _ hi))
        (ht f g fun _ hi => h _ (Finset.mem_union_right _ hi))⟩
  }

/-- Scaling by nonnegative part. -/
def scale (a : ℝ) (μ : FMeasure I) : FMeasure I where
  eval f := max a 0 * μ.eval f
  eval_add := by intros; rw [eval_add,mul_add]
  eval_mul := by intros; rw [eval_mul,mul_left_comm]
  mono h := mul_le_mul_of_nonneg_left (μ.mono h) (le_max_right ..)
  finite_support := by
    obtain ⟨s,hs⟩ := μ.finite_support
    exact ⟨s, fun f g h => by rw [hs f g h]⟩

end FMeasure

namespace HMeasure

variable {I J : Obj}

instance : Zero (HMeasure I) := ⟨(Transfer.Prog.read ((_ : PUnit.{1}) × Type _) (fun ρ => FMeasure (delta% ρ.2)) (fun ρ => 0) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) (HMeasure I)
  (by
                                     (set_option backward.isDefEq.respectTransparency false in
                                      have q9 := fun (q1 : ShelfModel.Stage) => have q7 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard
                                        (Type _)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => FMeasure ρ.2) _ _ q4 :); have q6 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × Type _)
                                        (fun ρ => FMeasure ρ.2) (fun ρ => 0) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) (HMeasure I) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q5 :);
                                        (Transfer.doneBase q1 _ q6 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (_ + 1)) (Type _)) q7 :)
                                      exact Transfer.doneClose _ _ q9)))⟩
instance : Add (HMeasure I) := ⟨fun μ ν => Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type _) × FMeasure (delta% ρ.2)) × FMeasure (delta% (delta% ρ.1).2)) (fun ρ => FMeasure (delta% (delta% (delta% ρ.1).1).2)) (fun ρ =>
  (delta% (delta% ρ.1).2) + (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type _) × FMeasure (delta% ρ.2)) (fun ρ => FMeasure (delta% (delta% ρ.1).2)) (HMeasure I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ =>
  FMeasure (delta% ρ.2)) (HMeasure I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) μ) ν) (HMeasure I) (by
                                               (set_option backward.isDefEq.respectTransparency false in
                                                have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 I q2) => have q17 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → FMeasure
                                                  (q2 (q4.run i))) (q6 : Rep q4.stage μ q5) => have q15 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → FMeasure (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage ν q8) =>
                                                  have q10 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx
                                                  (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure I) _ μ _ (fun i => q5 (q7.run i)) q10 (Rep.reidx q6 q7) :);
                                                  have q12 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.1.2) (HMeasure I) _ ν _ q8 q11 q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => FMeasure ρ.2) _ _ q10 :);
                                                  have q14 := (@Transfer.Prog.fits q7.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type _) × FMeasure ρ.2) × FMeasure ρ.1.2) (fun ρ => FMeasure ρ.1.1.2) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.push
                                                  ((ρ : (_ : PUnit.{1}) × Type _) × FMeasure ρ.2) (fun ρ => FMeasure ρ.1.2) (HMeasure I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => FMeasure ρ.2) (HMeasure I)
                                                  (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) μ) ν) (HMeasure I) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run i))⟩, q5
                                                  (q7.run i)⟩, q8 i⟩) q12 q13 :); (Transfer.doneBase q7.stage _ q14 :) :); (Transfer.discharge _ _ (HMeasure I) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                  (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ I q2 q3 q4))) q15 :) :); (Transfer.discharge _ _ (HMeasure I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                                  (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q17 :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (_ + 1)) (Type _)) q19 :)
                                                exact Transfer.doneClose _ _ q21))⟩
/-- Scaling by nonnegative part. -/
def scale (a : ℝˢ) (μ : HMeasure I) : HMeasure I := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type _) × ℝ) × FMeasure (delta% (delta% ρ.1).2)) (fun ρ => FMeasure (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => FMeasure.scale
  (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type _) × ℝ) (fun ρ => FMeasure (delta% (delta% ρ.1).2)) (HMeasure I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => ℝ) (fixed ℝ)
  (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) a) μ) (HMeasure I) (by
                                                        (set_option backward.isDefEq.respectTransparency false in
                                                         have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 I q2) => have q16 := (fun (q4 : Reidx q1)
                                                           (q5 : (i : ShelfModel.Sample) → FMeasure (q2 (q4.run i))) (q6 : Rep q4.stage μ q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _
                                                           (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => FMeasure ρ.2) _ _ q9 :); have q14 := (fun
                                                           (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q4.stage a q7) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ a _ q7 q9 q8 :); have q11 := (Transfer.Prog.models_push _
                                                           (fun ρ => FMeasure ρ.1.2) (HMeasure I) _ μ _ q5 q10 q6 :); have q13 := (@Transfer.Prog.fits q4.stage ((ρ : (_ : (_ : PUnit.{1}) × Type _) × ℝ) × FMeasure ρ.1.2) (fun ρ =>
                                                           FMeasure ρ.1.1.2) (fun ρ => FMeasure.scale ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type _) × ℝ) (fun ρ => FMeasure ρ.1.2) (HMeasure I) (Transfer.Prog.push
                                                           ((_ : PUnit.{1}) × Type _) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) a) μ) (HMeasure I) (fun i =>
                                                           ⟨⟨⟨PUnit.unit, q2 (q4.run i)⟩, q7 i⟩, q5 i⟩) q11 q12 :); (Transfer.doneBase q4.stage _ q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℝ) q14 :) :);
                                                           (Transfer.discharge _ _ (HMeasure I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2
                                                           (@Transfer.Prog.models_empty q1) q3)) q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (_ + 1)) (Type _)) q18 :)
                                                         exact Transfer.doneClose _ _ q20))

def sum [HFinite J] (μ : J → HMeasure I) : HMeasure I :=
  bind (count (HFinset.univ J)) μ

@[simp] theorem mass_zero : mass (0 : HMeasure I) = 0 := by (suffices q0 : ∀ {x2 : Type u_1}, @Eq ℝ (@FMeasure.mass x2 0) 0 from (by
                                                                set_option backward.isDefEq.respectTransparency false in
                                                                have q13 := fun (q5 : ShelfModel.Stage) => have q11 := (fun (q6 : ShelfModel.Sample → Type u_1) (q7 : Rep q5 I q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q6 (@Transfer.Prog.models_empty q5) q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => FMeasure ρ.2) _ _ q8 :);
                                                                  have q10 := (@Transfer.Prog.fits q5 ((_ : PUnit.{1}) × Type u_1) (fun ρ => FMeasure ρ.2) (fun ρ => 0) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard
                                                                  (Type u_1)) Transfer.Prog.empty I) (HMeasure I) (fun i => ⟨PUnit.unit, q6 i⟩) q8 q9 :); (Transfer.doneBase q5 _ q10 :) :);
                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 (Type (u_1 + 1)) (Type u_1)) q11 :)
                                                                have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q13) _ q4 :);
                                                                  have q15 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure I) _ 0 _ (fun i => 0) q4 q14 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                  (@mass._proof_1 I 0) _ q15 :); have q17 := (Transfer.tr_eq _ _ (@mass I 0) _ _ _ q16 (@Transfer.tr_std q1 ℝ 0) :); have q19 := (Transfer.finish _ _ q17 (fun
                                                                  (q18 : ShelfModel.Sample) => @q0 (q2 q18)) :); (Transfer.doneBase q1 _ q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q20 :)
                                                                exact Transfer.doneClose _ _ q22); clear I mass_zero; intro I); rfl

@[simp] theorem mass_add (μ ν : HMeasure I) :
    mass (μ + ν) = mass μ + mass ν := by (suffices q0 : ∀ {I : Type u_1} (μ ν : FMeasure I), FMeasure.mass (μ + ν) = FMeasure.mass μ + FMeasure.mass ν from (by
                                             set_option backward.isDefEq.respectTransparency false in
                                             let q7 := HMeasure I
                                             have q32 := fun (q12 : ShelfModel.Stage) => have q30 := (fun (q13 : ShelfModel.Sample → Type u_1) (q14 : Rep q12 I q13) => have q28 := (fun (q15 : Reidx q12)
                                               (q16 : (i : ShelfModel.Sample) → FMeasure (q13 (q15.run i))) (q17 : Rep q15.stage μ q16) => have q26 := (fun (q18 : Reidx q15.stage) (q19 : (i : ShelfModel.Sample) → FMeasure (q13 (q15.run
                                               (q18.run i)))) (q20 : Rep q18.stage ν q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q13 (q15.run (q18.run i)))
                                               (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q14 q15) q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q7 _ μ _ (fun i => q16 (q18.run i)) q21
                                               (Rep.reidx q17 q18) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.1.2) q7 _ ν _ q19 q22 q20 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => FMeasure ρ.2) _ _ q21 :);
                                               have q25 := (@Transfer.Prog.fits q18.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type u_1) × FMeasure ρ.2) × FMeasure ρ.1.2) (fun ρ => FMeasure ρ.1.1.2) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.push
                                               ((ρ : (_ : PUnit.{1}) × Type u_1) × FMeasure ρ.2) (fun ρ => FMeasure ρ.1.2) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => FMeasure ρ.2) q7
                                               (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) μ) ν) q7 (fun i => ⟨⟨⟨PUnit.unit, q13 (q15.run (q18.run i))⟩, q16
                                               (q18.run i)⟩, q19 i⟩) q23 q24 :); (Transfer.doneBase q18.stage _ q25 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                               (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q12 _ _ I q13 q14 q15))) q26 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q12 _ _ _ _
                                               (@Transfer.Prog.models_push q12 (PUnit.{1}) _ _ _ I _ q13 (@Transfer.Prog.models_empty q12) q14)) q28 :) :);
                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 (Type (u_1 + 1)) (Type u_1)) q30 :)
                                             have q38 := @instAddHy._proof_1 ℝ Real.instAdd (mass μ) (mass ν)
                                             have q55 := fun (q1 : ShelfModel.Stage) => have q53 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q51 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → FMeasure (q2
                                               (q4.run i))) (q6 : Rep q4.stage μ q5) => have q49 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → FMeasure (q2 (q4.run (q8.run i)))) (q10 : Rep q8.stage ν q9) =>
                                               have q11 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx
                                               (Rep.reidx q3 q4) q8) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q7 _ μ _ (fun i => q5 (q8.run i)) q11 (Rep.reidx q6 q8) :); have q34 := (Transfer.Prog.models_push _
                                               (fun ρ => FMeasure ρ.1.2) q7 _ ν _ q9 q33 q10 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q32) _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ =>
                                               FMeasure ρ.2) q7 _ (μ + ν) _ (fun i => q5 (q8.run i) + q9 i) q11 q35 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@mass._proof_1 I (μ + ν)) _ q36 :);
                                               have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@mass._proof_1 I μ) _ q33 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (mass μ) _ (fun i => FMeasure.mass (q5
                                               (q8.run i))) (@Transfer.Prog.models_empty q8.stage) q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q7 _ ν _ q9 q11 q10 :);
                                               have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@mass._proof_1 I ν) _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (mass ν) _ (fun i => FMeasure.mass
                                               (q9 i)) q40 q42 :); have q44 := (Transfer.tr_eq _ _ (mass (μ + ν)) _ _ _ q37 (Transfer.Prog.rep_read _ _ _ _ _ q38 _ q43) :); have q47 := (fun (q45 : ShelfModel.Sample) => @q0 (q2 (q4.run
                                               (q8.run q45))) (q5 (q8.run q45)) (q9 q45) :); (Transfer.doneBase q8.stage _ (Transfer.finish _ _ q44 q47) :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
                                               (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ I q2 q3 q4))) q49 :) :); (Transfer.discharge _ _ q7 _ _
                                               (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q51 :) :);
                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q53 :)
                                             exact Transfer.doneClose _ _ q55); clear I mass_add μ ν; intro I μ ν); rfl

@[simp] theorem mass_scale (a : ℝˢ) (μ : HMeasure I) :
    mass (scale a μ) = max a 0 * mass μ := by (suffices q0 : ∀ {I : Type u_1} (a : ℝ) (μ : FMeasure I), FMeasure.mass (FMeasure.scale a μ) = max a 0 * FMeasure.mass μ from (by
                                                  set_option backward.isDefEq.respectTransparency false in
                                                  let q9 := HMeasure I
                                                  have q30 := fun (q11 : ShelfModel.Stage) => have q28 := (fun (q12 : ShelfModel.Sample → Type u_1) (q13 : Rep q11 I q12) => have q26 := (fun (q14 : Reidx q11)
                                                    (q15 : (i : ShelfModel.Sample) → FMeasure (q12 (q14.run i))) (q16 : Rep q14.stage μ q15) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
                                                    (Type u_1)) _ I _ (fun i => q12 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q13 q14) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => FMeasure ρ.2) _ _ q19 :);
                                                    have q24 := (fun (q17 : ShelfModel.Sample → ℝ) (q18 : Rep q14.stage a q17) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ a _ q17 q19 q18 :);
                                                    have q21 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.1.2) q9 _ μ _ q15 q20 q16 :); have q23 := (@Transfer.Prog.fits q14.stage
                                                    ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × ℝ) × FMeasure ρ.1.2) (fun ρ => FMeasure ρ.1.1.2) (fun ρ => FMeasure.scale ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × ℝ)
                                                    (fun ρ => FMeasure ρ.1.2) q9 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard
                                                    (Type u_1)) Transfer.Prog.empty I) a) μ) q9 (fun i => ⟨⟨⟨PUnit.unit, q12 (q14.run i)⟩, q17 i⟩, q15 i⟩) q21 q22 :); (Transfer.doneBase q14.stage _ q23 :) :);
                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14.stage Type ℝ) q24 :) :); (Transfer.discharge _ _ q9 _ _ (@Transfer.Prog.rep_readType q11 _ _ _ _ (@Transfer.Prog.models_push q11
                                                    (PUnit.{1}) _ _ _ I _ q12 (@Transfer.Prog.models_empty q11) q13)) q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 (Type (u_1 + 1)) (Type u_1)) q28 :)
                                                  have q36 := @instMulHy._proof_1 ℝ Real.instMul (max a 0) (mass μ)
                                                  have q54 := fun (q1 : ShelfModel.Stage) => have q52 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q50 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 a q4) =>
                                                    have q48 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → FMeasure (q2 (q6.run i))) (q8 : Rep q6.stage μ q7) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
                                                    (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                    (fixed ℝ) _ a _ (fun i => q4 (q6.run i)) q10 (Rep.reidx q5 q6) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.1.2) q9 _ μ _ q7 q31 q8 :);
                                                    have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q30) _ q32 :); have q34 := (@Transfer.Prog.models_push q6.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ =>
                                                    FMeasure ρ.2) q9 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) (scale a μ) (fun i => ⟨PUnit.unit, q2 (q6.run i)⟩) (fun i =>
                                                    FMeasure.scale (q4 (q6.run i)) (q7 i)) q10 q33 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@mass._proof_1 I (scale a μ)) _ q34 :); have q37 := (Transfer.Prog.models_push _ (fun ρ =>
                                                    ℝ) (fixed ℝ) _ a _ (fun i => q4 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q5 q6) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i =>
                                                    0) q37 (@Transfer.tr_std q6.stage ℝ 0) :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxHy._proof_1 ℝ Real.instMax a 0) _ q38 :); have q40 := (Transfer.Prog.models_push _
                                                    (fun ρ => ℝ) (fixed ℝ) _ (max a 0) _ (fun i => max (q4 (q6.run i)) 0) (@Transfer.Prog.models_empty q6.stage) q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ =>
                                                    FMeasure ρ.2) q9 _ μ _ q7 q10 q8 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@mass._proof_1 I μ) _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                                                    (mass μ) _ (fun i => FMeasure.mass (q7 i)) q40 q42 :); have q44 := (Transfer.tr_eq _ _ (mass (scale a μ)) _ _ _ q35 (Transfer.Prog.rep_read _ _ _ _ _ q36 _ q43) :); have q46 := (fun
                                                    (q45 : ShelfModel.Sample) => @q0 (q2 (q6.run q45)) (q4 (q6.run q45)) (q7 q45) :); (Transfer.doneBase q6.stage _ (Transfer.finish _ _ q44 q46) :) :); (Transfer.discharge _ _ q9 _ _
                                                    (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q48 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                    (@Transfer.tr_std q1 Type ℝ) q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q52 :)
                                                  exact Transfer.doneClose _ _ q54); clear I mass_scale a μ; intro I a μ); rfl

theorem mass_sum [Testable J] [HFinite J] {μ : J → HMeasure I} (h : Legal μ) :
    mass (sum μ) = hsum (fun j => mass (μ j)) := by
  obtain ⟨u,rfl⟩ := h.internal; (suffices q0 : ∀ {x9 : Type u_2}, ∀ {x10 : Type u_1}, ∀ [x11 : Finite x10], ∀ (x12 : x10 → FMeasure x9), @Eq ℝ (@FMeasure.mass x9 (@FMeasure.bind x10 x9 (@FMeasure.count x10 (@Finset.univ x10
                                   (@Fintype.ofFinite x10 (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x10⟩, x11⟩)))) (fun x => x12 x))) (@FMeasure.eval x10 (@FMeasure.count x10 (@Finset.univ x10 (@Fintype.ofFinite x10 (HFinset.univ._proof_1
                                   ⟨⟨PUnit.unit, x10⟩, x11⟩)))) (fun j => FMeasure.mass (x12 j))) from (by
                                    set_option backward.isDefEq.respectTransparency false in
                                    rename_i qi1
                                    let q10 := HMeasure I
                                    let q16 := Arr J q10
                                    let q18 := count (HFinset.univ J)
                                    let q43 := opackOn (HFinset.pred (supp q18)) fun j => mass (ieval u j)
                                    have q72 := fun (q1 : ShelfModel.Stage) => have q70 := (fun (q2 : ShelfModel.Sample → Type u_2) (q3 : Rep q1 I q2) => have q68 := (fun (q4 : ShelfModel.Sample → Type u_1) (q5 : Rep q1 J q4) =>
                                      have q6 := (Transfer.tr_fact (IsHFinite J) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ J _ q4 (@Transfer.Prog.models_empty q1) q5)) :); have q67 := (fun
                                      (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), Finite (q4 (q7.run i))) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ J _ (fun i => q4 (q7.run i))
                                      (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q5 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ q10 _ (fun i => FMeasure (q2 (q7.run i))) q9
                                      (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty q7.stage) (@Rep.reidx q1 _ _ I q2 q3 q7))) :);
                                      have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q66 := (fun (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → q4 (q7.run (q13.run i)) → FMeasure (q2 (q7.run
                                      (q13.run i)))) (q15 : Rep q13.stage u q14) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ I _ (fun i => q2 (q7.run (q13.run i)))
                                      (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q7) q13) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ J _ (fun i => q4 (q7.run
                                      (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q5 q7) q13) :); have q21 := (fun (q20 : ShelfModel.Sample) => q8 (q13.run q20) :);
                                      have q22 := (@Transfer.Prog.models_assumeProof q13.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard
                                      (Type u_1)) Transfer.Prog.empty J) qi1 (fun i => ⟨PUnit.unit, q4 (q7.run (q13.run i))⟩) q21 q19 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ qi1) _ q22 :);
                                      have q24 := (@Transfer.Prog.models_push q13.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) (HFinset J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard
                                      (Type u_1)) Transfer.Prog.empty J) (HFinset.univ J) (fun i => ⟨PUnit.unit, q4 (q7.run (q13.run i))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (q4 (q7.run (q13.run i))) (Fintype.ofFinite (q4 (q7.run
                                      (q13.run i))))) q19 q23 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@count._proof_1 J (HFinset.univ J)) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard
                                      (Type u_2)) _ I _ (fun i => q2 (q7.run (q13.run i))) q19 (Rep.reidx (Rep.reidx q3 q7) q13) :); have q27 := (@Transfer.Prog.models_push q13.stage ((_ : (_ : PUnit.{1}) × Type u_1) × Type u_2) (fun ρ =>
                                      FMeasure ρ.1.2) (HMeasure J) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard
                                      (Type u_1)) Transfer.Prog.empty J) I) q18 (fun i => ⟨⟨PUnit.unit, q4 (q7.run (q13.run i))⟩, q2 (q7.run (q13.run i))⟩) (fun (i : ShelfModel.Sample) => @FMeasure.count (q4 (q7.run (q13.run i)))
                                      (@Finset.univ (q4 (q7.run (q13.run i))) (Fintype.ofFinite (q4 (q7.run (q13.run i)))))) q26 q25 :); have q37 := (fun (q28 : Obj.El J) (q29 : Reidx q13.stage) (q30 : (i : ShelfModel.Sample) → q4 (q7.run
                                      (q13.run (q29.run i)))) (q31 : Rep q29.stage q28 q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ J _ (fun i => q4 (q7.run (q13.run (q29.run i))))
                                      (@Transfer.Prog.models_empty q29.stage) (Rep.reidx (Rep.reidx (Rep.reidx q5 q7) q13) q29) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ q10 _
                                      (fun i => FMeasure (q2 (q7.run (q13.run (q29.run i))))) q32 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty q29.stage)
                                      (@Rep.reidx _ _ _ I _ (Rep.reidx (Rep.reidx q3 q7) q13) q29))) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q16 _ u _ (fun i => q14 (q29.run i)) q33
                                      (@Rep.reidx _ q16 _ u q14 q15 q29) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q28 _ q30 q34 q31 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J q10 u q28) _ q35 :) :);
                                      have q38 := (opack_rep _ q10 (ieval u) _ _ _ (Rep.reidx (Rep.reidx q5 q7) q13) (@Transfer.Prog.rep_readType _ _ _ _ _ q17) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
                                      ρ.1.1.2 → FMeasure ρ.1.2) q16 _ (opack (ieval u)) _ (fun i x => q14 i x) q27 q38 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@bind._proof_1 J I q18 (ieval u)) _ q39 :);
                                      have q41 := (@Transfer.Prog.models_push q13.stage ((_ : PUnit.{1}) × Type u_2) (fun ρ => FMeasure ρ.2) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_2) (GermKit.U.standard
                                      (Type u_2)) Transfer.Prog.empty I) (sum (ieval u)) (fun i => ⟨PUnit.unit, q2 (q7.run (q13.run i))⟩) (fun (i : ShelfModel.Sample) => @FMeasure.bind (q4 (q7.run (q13.run i))) (q2 (q7.run (q13.run i)))
                                      (@FMeasure.count (q4 (q7.run (q13.run i))) (@Finset.univ (q4 (q7.run (q13.run i))) (Fintype.ofFinite (q4 (q7.run (q13.run i)))))) (fun x => q14 i x)) q17 q40 :);
                                      have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@mass._proof_1 I (sum (ieval u))) _ q41 :); have q56 := (fun (q44 : Obj.El J) (q45 : Reidx q13.stage) (q46 : (i : ShelfModel.Sample) → q4 (q7.run (q13.run
                                      (q45.run i)))) (q47 : Rep q45.stage q44 q46) => have q48 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ I _ (fun i => q2 (q7.run (q13.run (q45.run i))))
                                      (@Transfer.Prog.models_empty q45.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q13) q45) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ J _ (fun i =>
                                      q4 (q7.run (q13.run (q45.run i)))) (@Transfer.Prog.models_empty q45.stage) (Rep.reidx (Rep.reidx (Rep.reidx q5 q7) q13) q45) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type u_2)
                                      (GermKit.U.standard (Type u_2)) _ q10 _ (fun i => FMeasure (q2 (q7.run (q13.run (q45.run i))))) q49 (@Transfer.Prog.rep_readType _ _ _ _ _ q48) :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
                                      ρ.1.2 → ρ.2) q16 _ u _ (fun i => q14 (q45.run i)) q50 (Rep.reidx q15 q45) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q44 _ q46 q51 q47 :);
                                      have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J q10 u q44) _ q52 :); have q54 := (@Transfer.Prog.models_push q45.stage ((_ : PUnit.{1}) × Type u_2) (fun ρ => FMeasure ρ.2) q10
                                      (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) Transfer.Prog.empty I) (ieval u q44) (fun i => ⟨PUnit.unit, q2 (q7.run (q13.run (q45.run i)))⟩) (fun i => q14
                                      (q45.run i) (q46 i)) q48 q53 :); (Transfer.Prog.rep_read _ _ _ _ _ (@mass._proof_1 I (ieval u q44)) _ q54 :) :); have q57 := (opackOn_rep _ _ (fun j => mass (ieval u j)) _ _ (fun i j => FMeasure.mass
                                      (q14 i j)) (Rep.reidx (Rep.reidx q5 q7) q13) (@Transfer.tr_std q13.stage Type ℝ) q56 (HFinset.pred (supp q18)) :); have q58 := (@Transfer.Prog.models_push q13.stage ((_ : PUnit.{1}) × Type u_1)
                                      (fun ρ => FMeasure ρ.2) (HMeasure J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty J) q18 (fun i => ⟨PUnit.unit, q4 (q7.run (q13.run i))⟩) (fun
                                      (i : ShelfModel.Sample) => @FMeasure.count (q4 (q7.run (q13.run i))) (@Finset.univ (q4 (q7.run (q13.run i))) (Fintype.ofFinite (q4 (q7.run (q13.run i)))))) q19 q25 :);
                                      have q59 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr J (fixed ℝ)) _ q43 _ (fun i j => FMeasure.mass (q14 i j)) q58 q57 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _
                                      (@eval._proof_1 J q18 q43) _ q59 :); have q61 := (Transfer.tr_eq _ _ (mass (sum (ieval u))) (hsum fun j => mass (ieval u j)) _ _ q42 q60 :); have q64 := (fun (q62 : ShelfModel.Sample) => @q0 (q2 (q7.run
                                      (q13.run q62))) _ (q8 (q13.run q62)) (q14 q62) :); (Transfer.doneBase q13.stage _ (Transfer.finish _ _ q61 q64) :) :); (Transfer.discharge _ _ q16 _ _ q12 q66 :) :);
                                      (Transfer.dischargeProof _ _ _ qi1 _ q6 q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q68 :) :);
                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_2 + 1)) (Type u_2)) q70 :)
                                    exact Transfer.doneClose _ _ q72); rename_i qc1 qc0; clear I J mass_sum qc1 qc0 u h; intro I J _ u); rfl

theorem zero_eval (f : I → ℝˢ) : heval 0 f = 0 := by
  unfold heval; generalize opackOn _ f = g; (suffices q0 : ∀ {I : Type u_1} (g : I → ℝ), FMeasure.eval 0 g = 0 from (by
                                                set_option backward.isDefEq.respectTransparency false in
                                                have q19 := fun (q11 : ShelfModel.Stage) => have q17 := (fun (q12 : ShelfModel.Sample → Type u_1) (q13 : Rep q11 I q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
                                                  (GermKit.U.standard (Type u_1)) _ I _ q12 (@Transfer.Prog.models_empty q11) q13 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => FMeasure ρ.2) _ _ q14 :);
                                                  have q16 := (@Transfer.Prog.fits q11 ((_ : PUnit.{1}) × Type u_1) (fun ρ => FMeasure ρ.2) (fun ρ => 0) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard
                                                  (Type u_1)) Transfer.Prog.empty I) (HMeasure I) (fun i => ⟨PUnit.unit, q12 i⟩) q14 q15 :); (Transfer.doneBase q11 _ q16 :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 (Type (u_1 + 1)) (Type u_1)) q17 :)
                                                have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
                                                  (GermKit.U.standard (Type u_1)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i =>
                                                  ℝ) q4 (@Transfer.tr_std q1 Type ℝ) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q28 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2
                                                  (q7.run i) → ℝ) (q9 : Rep q7.stage g q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q7.run i))
                                                  (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q19) _ q10 :); have q21 := (Transfer.Prog.models_push _
                                                  (fun ρ => FMeasure ρ.2) (HMeasure I) _ 0 _ (fun i => 0) q10 q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr I (fixed ℝ)) _ g _ q8 q21 q9 :);
                                                  have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@eval._proof_1 I 0 g) _ q22 :); have q24 := (Transfer.tr_eq _ _ (eval 0 g) _ _ _ q23 (@Transfer.tr_std q7.stage ℝ 0) :); have q26 := (fun
                                                  (q25 : ShelfModel.Sample) => @q0 (q2 (q7.run q25)) (q8 q25) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q24 q26) :) :); (Transfer.discharge _ _ (Arr I (fixed ℝ)) _ _ q6 q28 :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q30 :)
                                                exact Transfer.doneClose _ _ q32); clear I zero_eval f g; intro I g); rfl

@[simp] theorem supp_zero : supp (0 : HMeasure I) = ∅ := by
  (suffices q0 : ∀ {x2 : Type u_1}, @Eq (Finset x2) (FMeasure.supp 0) ∅ from (by
      set_option backward.isDefEq.respectTransparency false in
      have q13 := fun (q5 : ShelfModel.Stage) => have q11 := (fun (q6 : ShelfModel.Sample → Type u_1) (q7 : Rep q5 I q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q6
        (@Transfer.Prog.models_empty q5) q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => FMeasure ρ.2) _ _ q8 :); have q10 := (@Transfer.Prog.fits q5 ((_ : PUnit.{1}) × Type u_1) (fun ρ => FMeasure ρ.2) (fun ρ => 0)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) (HMeasure I) (fun i => ⟨PUnit.unit, q6 i⟩) q8 q9 :); (Transfer.doneBase q5 _ q10 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 (Type (u_1 + 1)) (Type u_1)) q11 :)
      have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q13) _ q4 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure I) _ 0 _ (fun i => 0) q4 q14 :);
        have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@supp._proof_1 I 0) _ q15 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instEmptyCollectionEl._proof_1 I) _ q4 :); have q19 := (Transfer.finish _ _ (Transfer.tr_eq _ _
        (supp 0) _ _ _ q16 q17) (fun (q18 : ShelfModel.Sample) => @q0 (q2 q18)) :); (Transfer.doneBase q1 _ q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q20 :)
      exact Transfer.doneClose _ _ q22); clear I supp_zero; intro I)
  ext
  simp [FMeasure.mem_supp_iff]
  rfl

theorem supp_add (μ ν : HMeasure I) : supp (μ + ν) = supp μ ∪ supp ν := by
  (suffices q0 : ∀ {I : Type u_1} (μ ν : FMeasure I), FMeasure.supp (μ + ν) = FMeasure.supp μ ∪ FMeasure.supp ν from (by
      set_option backward.isDefEq.respectTransparency false in
      let q7 := HMeasure I
      let q25 := Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I
      have q33 := fun (q12 : ShelfModel.Stage) => have q31 := (fun (q13 : ShelfModel.Sample → Type u_1) (q14 : Rep q12 I q13) => have q29 := (fun (q15 : Reidx q12) (q16 : (i : ShelfModel.Sample) → FMeasure (q13 (q15.run i)))
        (q17 : Rep q15.stage μ q16) => have q27 := (fun (q18 : Reidx q15.stage) (q19 : (i : ShelfModel.Sample) → FMeasure (q13 (q15.run (q18.run i)))) (q20 : Rep q18.stage ν q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ =>
        Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q13 (q15.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q14 q15) q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ =>
        FMeasure ρ.2) q7 _ μ _ (fun i => q16 (q18.run i)) q21 (Rep.reidx q17 q18) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.1.2) q7 _ ν _ q19 q22 q20 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ =>
        FMeasure ρ.2) _ _ q21 :); have q26 := (@Transfer.Prog.fits q18.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type u_1) × FMeasure ρ.2) × FMeasure ρ.1.2) (fun ρ => FMeasure ρ.1.1.2) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Type u_1) × FMeasure ρ.2) (fun ρ => FMeasure ρ.1.2) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => FMeasure ρ.2) q7 q25 μ) ν) q7 (fun i => ⟨⟨⟨PUnit.unit, q13 (q15.run (q18.run i))⟩, q16
        (q18.run i)⟩, q19 i⟩) q23 q24 :); (Transfer.doneBase q18.stage _ q26 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q12 _ _ I q13 q14 q15))) q27 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q12 _ _ _ _ (@Transfer.Prog.models_push q12 (PUnit.{1}) _ _ _ I _ q13 (@Transfer.Prog.models_empty q12) q14)) q29 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 (Type (u_1 + 1)) (Type u_1)) q31 :)
      have q39 := @HFinset.instUnionEl._proof_1 I (supp μ) (supp ν)
      have q56 := fun (q1 : ShelfModel.Stage) => have q54 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q52 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → FMeasure (q2 (q4.run i)))
        (q6 : Rep q4.stage μ q5) => have q50 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → FMeasure (q2 (q4.run (q8.run i)))) (q10 : Rep q8.stage ν q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
        (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q7 _ μ _ (fun i =>
        q5 (q8.run i)) q11 (Rep.reidx q6 q8) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.1.2) q7 _ ν _ q9 q34 q10 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q33) _ q35 :);
        have q37 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q7 _ (μ + ν) _ (fun i => q5 (q8.run i) + q9 i) q11 q36 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@supp._proof_1 I (μ + ν)) _ q37 :);
        have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@supp._proof_1 I μ) _ q34 :); have q41 := (@Transfer.Prog.models_push q8.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) (HFinset I) q25 (supp μ) (fun i => ⟨PUnit.unit, q2
        (q4.run (q8.run i))⟩) (fun i => FMeasure.supp (q5 (q8.run i))) q11 q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q7 _ ν _ q9 q11 q10 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _
        (@supp._proof_1 I ν) _ q42 :); have q44 := (@Transfer.Prog.models_push q8.stage ((ρ : (_ : PUnit.{1}) × Type u_1) × Finset ρ.2) (fun ρ => Finset ρ.1.2) (HFinset I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ =>
        Finset ρ.2) (HFinset I) q25 (supp μ)) (supp ν) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run i))⟩, FMeasure.supp (q5 (q8.run i))⟩) (fun i => FMeasure.supp (q9 i)) q41 q43 :); have q45 := (Transfer.tr_eq _ _ (supp (μ + ν)) _ _ _ q38
        (Transfer.Prog.rep_read _ _ _ _ _ q39 _ q44) :); have q48 := (fun (q46 : ShelfModel.Sample) => @q0 (q2 (q4.run (q8.run q46))) (q5 (q8.run q46)) (q9 q46) :); (Transfer.doneBase q8.stage _ (Transfer.finish _ _ q45 q48) :) :);
        (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ I q2 q3 q4))) q50 :) :); (Transfer.discharge _ _ q7 _ _
        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q52 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q54 :)
      exact Transfer.doneClose _ _ q56); clear I supp_add μ ν; intro I μ ν)
  ext i
  simp only [FMeasure.mem_supp_iff_pos, Finset.mem_union]
  change 0 < μ.weight i + ν.weight i ↔ _
  have := μ.weight_nonneg i
  have := ν.weight_nonneg i
  grind

theorem supp_scale (a : ℝˢ) (μ : HMeasure I) : supp (scale a μ) ⊆ supp μ := by
  intro i
  rw [mem_supp, mem_supp]
  (suffices q0 : ∀ {I : Type u_1} (a : ℝ) (μ : FMeasure I) ⦃i : I⦄, 0 < FMeasure.weight (FMeasure.scale a μ) i → 0 < FMeasure.weight μ i from (by
      set_option backward.isDefEq.respectTransparency false in
      let q9 := HMeasure I
      have q34 := fun (q15 : ShelfModel.Stage) => have q32 := (fun (q16 : ShelfModel.Sample → Type u_1) (q17 : Rep q15 I q16) => have q30 := (fun (q18 : Reidx q15) (q19 : (i : ShelfModel.Sample) → FMeasure (q16 (q18.run i)))
        (q20 : Rep q18.stage μ q19) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q16 (q18.run i)) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx q17 q18) :);
        have q26 := (Transfer.Prog.rep_readType _ (fun ρ => FMeasure ρ.2) _ _ q23 :); have q28 := (fun (q21 : ShelfModel.Sample → ℝ) (q22 : Rep q18.stage a q21) => have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ a _ q21 q23 q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.1.2) q9 _ μ _ q19 q24 q20 :); have q27 := (@Transfer.Prog.fits q18.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × ℝ) × FMeasure ρ.1.2)
        (fun ρ => FMeasure ρ.1.1.2) (fun ρ => FMeasure.scale ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × ℝ) (fun ρ => FMeasure ρ.1.2) q9 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => ℝ) (fixed ℝ)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) a) μ) q9 (fun i => ⟨⟨⟨PUnit.unit, q16 (q18.run i)⟩, q21 i⟩, q19 i⟩) q25 q26 :); (Transfer.doneBase q18.stage _ q27 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18.stage Type ℝ) q28 :) :); (Transfer.discharge _ _ q9 _ _ (@Transfer.Prog.rep_readType q15 _ _ _ _ (@Transfer.Prog.models_push q15 (PUnit.{1}) _ _ _ I _ q16
        (@Transfer.Prog.models_empty q15) q17)) q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 (Type (u_1 + 1)) (Type u_1)) q32 :)
      have q60 := fun (q1 : ShelfModel.Stage) => have q58 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q56 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 a q4) => have q54 := (fun (q6 : Reidx q1)
        (q7 : (i : ShelfModel.Sample) → FMeasure (q2 (q6.run i))) (q8 : Rep q6.stage μ q7) => have q52 := (fun (q10 : Reidx q6.stage) (q11 : (i : ShelfModel.Sample) → q2 (q6.run (q10.run i))) (q12 : Rep q10.stage i q11) =>
        have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q10.stage) (@Transfer.tr_std q10.stage ℝ 0) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
        (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q6.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q6) q10) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ a _ (fun i =>
        q4 (q6.run (q10.run i))) q14 (Rep.reidx (Rep.reidx q5 q6) q10) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.1.2) q9 _ μ _ (fun i => q7 (q10.run i)) q35 (Rep.reidx q8 q10) :);
        have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q34) _ q36 :); have q38 := (@Transfer.Prog.models_push q10.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => FMeasure ρ.2) q9 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) (scale a μ) (fun i => ⟨PUnit.unit, q2 (q6.run (q10.run i))⟩) (fun i => FMeasure.scale (q4 (q6.run (q10.run i))) (q7 (q10.run i))) q14 q37 :);
        have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q11 q38 q12 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@weight._proof_1 I (scale a μ) i) _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ (weight (scale a μ) i) _ (fun i => FMeasure.weight (FMeasure.scale (q4 (q6.run (q10.run i))) (q7 (q10.run i))) (q11 i)) q13 q40 :); have q42 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q41 :);
        have q43 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q9 _ μ _ (fun i => q7 (q10.run i)) q14 (Rep.reidx q8 q10) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q11 q43 q12 :);
        have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@weight._proof_1 I μ i) _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (weight μ i) _ (fun i => FMeasure.weight (q7 (q10.run i)) (q11 i)) q13 q45 :);
        have q47 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q46 :); have q50 := (fun (q48 : ShelfModel.Sample) => @q0 (q2 (q6.run (q10.run q48))) (q4 (q6.run (q10.run q48))) (q7 (q10.run q48)) (q11 q48) :);
        have q51 := (Transfer.finish _ _ (Transfer.tr_arrow _ _ _ _ q42 q47) q50 :); (Transfer.doneBase q10.stage _ q51 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q6) q52 :) :); (Transfer.discharge _ _ q9 _ _
        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q56 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q58 :)
      exact Transfer.doneClose _ _ q60); clear I supp_scale a μ i; intro I a μ i); exact fun h => pos_of_mul_pos_right h (le_max_right ..)

theorem supp_sum [Testable J] [HFinite J] {μ : J → HMeasure I} (h : Legal μ) {i : I} :
    i ∈ supp (sum μ) ↔ ∃ j, i ∈ supp (μ j) := by
  obtain ⟨u,rfl⟩ := h.internal
  (suffices q0 : ∀ {x10 : Type u_2}, ∀ {x11 : Type u_1}, ∀ [x12 : Finite x11], ∀ (x13 : x11 → FMeasure x10), ∀ {x14 : x10}, @Iff (@Membership.mem x10 (Finset x10) _ (@FMeasure.supp x10 (@FMeasure.bind x11 x10 (@FMeasure.count x11
     (@Finset.univ x11 (@Fintype.ofFinite x11 (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x11⟩, x12⟩)))) (fun x => x13 x))) x14) (∃ j, x14 ∈ FMeasure.supp (x13 j)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q10 := HMeasure I
      let q16 := Arr J q10
      have q21 := @bind._proof_1 J I (count (HFinset.univ J)) (ieval u)
      have q84 := fun (q1 : ShelfModel.Stage) => have q82 := (fun (q2 : ShelfModel.Sample → Type u_2) (q3 : Rep q1 I q2) => have q80 := (fun (q4 : ShelfModel.Sample → Type u_1) (q5 : Rep q1 J q4) => have q6 := (Transfer.tr_fact
        (IsHFinite J) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ J _ q4 (@Transfer.Prog.models_empty q1) q5)) :); have q79 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), Finite (q4
        (q7.run i))) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ J _ (fun i => q4 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q5 q7) :);
        have q11 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ q10 _ (fun i => FMeasure (q2 (q7.run i))) q9 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _
        (@Transfer.Prog.models_empty q7.stage) (@Rep.reidx q1 _ _ I q2 q3 q7))) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q78 := (fun (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → q4
        (q7.run (q13.run i)) → FMeasure (q2 (q7.run (q13.run i)))) (q15 : Rep q13.stage u q14) => have q76 := (fun (q17 : Reidx q13.stage) (q18 : (i : ShelfModel.Sample) → q2 (q7.run (q13.run (q17.run i)))) (q19 : Rep q17.stage i q18) =>
        have q20 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ I _ (fun i => q2 (q7.run (q13.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q7) q13) q17) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ J _ (fun i => q4 (q7.run (q13.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx
        (Rep.reidx (Rep.reidx q5 q7) q13) q17) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ I _ (fun i => q2 (q7.run (q13.run (q17.run i)))) q22 (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q7) q13) q17) :); have q25 := (fun (q24 : ShelfModel.Sample) => q8 (q13.run (q17.run q24)) :); have q26 := (@Transfer.Prog.models_assumeProof q17.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finite ρ.2) _
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty J) qi1 (fun i => ⟨PUnit.unit, q4 (q7.run (q13.run (q17.run i)))⟩) q25 q22 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _
        (@HFinset.univ._proof_2 _ qi1) _ q26 :); have q28 := (@Transfer.Prog.models_push q17.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) (HFinset J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard
        (Type u_1)) Transfer.Prog.empty J) (HFinset.univ J) (fun i => ⟨PUnit.unit, q4 (q7.run (q13.run (q17.run i)))⟩) (fun (x37 : ShelfModel.Sample) => @Finset.univ (q4 (q7.run (q13.run (q17.run x37)))) (Fintype.ofFinite (q4 (q7.run
        (q13.run (q17.run x37)))))) q22 q27 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@count._proof_1 J (HFinset.univ J)) _ q28 :); have q30 := (@Transfer.Prog.models_push q17.stage ((_ : (_ : PUnit.{1}) × Type u_1) × Type u_2)
        (fun ρ => FMeasure ρ.1.2) (HMeasure J) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard
        (Type u_1)) Transfer.Prog.empty J) I) (count (HFinset.univ J)) (fun i => ⟨⟨PUnit.unit, q4 (q7.run (q13.run (q17.run i)))⟩, q2 (q7.run (q13.run (q17.run i)))⟩) (fun (x39 : ShelfModel.Sample) => @FMeasure.count (q4 (q7.run (q13.run
        (q17.run x39)))) (@Finset.univ (q4 (q7.run (q13.run (q17.run x39)))) (Fintype.ofFinite (q4 (q7.run (q13.run (q17.run x39))))))) q23 q29 :); have q44 := (fun (q31 : Obj.El J) (q32 : Reidx q17.stage)
        (q33 : (i : ShelfModel.Sample) → q4 (q7.run (q13.run (q17.run (q32.run i))))) (q34 : Rep q32.stage q31 q33) => have q35 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q7) q13) q17) q32 :); have q36 := (Transfer.Prog.models_push _
        (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ J _ (fun i => q4 (q7.run (q13.run (q17.run (q32.run i))))) (@Transfer.Prog.models_empty q32.stage) q35 :); have q37 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q7) q13) q17) q32 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ I _ (fun i => q2 (q7.run (q13.run (q17.run (q32.run i)))))
        (@Transfer.Prog.models_empty q32.stage) q37 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => FMeasure ρ.2) _ _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ q10 _
        (fun i => FMeasure (q2 (q7.run (q13.run (q17.run (q32.run i)))))) q36 q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q16 _ u _ (fun i => q14 (q17.run (q32.run i))) q40 (@Rep.reidx _ q16 _ u _
        (@Rep.reidx _ q16 _ u q14 q15 q17) q32) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q31 _ q33 q41 q34 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J q10 u q31) _ q42 :) :);
        have q45 := (opack_rep _ q10 (ieval u) _ _ (fun i x => q14 (q17.run i) x) (Rep.reidx (Rep.reidx (Rep.reidx q5 q7) q13) q17) (@Transfer.Prog.rep_readType _ _ _ _ _ q20) q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2 → FMeasure ρ.1.2) q16 _ (opack (ieval u)) _ (fun i x => q14 (q17.run i) x) q30 q45 :); have q47 := (@Transfer.Prog.models_push q17.stage ((_ : PUnit.{1}) × Type u_2) (fun ρ => FMeasure ρ.2) q10
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) Transfer.Prog.empty I) (sum (ieval u)) (fun i => ⟨PUnit.unit, q2 (q7.run (q13.run (q17.run i)))⟩) (fun (x43 : ShelfModel.Sample) => @FMeasure.bind (q4
        (q7.run (q13.run (q17.run x43)))) (q2 (q7.run (q13.run (q17.run x43)))) (@FMeasure.count (q4 (q7.run (q13.run (q17.run x43)))) (@Finset.univ (q4 (q7.run (q13.run (q17.run x43)))) (Fintype.ofFinite (q4 (q7.run (q13.run
        (q17.run x43))))))) (fun x => q14 (q17.run x43) x)) q20 (Transfer.Prog.rep_read _ _ _ _ _ q21 _ q46) :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@supp._proof_1 I (sum (ieval u))) _ q47 :);
        have q49 := (@Transfer.Prog.models_push q17.stage ((_ : PUnit.{1}) × Type u_2) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) Transfer.Prog.empty I) (supp (sum
        (ieval u))) (fun i => ⟨PUnit.unit, q2 (q7.run (q13.run (q17.run i)))⟩) (fun (x45 : ShelfModel.Sample) => @FMeasure.supp (q2 (q7.run (q13.run (q17.run x45)))) (@FMeasure.bind (q4 (q7.run (q13.run (q17.run x45)))) (q2 (q7.run (q13.run
        (q17.run x45)))) (@FMeasure.count (q4 (q7.run (q13.run (q17.run x45)))) (@Finset.univ (q4 (q7.run (q13.run (q17.run x45)))) (Fintype.ofFinite (q4 (q7.run (q13.run (q17.run x45))))))) (fun x => q14 (q17.run x45) x))) q20 q48 :);
        have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q18 q49 q19 :); have q51 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q50 :); have q70 := (fun (q52 : Obj.El J) (q53 : Reidx q17.stage)
        (q54 : (i : ShelfModel.Sample) → q4 (q7.run (q13.run (q17.run (q53.run i))))) (q55 : Rep q53.stage q52 q54) => have q56 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q7) q13) q17) q53 :); have q57 := (Transfer.Prog.models_push _
        (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ J _ (fun i => q4 (q7.run (q13.run (q17.run (q53.run i))))) (@Transfer.Prog.models_empty q53.stage) q56 :); have q58 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q7) q13) q17) q53 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ I _ (fun i => q2 (q7.run (q13.run (q17.run (q53.run i)))))
        (@Transfer.Prog.models_empty q53.stage) q58 :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => FMeasure ρ.2) _ _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ q10 _
        (fun i => FMeasure (q2 (q7.run (q13.run (q17.run (q53.run i)))))) q57 q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q16 _ u _ (fun i => q14 (q17.run (q53.run i))) q61 (@Rep.reidx _ q16 _ u _
        (@Rep.reidx _ q16 _ u q14 q15 q17) q53) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q52 _ q54 q62 q55 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J q10 u q52) _ q63 :);
        have q65 := (@Transfer.Prog.models_push q53.stage ((_ : PUnit.{1}) × Type u_2) (fun ρ => FMeasure ρ.2) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) Transfer.Prog.empty I) (ieval u q52)
        (fun i => ⟨PUnit.unit, q2 (q7.run (q13.run (q17.run (q53.run i))))⟩) (fun i => q14 (q17.run (q53.run i)) (q54 i)) q59 q64 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@supp._proof_1 I (ieval u q52)) _ q65 :);
        have q67 := (@Transfer.Prog.models_push q53.stage ((_ : PUnit.{1}) × Type u_2) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) Transfer.Prog.empty I) (supp
        (ieval u q52)) (fun i => ⟨PUnit.unit, q2 (q7.run (q13.run (q17.run (q53.run i))))⟩) (fun i => FMeasure.supp (q14 (q17.run (q53.run i)) (q54 i))) q59 q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ (fun i =>
        q18 (q53.run i)) q67 (Rep.reidx q19 q53) :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q68 :) :); have q71 := (@Transfer.tr_ex q17.stage J (fun i => q4 (q7.run (q13.run (q17.run i)))) (fun j => i ∈ supp (ieval u j))
        (fun i j => q18 i ∈ FMeasure.supp (q14 (q17.run i) j)) (Rep.reidx (Rep.reidx (Rep.reidx q5 q7) q13) q17) q70 :); have q74 := (fun (q72 : ShelfModel.Sample) => @q0 (q2 (q7.run (q13.run (q17.run q72)))) _ (q8 (q13.run (q17.run q72)))
        (q14 (q17.run q72)) (q18 q72) :); have q75 := (Transfer.finish _ _ (Transfer.tr_iff _ _ _ _ q51 q71) q74 :); (Transfer.doneBase q17.stage _ q75 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q7) q13) q76 :) :);
        (Transfer.discharge _ _ q16 _ _ q12 q78 :) :); (Transfer.dischargeProof _ _ _ qi1 _ q6 q79 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q80 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_2 + 1)) (Type u_2)) q82 :)
      exact Transfer.doneClose _ _ q84); rename_i qc1 qc0; clear I J supp_sum qc1 qc0 i u h; intro I J _ u i)
  let := Fintype.ofFinite J
  simp [FMeasure.mem_supp_iff, FMeasure.weight_bind, Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => FMeasure.weight_nonneg _ _)]

@[simp] theorem supp_dirac (i : I) : supp (dirac i) = {i} := by
  (suffices q0 : ∀ {I : Type u_1} (i : I), FMeasure.supp (FMeasure.dirac i) = {i} from (by
      set_option backward.isDefEq.respectTransparency false in
      have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q17 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2 (q4.run i)) (q6 : Rep q4.stage i q5) =>
        have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2) I _ i _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@dirac._proof_1 I i) _ q8 :); have q10 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => FMeasure ρ.2) (HMeasure I)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) (dirac i) (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i => FMeasure.dirac (q5 i)) q7 q9 :);
        have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@supp._proof_1 I (dirac i)) _ q10 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instSingletonEl._proof_1 I i) _ q8 :); have q13 := (Transfer.tr_eq _ _ (supp
        (dirac i)) _ _ _ q11 q12 :); have q15 := (fun (q14 : ShelfModel.Sample) => @q0 (q2 (q4.run q14)) (q5 q14) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q13 q15) :) :); (Transfer.discharge _ _ _ _ _ q3 q17 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q18 :)
      exact Transfer.doneClose _ _ q20); clear I supp_dirac i; intro I i); ext j
  simp [FMeasure.mem_supp_iff, FMeasure.weight]

open Growth

theorem slim_iff (μ : HMeasure I) :
    SlimSupport μ ↔ (HFinset.card (supp μ) : ℝˢ) ≼ₐ[horizonH] 1 := by
  rw [← HFinset.hcard_sub,← testable_iff_card]
  exact ⟨fun _ => SlimSupport.test,fun h => ⟨h⟩⟩

instance : SlimSupport (0 : HMeasure I) := by
  rw [slim_iff,supp_zero]
  have : (HFinset.card (∅ : HFinset I) : ℝˢ) = 0 := by (suffices q0 : ∀ {x3 : Type u_1}, @Eq ℝ (@Nat.cast ℝ _ (@Finset.card x3 ∅)) 0 from (by
                                                           set_option backward.isDefEq.respectTransparency false in
                                                           let q4 := HFinset.card.{u_1} (I := I) ∅
                                                           have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
                                                             (GermKit.U.standard (Type u_1)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instEmptyCollectionEl._proof_1 I) _ q5 :);
                                                             have q7 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ ∅ _ (fun i => ∅) q5 q6 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _
                                                             (@HFinset.card._proof_1 I ∅) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun (i : ShelfModel.Sample) => Finset.card.{u_1} (α := q2 i) ∅)
                                                             (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ q9 :); have q11 := (Transfer.tr_eq _ _
                                                             (hnatCast q4) _ _ _ q10 (@Transfer.tr_std q1 ℝ 0) :); have q13 := (Transfer.finish _ _ q11 (fun (q12 : ShelfModel.Sample) => @q0 (q2 q12)) :); (Transfer.doneBase q1 _ q13 :) :);
                                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q14 :)
                                                           exact Transfer.doneClose _ _ q16); clear I instSlimSupportOfNatEl; intro I); simp
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   have q5 := fun (q2 : ¬Tropic.Cmp q4 horizonH (hnatCast (HFinset.card.{u_1} (I := I) ∅)) (Tropic.Step.one q4)) => Tropic.Step.cmp_z _ _ _ _ q2 this
   have q6 := fun (q1 : ¬Grow horizonH (hnatCast (HFinset.card.{u_1} (I := I) ∅)) (OfNat.ofNat (nat_lit 1))) => q1 (byContradiction q5)
   exact byContradiction q6)

instance (i : I) : SlimSupport (dirac i) := by
  rw [slim_iff,supp_dirac]
  have : (HFinset.card ({i} : HFinset I) : ℝˢ) = 1 := by (suffices q0 : ∀ {x4 : Type u_1}, ∀ (x5 : x4), @Eq ℝ (Nat.cast (Finset.card {x5})) 1 from (by
                                                             set_option backward.isDefEq.respectTransparency false in
                                                             let q7 : (Obj.El (HFinset I)) := {i}
                                                             have q8 := @hnatCast._proof_1 ℝ Real.instNatCast (HFinset.card q7)
                                                             have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q19 := (fun (q4 : Reidx q1)
                                                               (q5 : (i : ShelfModel.Sample) → q2 (q4.run i)) (q6 : Rep q4.stage i q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _
                                                               (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) I _ i _ q5 q9 q6 :);
                                                               have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instSingletonEl._proof_1 I i) _ q10 :); have q12 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Type u_1)
                                                               (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) q7 (fun i => ⟨PUnit.unit, q2
                                                               (q4.run i)⟩) (fun i => {q5 i}) q9 q11 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 I q7) _ q12 :); have q14 := (Transfer.Prog.models_push _
                                                               (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card q7) _ (fun i => Finset.card {q5 i}) (@Transfer.Prog.models_empty q4.stage) q13 :); have q15 := (Transfer.tr_eq _ _ (hnatCast
                                                               (HFinset.card q7)) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q14) (@Transfer.tr_std q4.stage ℝ 1) :); have q17 := (fun (q16 : ShelfModel.Sample) => @q0 (q2 (q4.run q16))
                                                               (q5 q16) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q15 q17) :) :); (Transfer.discharge _ _ _ _ _ q3 q19 :) :);
                                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q20 :)
                                                             exact Transfer.doneClose _ _ q22); clear I instSlimSupportDirac i; intro I i); simp
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Hy ℝ) := hnatCast (HFinset.card {i})
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
   have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) }) 2 (Tropic.Op.sub q5 q2 q6) 7 rfl rfl
   have q11 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q6) this)
   have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) }) 0 q6 7 rfl rfl
   have q20 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) }) 1 q2 7 rfl rfl
   have q22 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
   have q24 := fun (q1 : ¬Grow horizonH q2 1) => have q17 := (fun (q15 : Tropic.Good q5 true true q2) => have q16 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (HFinset.card {i})) q15 :); (Tropic.Step.cmp_z q5 horizonH q2 q6 q1 q16 :) :);
     have q19 := (fun (q9 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 q6) => have q13 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q12 q9) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q10 q11) :); have q14 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q6 _
     (@Tropic.spot_intro q5 _ 0 q6 7 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (@Tropic.Op.subRow q5 q2 q6))) _ q13 :); (Tropic.Lin.finish q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2)
     fun h => Tropic.Op.sub q5 q2 q6) }) true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot
     (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q14 0
     (@Tropic.checked q5 _ _ 7 rfl rfl) q17 :) :); have q21 := (Tropic.Mag.weak _ _ _ _ _ _ q20 _ _ q12 (byContradiction q19) (Tropic.Step.cmp_z q5 horizonH q2 q6 q1) (Tropic.Mag.twoMark q5 horizonH) :);
     have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q20 q1 q8 _ q21 q22 :); (Tropic.Mag.finish _ _ q23 :)
   exact byContradiction q24)

instance (μ ν : HMeasure I) [SlimSupport μ] [SlimSupport ν] : SlimSupport (μ+ν) := by
  rw [slim_iff,supp_add]
  have : (HFinset.card (supp μ ∪ supp ν) : ℝˢ) ≤
      (HFinset.card (supp μ) : ℝˢ) + HFinset.card (supp ν) := by
    (suffices q0 : ∀ {I : Type u_1} (μ ν : FMeasure I), Nat.cast (Finset.card (FMeasure.supp μ ∪ FMeasure.supp ν)) ≤ HAdd.hAdd (α := ℝ) (Nat.cast (Finset.card (FMeasure.supp μ))) (Nat.cast (Finset.card (FMeasure.supp ν))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q10 := supp μ
        let q11 := supp ν
        let q12 := q10 ∪ q11
        let q13 := HFinset.card q12
        let q26 : (Hy ℝ) := hnatCast (HFinset.card q10)
        let q27 : (Hy ℝ) := hnatCast (HFinset.card q11)
        have q28 := @hnatCast._proof_1 ℝ Real.instNatCast (HFinset.card q10)
        have q32 := @hnatCast._proof_1 ℝ Real.instNatCast (HFinset.card q11)
        have q49 := fun (q1 : ShelfModel.Stage) => have q47 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q45 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → FMeasure (q2 (q4.run i)))
          (q6 : Rep q4.stage μ q5) => have q43 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → FMeasure (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage ν q8) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
          (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@supp._proof_1 I μ) _
          (@Transfer.Prog.models_push _ _ _ _ _ μ _ _ q14 (@Rep.reidx _ _ _ μ q5 q6 q7)) :); have q16 := (@Transfer.Prog.models_push q7.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) (HFinset I)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) q10 (fun i => ⟨PUnit.unit, q2 (q4.run (q7.run i))⟩) (fun i => FMeasure.supp (q5 (q7.run i))) q14 q15 :);
          have q17 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure I) _ ν _ q8 q14 q9 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@supp._proof_1 I ν) _ q17 :); have q19 := (@Transfer.Prog.models_push q7.stage
          ((ρ : (_ : PUnit.{1}) × Type u_1) × Finset ρ.2) (fun ρ => Finset ρ.1.2) (HFinset I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1)
          (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) q10) q11 (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q7.run i))⟩, FMeasure.supp (q5 (q7.run i))⟩) (fun i => FMeasure.supp (q8 i)) q16 q18 :);
          have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instUnionEl._proof_1 I q10 q11) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ q12 _ (fun i => FMeasure.supp (q5
          (q7.run i)) ∪ FMeasure.supp (q8 i)) q14 q20 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 I q12) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i => Finset.card
          (FMeasure.supp (q5 (q7.run i)) ∪ FMeasure.supp (q8 i))) (@Transfer.Prog.models_empty q7.stage) q22 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q13) _ q23 :);
          have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q13) _ (fun i => Nat.cast (Finset.card (FMeasure.supp (q5 (q7.run i)) ∪ FMeasure.supp (q8 i)))) (@Transfer.Prog.models_empty q7.stage) q24 :);
          have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 I q10) _ q16 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card q10) _ (fun i => Finset.card (FMeasure.supp (q5 (q7.run i))))
          (@Transfer.Prog.models_empty q7.stage) q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q26 _ (fun i => Nat.cast (Finset.card (FMeasure.supp (q5 (q7.run i))))) (@Transfer.Prog.models_empty q7.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q28 _ q30) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 I q11) _ (@Transfer.Prog.models_push _ _ _ _ _ q11 _ _ q14 q18) :); have q34 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card q11) _ (fun i => Finset.card (FMeasure.supp (q8 i))) (@Transfer.Prog.models_empty q7.stage) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q27 _ (fun i => Nat.cast
          (Finset.card (FMeasure.supp (q8 i)))) q31 (Transfer.Prog.rep_read _ _ _ _ _ q32 _ q34) :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q26 q27) _ q35 :);
          have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (q26 + q27) _ (fun i => Nat.cast (Finset.card (FMeasure.supp (q5 (q7.run i)))) + Nat.cast (Finset.card (FMeasure.supp (q8 i)))) q25 q36 :);
          have q38 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q37 :); have q41 := (fun (q39 : ShelfModel.Sample) => @q0 (q2 (q4.run (q7.run q39))) (q5 (q7.run q39)) (q8 q39) :); (Transfer.doneBase q7.stage _
          (Transfer.finish _ _ q38 q41) :) :); (Transfer.discharge _ _ (HMeasure I) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _)
          (@Rep.reidx q1 _ _ I q2 q3 q4))) q43 :) :); (Transfer.discharge _ _ (HMeasure I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q45 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q47 :)
        exact Transfer.doneClose _ _ q49); rename_i qc1 qc0; clear I instSlimSupportHAddEl μ ν qc1 qc0; intro I μ ν); exact_mod_cast Finset.card_union_le ..
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 : (Hy ℝ) := hnatCast (HFinset.card (supp μ ∪ supp ν))
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
   let q10 := Tropic.Step.two q5
   let q11 : (Hy ℝ) := hnatCast (HFinset.card (supp ν))
   let q12 : (Hy ℝ) := hnatCast (HFinset.card (supp μ))
   let q13 := q12 + q11
   let q14 := Tropic.Op.sub q5 q2 q13
   let q15 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => q11)) (Tropic.fork q5 3 (fun h => q12) (Tropic.fork q5 4 (fun h => q13) fun h => q14)) }
   have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q15 3 q12 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 2 q11 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 4 q13 11 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q13)
   have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q15 5 q14 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 4 q13 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q2 11 rfl rfl) (Tropic.Op.subRow q5 q2 q13)
   have q18 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17)
   have q28 := @Iff.mp _ (Tropic.Good q5 true true q14) (Tropic.Op.leSub q5 q2 q13) this
   have q29 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q15 5 q14 11 rfl rfl) q28
   have q39 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
   have q41 := fun (q1 : ¬Grow horizonH q2 1) => have q24 := (fun (q19 : Tropic.Cmp q5 q10 q2 q12) => have q20 := (Tropic.Step.cmp_link _ _ _ _ q19 (Tropic.Step.cmp_z q5 horizonH q2 q6 q1) :); have q21 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q15 3 q12 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 0 q6 11 rfl rfl) (@Iff.mp _ _ (@slim_iff I μ) (@inferInstance _ qi1)) q20 (Tropic.Mag.rootMark q5 horizonH) :); have q22 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q15 1 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 3 q12 11 rfl rfl) q19 (Tropic.Step.cmp_z q5 horizonH q2 q6 q1) (Tropic.Mag.twoMark q5 horizonH) :); have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q15 0 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q2 11 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q21 _ q22) (@Tropic.checked q5 q15 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q23 :) :);
     have q25 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q15 3 q12 11 rfl rfl) q24 :); have q26 := (Tropic.Lin.plus q5 q15 true q2 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
     (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 1))))) q18 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q25 :); have q33 := (fun (q31 : Tropic.Good q5 true true q2) => have q32 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (HFinset.card
     (supp μ ∪ supp ν))) q31 :); (Tropic.Step.cmp_z q5 horizonH q2 q6 q1 q32 :) :); have q35 := (fun (q9 : ¬Tropic.Cmp q5 q10 q2 q11) => have q27 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q15 2 q11 11 rfl rfl) q9 :);
     have q30 := (Tropic.Lin.plus q5 q15 true q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q27 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q29 :); (Tropic.Lin.finish q5 q15 true q2 true (Tropic.Pack.spot (Nat.pow 11 1))
     (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q30) 0 (@Tropic.checked q5 q15 _ 11 rfl rfl) q33 :) :);
     have q36 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q35) (Tropic.Step.cmp_z q5 horizonH q2 q6 q1) :); have q37 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 2 q11 11 rfl rfl) _ _
     (Tropic.spot_intro q5 q15 0 q6 11 rfl rfl) (Iff.mp (@slim_iff I ν) (@inferInstance _ qi2)) q36 (Tropic.Mag.rootMark q5 horizonH) :); have q38 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q2 11 rfl rfl) _ _
     (Tropic.spot_intro q5 q15 2 q11 11 rfl rfl) (byContradiction q35) (Tropic.Step.cmp_z q5 horizonH q2 q6 q1) (Tropic.Mag.twoMark q5 horizonH) :); have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q6 11 rfl rfl) _ _
     (Tropic.spot_intro q5 q15 1 q2 11 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q37 _ q38) q39 :); (Tropic.Mag.finish _ _ q40 :)
   exact byContradiction q41)

instance (a : ℝˢ) (μ : HMeasure I) [SlimSupport μ] : SlimSupport (scale a μ) := by
  rw [slim_iff]
  have e := supp_scale a μ
  have : (HFinset.card (supp (scale a μ)) : ℝˢ) ≤ HFinset.card (supp μ) := by
    (suffices q0 : ∀ {I : Type u_1} (a : ℝ) (μ : FMeasure I), (∀ ⦃i : I⦄, i ∈ FMeasure.supp (FMeasure.scale a μ) → i ∈ FMeasure.supp μ) → LE.le (α := ℝ) (Nat.cast (Finset.card (FMeasure.supp (FMeasure.scale a μ)))) (Nat.cast (Finset.card
       (FMeasure.supp μ))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q9 := HMeasure I
        let q27 := Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I
        have q35 := fun (q15 : ShelfModel.Stage) => have q33 := (fun (q16 : ShelfModel.Sample → Type u_1) (q17 : Rep q15 I q16) => have q31 := (fun (q18 : Reidx q15) (q19 : (i : ShelfModel.Sample) → FMeasure (q16 (q18.run i)))
          (q20 : Rep q18.stage μ q19) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q16 (q18.run i)) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx q17 q18) :);
          have q26 := (Transfer.Prog.rep_readType _ (fun ρ => FMeasure ρ.2) _ _ q23 :); have q29 := (fun (q21 : ShelfModel.Sample → ℝ) (q22 : Rep q18.stage a q21) => have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
          (fixed ℝ) _ a _ q21 q23 q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.1.2) q9 _ μ _ q19 q24 q20 :); have q28 := (@Transfer.Prog.fits q18.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × ℝ) × FMeasure ρ.1.2)
          (fun ρ => FMeasure ρ.1.1.2) (fun ρ => FMeasure.scale ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × ℝ) (fun ρ => FMeasure ρ.1.2) q9 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => ℝ)
          (fixed ℝ) q27 a) μ) q9 (fun i => ⟨⟨⟨PUnit.unit, q16 (q18.run i)⟩, q21 i⟩, q19 i⟩) q25 q26 :); (Transfer.doneBase q18.stage _ q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18.stage Type ℝ) q29 :) :);
          (Transfer.discharge _ _ q9 _ _ (@Transfer.Prog.rep_readType q15 _ _ _ _ (@Transfer.Prog.models_push q15 (PUnit.{1}) _ _ _ I _ q16 (@Transfer.Prog.models_empty q15) q17)) q31 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 (Type (u_1 + 1)) (Type u_1)) q33 :)
        let q41 := supp (scale a μ)
        let q53 := HFinset.card q41
        have q63 := @hnatCast._proof_1 ℝ Real.instNatCast (HFinset.card (supp μ))
        have q80 := fun (q1 : ShelfModel.Stage) => have q78 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q76 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 a q4) => have q74 := (fun (q6 : Reidx q1)
          (q7 : (i : ShelfModel.Sample) → FMeasure (q2 (q6.run i))) (q8 : Rep q6.stage μ q7) => have q49 := (fun (q10 : Obj.El I) (q11 : Reidx q6.stage) (q12 : (i : ShelfModel.Sample) → q2 (q6.run (q11.run i)))
          (q13 : Rep q11.stage q10 q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q6.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx
          (Rep.reidx q3 q6) q11) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ a _ (fun i => q4 (q6.run (q11.run i))) q14 (Rep.reidx (Rep.reidx q5 q6) q11) :); have q37 := (Transfer.Prog.models_push _ (fun ρ =>
          FMeasure ρ.1.2) q9 _ μ _ (fun i => q7 (q11.run i)) q36 (Rep.reidx q8 q11) :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q35) _ q37 :); have q39 := (@Transfer.Prog.models_push q11.stage
          ((_ : PUnit.{1}) × Type u_1) (fun ρ => FMeasure ρ.2) q9 q27 (scale a μ) (fun i => ⟨PUnit.unit, q2 (q6.run (q11.run i))⟩) (fun i => FMeasure.scale (q4 (q6.run (q11.run i))) (q7 (q11.run i))) q14 q38 :);
          have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@supp._proof_1 I (scale a μ)) _ q39 :); have q42 := (@Transfer.Prog.models_push q11.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) (HFinset I) q27 q41 (fun i =>
          ⟨PUnit.unit, q2 (q6.run (q11.run i))⟩) (fun i => FMeasure.supp (FMeasure.scale (q4 (q6.run (q11.run i))) (q7 (q11.run i)))) q14 q40 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q10 _ q12 q42 q13 :);
          have q44 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q43 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@supp._proof_1 I μ) _ (@Transfer.Prog.models_push _ _ _ q9 q27 μ _ _ q14 (Rep.reidx q8 q11)) :);
          have q46 := (@Transfer.Prog.models_push q11.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) (HFinset I) q27 (supp μ) (fun i => ⟨PUnit.unit, q2 (q6.run (q11.run i))⟩) (fun i => FMeasure.supp (q7 (q11.run i))) q14 q45 :);
          have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q10 _ q12 q46 q13 :); have q48 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q47 :); (Transfer.tr_arrow _ _ _ _ q44 q48 :) :);
          have q50 := (Transfer.tr_all _ _ (fun ⦃i⦄ => i ∈ q41 → i ∈ supp μ) (fun i ⦃i_1⦄ => i_1 ∈ FMeasure.supp (FMeasure.scale (q4 (q6.run i)) (q7 i)) → i_1 ∈ FMeasure.supp (q7 i)) (Rep.reidx q3 q6) q49 :); have q73 := (fun
          (q51 : Reidx q6.stage) (q52 : ∀ (i : ShelfModel.Sample) ⦃i_1 : q2 (q6.run (q51.run i))⦄, i_1 ∈ FMeasure.supp (FMeasure.scale (q4 (q6.run (q51.run i))) (q7 (q51.run i))) → i_1 ∈ FMeasure.supp (q7 (q51.run i))) =>
          have q54 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q6.run (q51.run i))) (@Transfer.Prog.models_empty q51.stage) (Rep.reidx (Rep.reidx q3 q6) q51) :);
          have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q35) _ (@Transfer.Prog.models_push _ _ _ q9 _ μ _ _ (@Transfer.Prog.models_push _ _ _ _ q27 a _ _ q54 (@Rep.reidx _ _ _ a _ (Rep.reidx q5 q6) q51))
          (@Rep.reidx _ q9 _ μ q7 q8 q51)) :); have q56 := (@Transfer.Prog.models_push q51.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => FMeasure ρ.2) q9 q27 (scale a μ) (fun i => ⟨PUnit.unit, q2 (q6.run (q51.run i))⟩) (fun i =>
          FMeasure.scale (q4 (q6.run (q51.run i))) (q7 (q51.run i))) q54 q55 :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@supp._proof_1 I (scale a μ)) _ q56 :); have q58 := (@Transfer.Prog.models_push q51.stage
          ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) (HFinset I) q27 q41 (fun i => ⟨PUnit.unit, q2 (q6.run (q51.run i))⟩) (fun i => FMeasure.supp (FMeasure.scale (q4 (q6.run (q51.run i))) (q7 (q51.run i)))) q54 q57 :);
          have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 I q41) _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q53 _ (fun i => Finset.card (FMeasure.supp (FMeasure.scale (q4 (q6.run
          (q51.run i))) (q7 (q51.run i))))) (@Transfer.Prog.models_empty q51.stage) q59 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q53) _ q60 :); have q62 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q53) _ (fun i => Nat.cast (Finset.card (FMeasure.supp (FMeasure.scale (q4 (q6.run (q51.run i))) (q7 (q51.run i)))))) (@Transfer.Prog.models_empty q51.stage) q61 :);
          have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (@supp._proof_1 I μ) _ (@Transfer.Prog.models_push _ _ _ q9 q27 μ _ _ q54 (@Rep.reidx _ q9 _ μ q7 q8 q51)) :); have q65 := (@Transfer.Prog.models_push q51.stage
          ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) (HFinset I) q27 (supp μ) (fun i => ⟨PUnit.unit, q2 (q6.run (q51.run i))⟩) (fun i => FMeasure.supp (q7 (q51.run i))) q54 q64 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _
          (@HFinset.card._proof_1 I (supp μ)) _ q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card (supp μ)) _ (fun i => Finset.card (FMeasure.supp (q7 (q51.run i))))
          (@Transfer.Prog.models_empty q51.stage) q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (HFinset.card (supp μ))) _ (fun i => Nat.cast (Finset.card (FMeasure.supp (q7 (q51.run i))))) q62
          (Transfer.Prog.rep_read _ _ _ _ _ q63 _ q67) :); have q69 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q68 :); have q71 := (fun (q70 : ShelfModel.Sample) => q0 _ _ (q52 q70) :); (Transfer.doneBase q51.stage _
          (Transfer.finish _ _ q69 q71) :) :); (Transfer.dischargeProof _ _ _ e _ q50 q73 :) :); (Transfer.discharge _ _ q9 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2
          (@Transfer.Prog.models_empty q1) q3)) q74 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q78 :)
        exact Transfer.doneClose _ _ q80); rename_i qc0; clear I instSlimSupportScale a μ qc0 e; intro I a μ e)
    exact_mod_cast Finset.card_le_card e
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 : (Hy ℝ) := hnatCast (HFinset.card (supp (scale a μ)))
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
   let q10 : (Hy ℝ) := hnatCast (HFinset.card (supp μ))
   let q11 := Tropic.Op.sub q5 q2 q10
   let q12 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => q10) fun h => q11) }
   have q14 := @Iff.mp _ (Tropic.Good q5 true true q11) (Tropic.Op.leSub q5 q2 q10) this
   have q15 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q12 3 q11 7 rfl rfl) q14
   have q26 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
   have q28 := fun (q1 : ¬Grow horizonH q2 1) => have q20 := (fun (q18 : Tropic.Good q5 true true q2) => have q19 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (HFinset.card (supp (scale a μ)))) q18 :);
     (Tropic.Step.cmp_z q5 horizonH q2 q6 q1 q19 :) :); have q22 := (fun (q9 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 q10) => have q13 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q12 2 q10 7 rfl rfl) q9 :);
     have q16 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q13 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) q15 :); have q17 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _
     (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) q10 _ (@Tropic.spot_intro q5 _ 2 q10 7 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (@Tropic.Op.subRow q5 q2 q10))) _ q16 :);
     (Tropic.Lin.finish q5 q12 true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q17 0 (@Tropic.checked q5 q12 _ 7 rfl rfl) q20 :) :);
     have q23 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q22) (Tropic.Step.cmp_z q5 horizonH q2 q6 q1) :); have q24 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 2 q10 7 rfl rfl) _ _
     (Tropic.spot_intro q5 q12 0 q6 7 rfl rfl) (Iff.mp (@slim_iff I μ) (@inferInstance _ qi1)) q23 (Tropic.Mag.rootMark q5 horizonH) :); have q25 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 1 q2 7 rfl rfl) _ _
     (Tropic.spot_intro q5 q12 2 q10 7 rfl rfl) (byContradiction q22) (Tropic.Step.cmp_z q5 horizonH q2 q6 q1) (Tropic.Mag.twoMark q5 horizonH) :); have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q6 7 rfl rfl) _ _
     (Tropic.spot_intro q5 q12 1 q2 7 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q24 _ q25) q26 :); (Tropic.Mag.finish _ _ q27 :)
   exact byContradiction q28)

set_option maxHeartbeats 4000000 in
theorem slim_sum [Testable J] [HFinite J] {μ : J → HMeasure I} [∀ j, SlimSupport (μ j)]
    (h : Legal μ) : SlimSupport (sum μ) := by
  obtain ⟨u,rfl⟩ := h.internal
  let B := opack (fun j => SupportObj (u j))
  have eB : ∀ j, ieval B j = SupportObj (u j) := by unfold B; (suffices q0 : ∀ {J : Type u_1} {I : Type u_2} (u : J → FMeasure I) (j : J), (fun j => ↥(FMeasure.supp (u j))) j = ↥(FMeasure.supp (u j)) from (by
                                                                  set_option backward.isDefEq.respectTransparency false in
                                                                  let q6 := GermKit.U.standard (Type u_2)
                                                                  let q10 := HMeasure I
                                                                  let q20 := opack fun j => SupportObj (ieval u j)
                                                                  let q32 := Transfer.Prog.push PUnit.{1} (fun ρ => Type u_2) q6 Transfer.Prog.empty I
                                                                  have q70 := fun (q1 : ShelfModel.Stage) => have q68 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 J q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                    Type u_1) (GermKit.U.standard (Type u_1)) _ J _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q66 := (fun (q4 : ShelfModel.Sample → Type u_2) (q5 : Rep q1 I q4) =>
                                                                    have q8 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) q6 _ I _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                    FMeasure ρ.2) _ _ q8 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) q6 _ q10 _ (fun i => FMeasure (q4 i)) q7 q9 :);
                                                                    have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q65 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → q2 (q13.run i) → FMeasure
                                                                    (q4 (q13.run i))) (q15 : Rep q13.stage u q14) => have q59 := (fun (q16 : Obj.El J) (q17 : Reidx q13.stage) (q18 : (i : ShelfModel.Sample) → q2 (q13.run (q17.run i)))
                                                                    (q19 : Rep q17.stage q16 q18) => have q21 := (@Transfer.tr_std q17.stage (Type (u_2 + 1)) (Type u_2) :); have q39 := (fun (q22 : Obj.El J) (q23 : Reidx q17.stage)
                                                                    (q24 : (i : ShelfModel.Sample) → q2 (q13.run (q17.run (q23.run i)))) (q25 : Rep q23.stage q22 q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) q6 _ I _
                                                                    (fun i => q4 (q13.run (q17.run (q23.run i)))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx (Rep.reidx q5 q13) q17) q23) :);
                                                                    have q27 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ J _ (fun i => q2 (q13.run (q17.run (q23.run i))))
                                                                    (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q17) q23) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) q6 _ q10 _
                                                                    (fun i => FMeasure (q4 (q13.run (q17.run (q23.run i))))) q27 (@Transfer.Prog.rep_readType _ _ _ _ _ q26) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
                                                                    (Arr J q10) _ u _ (fun i => q14 (q17.run (q23.run i))) q28 (Rep.reidx (@Rep.reidx _ _ _ u q14 q15 q17) q23) :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                    ρ.1.1.2) J _ q22 _ q24 q29 q25 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J q10 u q22) _ q30 :); have q33 := (@Transfer.Prog.models_push q23.stage
                                                                    ((_ : PUnit.{1}) × Type u_2) (fun ρ => FMeasure ρ.2) q10 q32 (ieval u q22) (fun i => ⟨PUnit.unit, q4 (q13.run (q17.run (q23.run i)))⟩) (fun i => q14 (q17.run (q23.run i))
                                                                    (q24 i)) q26 q31 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@supp._proof_1 I (ieval u q22)) _ q33 :); have q35 := (@Transfer.Prog.models_push q23.stage
                                                                    ((_ : PUnit.{1}) × Type u_2) (fun ρ => Finset ρ.2) (HFinset I) q32 (supp (ieval u q22)) (fun i => ⟨PUnit.unit, q4 (q13.run (q17.run (q23.run i)))⟩) (fun i => FMeasure.supp
                                                                    (q14 (q17.run (q23.run i)) (q24 i))) q26 q34 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 I (supp (ieval u q22))) _ q35 :);
                                                                    have q37 := (@Transfer.Prog.models_push q23.stage ((_ : PUnit.{1}) × Type u_2) (fun ρ => ρ.2 → Prop) (IPred I) q32 (HFinset.pred (supp (ieval u q22))) (fun i =>
                                                                    ⟨PUnit.unit, q4 (q13.run (q17.run (q23.run i)))⟩) (fun i i_1 => i_1 ∈ FMeasure.supp (q14 (q17.run (q23.run i)) (q24 i))) q26 q36 :); (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                    Subtype ρ.2) _ _ q37 :) :); have q40 := (opack_rep _ _ (fun j => SupportObj (ieval u j)) _ _ (fun i j => ↥(FMeasure.supp (q14 (q17.run i) j))) (Rep.reidx
                                                                    (Rep.reidx q3 q13) q17) q21 q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ J _ (fun i => q2 (q13.run (q17.run i)))
                                                                    (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q3 q13) q17) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type (u_2 + 1)) (GermKit.U.standard (Type
                                                                    (u_2 + 1))) _ q6 _ (fun i => Type u_2) q41 q21 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr J q6) _ q20 _ (fun i j => ↥(FMeasure.supp (q14
                                                                    (q17.run i) j))) q42 q40 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q16 _ q18 q43 q19 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                    (@ieval._proof_1 J q6 q20 q16) _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) q6 _ I _ (fun i => q4 (q13.run (q17.run i)))
                                                                    (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q5 q13) q17) :); let q47 := (ieval u q16 :); have q48 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                    Type u_2) q6 _ q10 _ (fun i => FMeasure (q4 (q13.run (q17.run i)))) q41 (@Transfer.Prog.rep_readType _ _ _ q32 _ q46) :); have q49 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                    ρ.1.2 → ρ.2) (Arr J q10) _ u _ (fun i => q14 (q17.run i)) q48 (Rep.reidx q15 q17) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q16 _ q18 q49 q19 :);
                                                                    have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J q10 u q16) _ q50 :); have q52 := (@Transfer.Prog.models_push q17.stage ((_ : PUnit.{1}) × Type u_2)
                                                                    (fun ρ => FMeasure ρ.2) q10 q32 q47 (fun i => ⟨PUnit.unit, q4 (q13.run (q17.run i))⟩) (fun i => q14 (q17.run i) (q18 i)) q46 q51 :);
                                                                    have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@supp._proof_1 I q47) _ q52 :); have q54 := (@Transfer.Prog.models_push q17.stage ((_ : PUnit.{1}) × Type u_2) (fun ρ =>
                                                                    Finset ρ.2) (HFinset I) q32 (supp q47) (fun i => ⟨PUnit.unit, q4 (q13.run (q17.run i))⟩) (fun i => FMeasure.supp (q14 (q17.run i) (q18 i))) q46 q53 :);
                                                                    have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 I (supp q47)) _ q54 :); have q56 := (@Transfer.Prog.models_push q17.stage ((_ : PUnit.{1}) × Type u_2)
                                                                    (fun ρ => ρ.2 → Prop) (IPred I) q32 (HFinset.pred (supp q47)) (fun i => ⟨PUnit.unit, q4 (q13.run (q17.run i))⟩) (fun i i_1 => i_1 ∈ FMeasure.supp (q14 (q17.run i)
                                                                    (q18 i))) q46 q55 :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q56 :); (Transfer.tr_eq _ _ (ieval q20 q16) (SupportObj q47) _ _ q45 q57 :) :);
                                                                    have q60 := (Transfer.tr_all _ _ (fun j => ieval q20 j = SupportObj (ieval u j)) (fun i j => ↥(FMeasure.supp (q14 i j)) = ↥(FMeasure.supp (q14 i j)))
                                                                    (Rep.reidx q3 q13) q59 :); have q63 := (fun (q61 : ShelfModel.Sample) => @q0 (q2 (q13.run q61)) (q4 (q13.run q61)) (q14 q61) :); (Transfer.doneBase q13.stage _
                                                                    (Transfer.finish _ _ q60 q63) :) :); (Transfer.discharge _ _ (Arr J q10) _ _ q12 q65 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_2 + 1))
                                                                    (Type u_2)) q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q68 :)
                                                                  exact Transfer.doneClose _ _ q70); rename_i qc2 qc1 qc0; clear I J slim_sum qc2 qc1 u qc0 h B; intro J I u); exact fun _ => rfl
  have : ∀ j, Testable (ieval B j) := fun j => by rw [eB]; exact SlimSupport.test
  have b := testable_card (ISigma B)
  have e : ∀ i ∈ supp (sum u), ∃ j, i ∈ supp (u j) :=
    fun i => (supp_sum (μ:=u) (by exact fun I => h I)).mp
  have x : (HFinset.card (supp (sum u)) : ℝˢ) ≤ hcard (ISigma B) := by
    unfold B
    (suffices q0 : ∀ {x16 : Type u_2}, ∀ {x17 : Type u_1}, ∀ [x18 : Finite x17], ∀ (x19 : x17 → FMeasure x16), (∀ (i : x16), (@Membership.mem x16 (Finset x16) _ (@FMeasure.supp x16 (@FMeasure.bind x17 x16 (@FMeasure.count x17
       (@Finset.univ x17 (@Fintype.ofFinite x17 (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x17⟩, x18⟩)))) (fun x => x19 x))) i) → ∃ j, i ∈ FMeasure.supp (x19 j)) → @LE.le ℝ _ (@Nat.cast ℝ _ (@Finset.card x16 (@FMeasure.supp x16
       (@FMeasure.bind x17 x16 (@FMeasure.count x17 (@Finset.univ x17 (@Fintype.ofFinite x17 (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x17⟩, x18⟩)))) (fun x => x19 x))))) (Nat.cast (Nat.card ((j : x17) × ↥(FMeasure.supp (x19 j))))) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 _
        let q4 := GermKit.U.standard (Type u_2)
        let q11 := HMeasure I
        let q17 := Arr J q11
        have q23 := @bind._proof_1 J I (count (HFinset.univ J)) (ieval u)
        let q51 := supp (sum (ieval u))
        let q79 := HFinset.card q51
        let q113 := ISigma (opack fun j => SupportObj (ieval u j))
        let q114 := hcard q113
        have q156 := fun (q1 : ShelfModel.Stage) => have q154 := (fun (q2 : ShelfModel.Sample → Type u_2) (q3 : Rep q1 I q2) => have q152 := (fun (q5 : ShelfModel.Sample → Type u_1) (q6 : Rep q1 J q5) => have q7 := (Transfer.tr_fact
          (IsHFinite J) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ J _ q5 (@Transfer.Prog.models_empty q1) q6)) :); have q151 := (fun (q8 : Reidx q1) (q9 : ∀ (i : ShelfModel.Sample), Finite (q5
          (q8.run i))) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ J _ (fun i => q5 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q6 q8) :);
          have q12 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) q4 _ q11 _ (fun i => FMeasure (q2 (q8.run i))) q10 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ I _ _
          (@Transfer.Prog.models_empty q8.stage) (@Rep.reidx q1 q4 _ I q2 q3 q8))) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q150 := (fun (q14 : Reidx q8.stage) (q15 : (i : ShelfModel.Sample) → q5
          (q8.run (q14.run i)) → FMeasure (q2 (q8.run (q14.run i)))) (q16 : Rep q14.stage u q15) => have q75 := (fun (q18 : Obj.El I) (q19 : Reidx q14.stage) (q20 : (i : ShelfModel.Sample) → q2 (q8.run (q14.run (q19.run i))))
          (q21 : Rep q19.stage q18 q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) q4 _ I _ (fun i => q2 (q8.run (q14.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q8) q14) q19) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ J _ (fun i => q5 (q8.run (q14.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx
          (Rep.reidx (Rep.reidx q6 q8) q14) q19) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) q4 _ I _ (fun i => q2 (q8.run (q14.run (q19.run i)))) q24 (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q14) q19) :);
          have q27 := (fun (q26 : ShelfModel.Sample) => q9 (q14.run (q19.run q26)) :); have q28 := (@Transfer.Prog.models_assumeProof q19.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty J) qi1 (fun i => ⟨PUnit.unit, q5 (q8.run (q14.run (q19.run i)))⟩) q27 q24 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ qi1) _ q28 :);
          have q30 := (@Transfer.Prog.models_push q19.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) (HFinset J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty J)
          (HFinset.univ J) (fun i => ⟨PUnit.unit, q5 (q8.run (q14.run (q19.run i)))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (q5 (q8.run (q14.run (q19.run i)))) (Fintype.ofFinite (q5 (q8.run (q14.run (q19.run i)))))) q24 q29 :);
          have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@count._proof_1 J (HFinset.univ J)) _ q30 :); have q32 := (@Transfer.Prog.models_push q19.stage ((_ : (_ : PUnit.{1}) × Type u_1) × Type u_2) (fun ρ => FMeasure ρ.1.2) (HMeasure J)
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type u_2) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty J) I) (count (HFinset.univ J)) (fun i =>
          ⟨⟨PUnit.unit, q5 (q8.run (q14.run (q19.run i)))⟩, q2 (q8.run (q14.run (q19.run i)))⟩) (fun (i : ShelfModel.Sample) => @FMeasure.count (q5 (q8.run (q14.run (q19.run i)))) (@Finset.univ (q5 (q8.run (q14.run (q19.run i))))
          (Fintype.ofFinite (q5 (q8.run (q14.run (q19.run i))))))) q25 q31 :); have q46 := (fun (q33 : Obj.El J) (q34 : Reidx q19.stage) (q35 : (i : ShelfModel.Sample) → q5 (q8.run (q14.run (q19.run (q34.run i)))))
          (q36 : Rep q34.stage q33 q35) => have q37 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q8) q14) q19) q34 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ J _ (fun i => q5
          (q8.run (q14.run (q19.run (q34.run i))))) (@Transfer.Prog.models_empty q34.stage) q37 :); have q39 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q14) q19) q34 :); have q40 := (Transfer.Prog.models_push _ (fun ρ =>
          Type u_2) q4 _ I _ (fun i => q2 (q8.run (q14.run (q19.run (q34.run i))))) (@Transfer.Prog.models_empty q34.stage) q39 :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => FMeasure ρ.2) _ _ q40 :);
          have q42 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) q4 _ q11 _ (fun i => FMeasure (q2 (q8.run (q14.run (q19.run (q34.run i)))))) q38 q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q17 _ u _
          (fun i => q15 (q19.run (q34.run i))) q42 (@Rep.reidx _ q17 _ u _ (@Rep.reidx _ q17 _ u q15 q16 q19) q34) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q33 _ q35 q43 q36 :); (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 J q11 u q33) _ q44 :) :); have q47 := (opack_rep _ q11 (ieval u) _ _ (fun i x => q15 (q19.run i) x) (Rep.reidx (Rep.reidx (Rep.reidx q6 q8) q14) q19) (@Transfer.Prog.rep_readType _ _ _ _ _ q22) q46 :);
          have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → FMeasure ρ.1.2) q17 _ (opack (ieval u)) _ (fun i x => q15 (q19.run i) x) q32 q47 :); have q49 := (@Transfer.Prog.models_push q19.stage ((_ : PUnit.{1}) × Type u_2)
          (fun ρ => FMeasure ρ.2) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_2) q4 Transfer.Prog.empty I) (sum (ieval u)) (fun i => ⟨PUnit.unit, q2 (q8.run (q14.run (q19.run i)))⟩) (fun (i : ShelfModel.Sample) => @FMeasure.bind (q5
          (q8.run (q14.run (q19.run i)))) (q2 (q8.run (q14.run (q19.run i)))) (@FMeasure.count (q5 (q8.run (q14.run (q19.run i)))) (@Finset.univ (q5 (q8.run (q14.run (q19.run i)))) (Fintype.ofFinite (q5 (q8.run (q14.run (q19.run i)))))))
          (fun x => q15 (q19.run i) x)) q22 (Transfer.Prog.rep_read _ _ _ _ _ q23 _ q48) :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@supp._proof_1 I (sum (ieval u))) _ q49 :); have q52 := (@Transfer.Prog.models_push q19.stage
          ((_ : PUnit.{1}) × Type u_2) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_2) q4 Transfer.Prog.empty I) q51 (fun i => ⟨PUnit.unit, q2 (q8.run (q14.run (q19.run i)))⟩) (fun
          (i : ShelfModel.Sample) => @FMeasure.supp (q2 (q8.run (q14.run (q19.run i)))) (@FMeasure.bind (q5 (q8.run (q14.run (q19.run i)))) (q2 (q8.run (q14.run (q19.run i)))) (@FMeasure.count (q5 (q8.run (q14.run (q19.run i))))
          (@Finset.univ (q5 (q8.run (q14.run (q19.run i)))) (Fintype.ofFinite (q5 (q8.run (q14.run (q19.run i))))))) (fun x => q15 (q19.run i) x))) q22 q50 :); have q53 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2) I _ q18 _ q20 q52 q21 :); have q54 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q53 :); have q73 := (fun (q55 : Obj.El J) (q56 : Reidx q19.stage) (q57 : (i : ShelfModel.Sample) → q5 (q8.run (q14.run (q19.run
          (q56.run i))))) (q58 : Rep q56.stage q55 q57) => have q59 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q8) q14) q19) q56 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ J _
          (fun i => q5 (q8.run (q14.run (q19.run (q56.run i))))) (@Transfer.Prog.models_empty q56.stage) q59 :); have q61 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q14) q19) q56 :); have q62 := (Transfer.Prog.models_push _
          (fun ρ => Type u_2) q4 _ I _ (fun i => q2 (q8.run (q14.run (q19.run (q56.run i))))) (@Transfer.Prog.models_empty q56.stage) q61 :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ => FMeasure ρ.2) _ _ q62 :);
          have q64 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) q4 _ q11 _ (fun i => FMeasure (q2 (q8.run (q14.run (q19.run (q56.run i)))))) q60 q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q17 _ u _
          (fun i => q15 (q19.run (q56.run i))) q64 (@Rep.reidx _ q17 _ u _ (@Rep.reidx _ q17 _ u q15 q16 q19) q56) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q55 _ q57 q65 q58 :);
          have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J q11 u q55) _ q66 :); have q68 := (@Transfer.Prog.models_push q56.stage ((_ : PUnit.{1}) × Type u_2) (fun ρ => FMeasure ρ.2) q11
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_2) q4 Transfer.Prog.empty I) (ieval u q55) (fun i => ⟨PUnit.unit, q2 (q8.run (q14.run (q19.run (q56.run i))))⟩) (fun i => q15 (q19.run (q56.run i)) (q57 i)) q62 q67 :);
          have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (@supp._proof_1 I (ieval u q55)) _ q68 :); have q70 := (@Transfer.Prog.models_push q56.stage ((_ : PUnit.{1}) × Type u_2) (fun ρ => Finset ρ.2) (HFinset I)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_2) q4 Transfer.Prog.empty I) (supp (ieval u q55)) (fun i => ⟨PUnit.unit, q2 (q8.run (q14.run (q19.run (q56.run i))))⟩) (fun i => FMeasure.supp (q15 (q19.run (q56.run i))
          (q57 i))) q62 q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q18 _ (fun i => q20 (q56.run i)) q70 (Rep.reidx q21 q56) :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q71 :) :);
          have q74 := (@Transfer.tr_ex q19.stage J (fun i => q5 (q8.run (q14.run (q19.run i)))) (fun j => q18 ∈ supp (ieval u j)) (fun i j => q20 i ∈ FMeasure.supp (q15 (q19.run i) j)) (Rep.reidx (Rep.reidx
          (Rep.reidx q6 q8) q14) q19) q73 :); (Transfer.tr_arrow _ _ _ _ q54 q74 :) :); have q76 := (Transfer.tr_all _ _ (fun i => i ∈ q51 → ∃ j, i ∈ supp (ieval u j)) (fun (i : ShelfModel.Sample) => fun (x38 : q2 (q8.run (q14.run i))) =>
          (@Membership.mem (q2 (q8.run (q14.run i))) (Finset (q2 (q8.run (q14.run i)))) _ (@FMeasure.supp (q2 (q8.run (q14.run i))) (@FMeasure.bind (q5 (q8.run (q14.run i))) (q2 (q8.run (q14.run i))) (@FMeasure.count (q5 (q8.run
          (q14.run i))) (@Finset.univ (q5 (q8.run (q14.run i))) (Fintype.ofFinite (q5 (q8.run (q14.run i)))))) (fun x => q15 i x))) x38) → ∃ j, x38 ∈ FMeasure.supp (q15 i j)) (Rep.reidx (Rep.reidx q3 q8) q14) q75 :); have q149 := (fun
          (q77 : Reidx q14.stage) (q78 : ∀ (i : ShelfModel.Sample), ∀ (x40 : q2 (q8.run (q14.run (q77.run i)))), (@Membership.mem (q2 (q8.run (q14.run (q77.run i)))) (Finset (q2 (q8.run (q14.run (q77.run i))))) _ (@FMeasure.supp (q2 (q8.run
          (q14.run (q77.run i)))) (@FMeasure.bind (q5 (q8.run (q14.run (q77.run i)))) (q2 (q8.run (q14.run (q77.run i)))) (@FMeasure.count (q5 (q8.run (q14.run (q77.run i)))) (@Finset.univ (q5 (q8.run (q14.run (q77.run i))))
          (Fintype.ofFinite (q5 (q8.run (q14.run (q77.run i))))))) (fun x => q15 (q77.run i) x))) x40) → ∃ j, x40 ∈ FMeasure.supp (q15 (q77.run i) j)) => have q80 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) q4 _ I _ (fun i => q2
          (q8.run (q14.run (q77.run i)))) (@Transfer.Prog.models_empty q77.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q14) q77) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ J _
          (fun i => q5 (q8.run (q14.run (q77.run i)))) (@Transfer.Prog.models_empty q77.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q8) q14) q77) :); have q83 := (fun (q82 : ShelfModel.Sample) => q9 (q14.run (q77.run q82)) :);
          have q84 := (@Transfer.Prog.models_assumeProof q77.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty J) qi1 (fun i =>
          ⟨PUnit.unit, q5 (q8.run (q14.run (q77.run i)))⟩) q83 q81 :); have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ qi1) _ q84 :); have q86 := (@Transfer.Prog.models_push q77.stage ((_ : PUnit.{1}) × Type u_1)
          (fun ρ => Finset ρ.2) (HFinset J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty J) (HFinset.univ J) (fun i => ⟨PUnit.unit, q5 (q8.run (q14.run (q77.run i)))⟩) (fun
          (i : ShelfModel.Sample) => @Finset.univ (q5 (q8.run (q14.run (q77.run i)))) (Fintype.ofFinite (q5 (q8.run (q14.run (q77.run i)))))) q81 q85 :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (@count._proof_1 J
          (HFinset.univ J)) _ q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) q4 _ I _ (fun i => q2 (q8.run (q14.run (q77.run i)))) q81 (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q14) q77) :);
          have q89 := (@Transfer.Prog.models_push q77.stage ((_ : (_ : PUnit.{1}) × Type u_1) × Type u_2) (fun ρ => FMeasure ρ.1.2) (HMeasure J) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type u_2) q4
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty J) I) (count (HFinset.univ J)) (fun i => ⟨⟨PUnit.unit, q5 (q8.run (q14.run (q77.run i)))⟩, q2 (q8.run (q14.run (q77.run i)))⟩)
          (fun (i : ShelfModel.Sample) => @FMeasure.count (q5 (q8.run (q14.run (q77.run i)))) (@Finset.univ (q5 (q8.run (q14.run (q77.run i)))) (Fintype.ofFinite (q5 (q8.run (q14.run (q77.run i))))))) q88 q87 :); have q103 := (fun
          (q90 : Obj.El J) (q91 : Reidx q77.stage) (q92 : (i : ShelfModel.Sample) → q5 (q8.run (q14.run (q77.run (q91.run i))))) (q93 : Rep q91.stage q90 q92) => have q94 := (Rep.reidx (Rep.reidx (Rep.reidx
          (Rep.reidx q6 q8) q14) q77) q91 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ J _ (fun i => q5 (q8.run (q14.run (q77.run (q91.run i)))))
          (@Transfer.Prog.models_empty q91.stage) q94 :); have q96 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q14) q77) q91 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) q4 _ I _ (fun i => q2 (q8.run (q14.run
          (q77.run (q91.run i))))) (@Transfer.Prog.models_empty q91.stage) q96 :); have q98 := (Transfer.Prog.rep_readType _ (fun ρ => FMeasure ρ.2) _ _ q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) q4 _ q11 _
          (fun i => FMeasure (q2 (q8.run (q14.run (q77.run (q91.run i)))))) q95 q98 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q17 _ u _ (fun i => q15 (q77.run (q91.run i))) q99 (@Rep.reidx _ q17 _ u _
          (@Rep.reidx _ q17 _ u q15 q16 q77) q91) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q90 _ q92 q100 q93 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J q11 u q90) _ q101 :) :);
          have q104 := (opack_rep _ q11 (ieval u) _ _ (fun i x => q15 (q77.run i) x) (Rep.reidx (Rep.reidx (Rep.reidx q6 q8) q14) q77) (@Transfer.Prog.rep_readType _ _ _ _ _ q80) q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2 → FMeasure ρ.1.2) q17 _ (opack (ieval u)) _ (fun i x => q15 (q77.run i) x) q89 q104 :); have q106 := (@Transfer.Prog.models_push q77.stage ((_ : PUnit.{1}) × Type u_2) (fun ρ => FMeasure ρ.2) q11
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_2) q4 Transfer.Prog.empty I) (sum (ieval u)) (fun i => ⟨PUnit.unit, q2 (q8.run (q14.run (q77.run i)))⟩) (fun (i : ShelfModel.Sample) => @FMeasure.bind (q5 (q8.run (q14.run
          (q77.run i)))) (q2 (q8.run (q14.run (q77.run i)))) (@FMeasure.count (q5 (q8.run (q14.run (q77.run i)))) (@Finset.univ (q5 (q8.run (q14.run (q77.run i)))) (Fintype.ofFinite (q5 (q8.run (q14.run (q77.run i))))))) (fun x => q15
          (q77.run i) x)) q80 (Transfer.Prog.rep_read _ _ _ _ _ q23 _ q105) :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (@supp._proof_1 I (sum (ieval u))) _ q106 :); have q108 := (@Transfer.Prog.models_push q77.stage
          ((_ : PUnit.{1}) × Type u_2) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_2) q4 Transfer.Prog.empty I) q51 (fun i => ⟨PUnit.unit, q2 (q8.run (q14.run (q77.run i)))⟩) (fun
          (i : ShelfModel.Sample) => @FMeasure.supp (q2 (q8.run (q14.run (q77.run i)))) (@FMeasure.bind (q5 (q8.run (q14.run (q77.run i)))) (q2 (q8.run (q14.run (q77.run i)))) (@FMeasure.count (q5 (q8.run (q14.run (q77.run i))))
          (@Finset.univ (q5 (q8.run (q14.run (q77.run i)))) (Fintype.ofFinite (q5 (q8.run (q14.run (q77.run i))))))) (fun x => q15 (q77.run i) x))) q80 q107 :); have q109 := (Transfer.Prog.rep_read _ _ _ _ _
          (@HFinset.card._proof_1 I q51) _ q108 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q79 _ (fun (i : ShelfModel.Sample) => @Finset.card (q2 (q8.run (q14.run (q77.run i)))) (@FMeasure.supp (q2 (q8.run
          (q14.run (q77.run i)))) (@FMeasure.bind (q5 (q8.run (q14.run (q77.run i)))) (q2 (q8.run (q14.run (q77.run i)))) (@FMeasure.count (q5 (q8.run (q14.run (q77.run i)))) (@Finset.univ (q5 (q8.run (q14.run (q77.run i))))
          (Fintype.ofFinite (q5 (q8.run (q14.run (q77.run i))))))) (fun x => q15 (q77.run i) x)))) (@Transfer.Prog.models_empty q77.stage) q109 :); have q111 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℝ Real.instNatCast q79) _ q110 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q79) _ (fun (i : ShelfModel.Sample) => @Nat.cast ℝ _ (@Finset.card (q2 (q8.run (q14.run
          (q77.run i)))) (@FMeasure.supp (q2 (q8.run (q14.run (q77.run i)))) (@FMeasure.bind (q5 (q8.run (q14.run (q77.run i)))) (q2 (q8.run (q14.run (q77.run i)))) (@FMeasure.count (q5 (q8.run (q14.run (q77.run i)))) (@Finset.univ (q5
          (q8.run (q14.run (q77.run i)))) (Fintype.ofFinite (q5 (q8.run (q14.run (q77.run i))))))) (fun x => q15 (q77.run i) x))))) (@Transfer.Prog.models_empty q77.stage) q111 :); have q115 := (@Transfer.tr_std q77.stage (Type (u_2 + 1))
          (Type u_2) :); have q135 := (fun (q116 : Obj.El J) (q117 : Reidx q77.stage) (q118 : (i : ShelfModel.Sample) → q5 (q8.run (q14.run (q77.run (q117.run i))))) (q119 : Rep q117.stage q116 q118) => have q120 := (Rep.reidx (Rep.reidx
          (Rep.reidx (Rep.reidx q6 q8) q14) q77) q117 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ J _ (fun i => q5 (q8.run (q14.run (q77.run (q117.run i)))))
          (@Transfer.Prog.models_empty q117.stage) q120 :); have q122 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q14) q77) q117 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) q4 _ I _ (fun i => q2 (q8.run
          (q14.run (q77.run (q117.run i))))) (@Transfer.Prog.models_empty q117.stage) q122 :); have q124 := (Transfer.Prog.rep_readType _ (fun ρ => FMeasure ρ.2) _ _ q123 :); have q125 := (Transfer.Prog.models_push _ (fun ρ =>
          Type u_2) q4 _ q11 _ (fun i => FMeasure (q2 (q8.run (q14.run (q77.run (q117.run i)))))) q121 q124 :); have q126 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q17 _ u _ (fun i => q15 (q77.run (q117.run i))) q125
          (@Rep.reidx _ q17 _ u _ (@Rep.reidx _ q17 _ u q15 q16 q77) q117) :); have q127 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q116 _ q118 q126 q119 :); have q128 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 J q11 u q116) _ q127 :); have q129 := (@Transfer.Prog.models_push q117.stage ((_ : PUnit.{1}) × Type u_2) (fun ρ => FMeasure ρ.2) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_2) q4 Transfer.Prog.empty I)
          (ieval u q116) (fun i => ⟨PUnit.unit, q2 (q8.run (q14.run (q77.run (q117.run i))))⟩) (fun i => q15 (q77.run (q117.run i)) (q118 i)) q123 q128 :); have q130 := (Transfer.Prog.rep_read _ _ _ _ _ (@supp._proof_1 I
          (ieval u q116)) _ q129 :); have q131 := (@Transfer.Prog.models_push q117.stage ((_ : PUnit.{1}) × Type u_2) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_2) q4 Transfer.Prog.empty I) (supp
          (ieval u q116)) (fun i => ⟨PUnit.unit, q2 (q8.run (q14.run (q77.run (q117.run i))))⟩) (fun i => FMeasure.supp (q15 (q77.run (q117.run i)) (q118 i))) q123 q130 :); have q132 := (Transfer.Prog.rep_read _ _ _ _ _
          (@HFinset.pred._proof_1 I (supp (ieval u q116))) _ q131 :); have q133 := (@Transfer.Prog.models_push q117.stage ((_ : PUnit.{1}) × Type u_2) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type u_2) q4 Transfer.Prog.empty I) (HFinset.pred (supp (ieval u q116))) (fun i => ⟨PUnit.unit, q2 (q8.run (q14.run (q77.run (q117.run i))))⟩) (fun i i_1 => i_1 ∈ FMeasure.supp (q15 (q77.run (q117.run i)) (q118 i))) q123 q132 :);
          (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q133 :) :); have q136 := (opack_rep _ _ (fun j => SupportObj (ieval u j)) _ _ (fun i j => ↥(FMeasure.supp (q15 (q77.run i) j))) (Rep.reidx (Rep.reidx
          (Rep.reidx q6 q8) q14) q77) q115 q135 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type u_2) (Arr J (fixed (Type u_2))) _ (opack fun j => SupportObj (ieval u j)) _ (fun i j => ↥(FMeasure.supp (q15
          (q77.run i) j))) q81 q136 :); have q138 := (Transfer.Prog.rep_readType _ (fun ρ => Sigma ρ.2) _ _ q137 :); have q139 := (Transfer.Prog.models_push _ (fun ρ => Type (max u_2 u_1)) (GermKit.U.standard (Type (max u_2 u_1))) _ q113 _
          (fun i => (j : q5 (q8.run (q14.run (q77.run i)))) × ↥(FMeasure.supp (q15 (q77.run i) j))) (@Transfer.Prog.models_empty q77.stage) q138 :); have q140 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q113) _ q139 :);
          have q141 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q114 _ (fun i => Nat.card ((j : q5 (q8.run (q14.run (q77.run i)))) × ↥(FMeasure.supp (q15 (q77.run i) j)))) (@Transfer.Prog.models_empty q77.stage) q140 :);
          have q142 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q114) _ q141 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q114) _ (fun i => Nat.cast (Nat.card ((j : q5
          (q8.run (q14.run (q77.run i)))) × ↥(FMeasure.supp (q15 (q77.run i) j))))) q112 q142 :); have q144 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q143 :); have q147 := (fun (q145 : ShelfModel.Sample) => @q0 _ _ (q9
          (q14.run (q77.run q145))) _ (q78 q145) :); (Transfer.doneBase q77.stage _ (Transfer.finish _ _ q144 q147) :) :); (Transfer.dischargeProof _ _ _ e _ q76 q149 :) :); (Transfer.discharge _ _ q17 _ _ q13 q150 :) :);
          (Transfer.dischargeProof _ _ _ qi1 _ q7 q151 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q152 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_2 + 1)) (Type u_2)) q154 :)
        exact Transfer.doneClose _ _ q156); rename_i qc2 qc1 qc0; clear I J slim_sum qc2 qc1 u qc0 h B eB this b e; intro I J _ u e)
    -- compare by injection
    apply Nat.cast_le.mpr
    have size (s : Finset I) : s.card = Nat.card s := by simp
    rw [size]
    choose f hf using e
    apply Nat.card_le_card_of_injective
      (fun i => ⟨f i.val i.property,i.val,hf i.val i.property⟩)
    exact fun _ _ p => Subtype.ext (congrArg (fun v => v.2.val) p)
  rw [slim_iff]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _
   let q2 : (Hy ℝ) := hnatCast (HFinset.card (supp (sum (ieval u))))
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
   let q10 : (Hy ℝ) := hnatCast (hcard (ISigma B))
   let q11 := Tropic.Op.sub q5 q2 q10
   let q12 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => q10) fun h => q11) }
   have q14 := @Iff.mp _ (Tropic.Good q5 true true q11) (Tropic.Op.leSub q5 q2 q10) x
   have q15 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q12 3 q11 7 rfl rfl) q14
   have q19 := trop_hnatCast (HFinset.card (supp (sum (ieval u))))
   have q27 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
   have q29 := fun (q1 : ¬Grow horizonH q2 1) => have q21 := (fun (q18 : Tropic.Good q5 true true q2) => Tropic.Step.cmp_z q5 horizonH q2 q6 q1 (Tropic.Step.sign_zero q5 q2 q19 q18) :); have q23 := (fun (q9 : ¬Tropic.Cmp q5
     (Tropic.Step.two q5) q2 q10) => have q13 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q12 2 q10 7 rfl rfl) q9 :); have q16 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q13
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) q15 :); have q17 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) q10 _
     (@Tropic.spot_intro q5 _ 2 q10 7 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (@Tropic.Op.subRow q5 q2 q10))) _ q16 :); (Tropic.Lin.finish q5 q12 true q2 true (Tropic.Pack.spot (Nat.pow 7 1))
     (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q17 0 (@Tropic.checked q5 q12 _ 7 rfl rfl) q21 :) :); have q24 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q23)
     (Tropic.Step.cmp_z q5 horizonH q2 q6 q1) :); have q25 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 2 q10 7 rfl rfl) _ _ (Tropic.spot_intro q5 q12 0 q6 7 rfl rfl) b q24 (Tropic.Mag.rootMark q5 horizonH) :);
     have q26 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 1 q2 7 rfl rfl) _ _ (Tropic.spot_intro q5 q12 2 q10 7 rfl rfl) (byContradiction q23) (Tropic.Step.cmp_z q5 horizonH q2 q6 q1) (Tropic.Mag.twoMark q5 horizonH) :);
     have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q6 7 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 q2 7 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q25 _ q26) q27 :); (Tropic.Mag.finish _ _ q28 :)
   exact byContradiction q29)

end HMeasure

end OAI.NumberTheory.RankCircuits.NSA
