-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.HX.Codiag
public import Mathlib.SetTheory.Cardinal.Arithmetic

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

def stdPair : GermKit.D.{1} × GermKit.D.{1} ≃ GermKit.D.{1} := by
  have : Infinite GermKit.D.{1} := Infinite.of_injective
    (fun x : ULift.{1} ℕ => GermKit.D.mk _ x)
    GermKit.dyn_inj
  exact Classical.choice <| Cardinal.eq.mp <|
    Cardinal.mul_eq_self (Cardinal.aleph0_le_mk GermKit.D.{1})

def zip (x y : Dyn.{1}) : Dyn.{1} :=
  Transfer.Prog.read ((_ : (_ : PUnit.{1}) × GermKit.D) × GermKit.D) (fun ρ => GermKit.D) (fun ρ => DFunLike.coe stdPair ((delta% (delta% ρ.1).2), (delta% ρ.2))) (Transfer.Prog.push ((_ : PUnit.{1}) × GermKit.D) (fun ρ => GermKit.D) Dyn
    (Transfer.Prog.push PUnit.{1} (fun ρ => GermKit.D) Dyn Transfer.Prog.empty x) y) Dyn (by
      (set_option backward.isDefEq.respectTransparency false in
       have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → GermKit.D) (q3 : Rep q1 x q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => GermKit.D) Dyn _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :);
         have q9 := (fun (q4 : ShelfModel.Sample → GermKit.D) (q5 : Rep q1 y q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => GermKit.D) Dyn _ y _ q4 q6 q5 :); have q8 := (Transfer.Prog.fits _ (fun ρ => GermKit.D) (fun ρ =>
         DFunLike.coe stdPair (ρ.1.2, ρ.2)) _ Dyn _ q7 (@Transfer.tr_std q1 (Type 2) GermKit.D) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) GermKit.D) q9 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) GermKit.D) q11 :)
       exact Transfer.doneClose _ _ q13))

private theorem zip_internal {P : Probe} {x y : P → Dyn.{1}} :
    IsInternal (fun p => zip (x p) (y p)) ↔ IsInternal x ∧ IsInternal y := by
  constructor
  · rintro ⟨f,h⟩
    refine ⟨⟨(Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type 3) × ((delta% ρ.2) → GermKit.D)) (fun ρ => (delta% (delta% ρ.1).2) → GermKit.D) (fun ρ p => (delta% (DFunLike.coe (Equiv.symm stdPair) ((delta% ρ.2) p)).1)) (Transfer.Prog.push
      ((_ : PUnit.{1}) × Type 3) (fun ρ => (delta% ρ.2) → GermKit.D) (Arr P.obj Dyn) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty (delta% P.1)) f) (Arr P.obj Dyn) (by
                 (set_option backward.isDefEq.respectTransparency false in
                  have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 P.obj q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ q2
                    (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type 2) (GermKit.U.standard (Type 2)) _ Dyn _ (fun i => GermKit.D) q4 (@Transfer.tr_std q1 (Type 2) GermKit.D) :);
                    have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q14 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (@Reidx.run q1 q7 i) → GermKit.D.{1}) (q9 : Rep q7.stage f q8) =>
                    have q10 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :);
                    have q11 := (Transfer.Prog.models_push _ (fun ρ => Type 2) (GermKit.U.standard (Type 2)) _ Dyn _ (fun i => GermKit.D) q10 (@Transfer.tr_std q7.stage (Type 2) GermKit.D) :); have q12 := (Transfer.Prog.rep_readType _
                    (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.fits _ (fun (ρ : @Sigma.{4, 3} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) =>
                    ρ.2 → GermKit.D.{1}) => ρ.1.2 → GermKit.D.{1}) (fun ρ p => (DFunLike.coe (Equiv.symm stdPair) (ρ.2 p)).1) _ (Arr.{3, 2} (Probe.obj P) Dyn.{1}) _ (@Transfer.Prog.models_push _ _ _ _ _ f _ q8 (@Transfer.Prog.models_push _
                    (PUnit.{1}) _ _ _ P.obj _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ P.obj q2 q3 q7)) q9) q12 :); (Transfer.doneBase q7.stage _ q13 :) :); (Transfer.discharge _ _
                    (Arr.{3, 2} (Probe.obj P) Dyn.{1}) _ _ q6 q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q16 :)
                  exact Transfer.doneClose _ _ q18))), funext fun p => ?_⟩,
      ⟨(Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type 3) × ((delta% ρ.2) → GermKit.D)) (fun ρ => (delta% (delta% ρ.1).2) → GermKit.D) (fun ρ p => (delta% (DFunLike.coe (Equiv.symm stdPair) ((delta% ρ.2) p)).2)) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type 3) (fun ρ => (delta% ρ.2) → GermKit.D) (Arr P.obj Dyn) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty (delta% P.1)) f) (Arr P.obj Dyn) (by
           (set_option backward.isDefEq.respectTransparency false in
            have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 P.obj q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ q2
              (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type 2) (GermKit.U.standard (Type 2)) _ Dyn _ (fun i => GermKit.D) q4 (@Transfer.tr_std q1 (Type 2) GermKit.D) :);
              have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q14 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (@Reidx.run q1 q7 i) → GermKit.D.{1}) (q9 : Rep q7.stage f q8) =>
              have q10 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _
              (fun ρ => Type 2) (GermKit.U.standard (Type 2)) _ Dyn _ (fun i => GermKit.D) q10 (@Transfer.tr_std q7.stage (Type 2) GermKit.D) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :);
              have q13 := (Transfer.Prog.fits _ (fun (ρ : @Sigma.{4, 3} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) => ρ.2 → GermKit.D.{1}) =>
              ρ.1.2 → GermKit.D.{1}) (fun ρ p => (DFunLike.coe (Equiv.symm stdPair) (ρ.2 p)).2) _ (Arr.{3, 2} (Probe.obj P) Dyn.{1}) _ (@Transfer.Prog.models_push _ _ _ _ _ f _ q8 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ P.obj _ _
              (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ P.obj q2 q3 q7)) q9) q12 :); (Transfer.doneBase q7.stage _ q13 :) :); (Transfer.discharge _ _ (Arr.{3, 2} (Probe.obj P) Dyn.{1}) _ _ q6 q14 :) :);
              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q16 :)
            exact Transfer.doneClose _ _ q18))), funext fun p => ?_⟩⟩
    all_goals
      have e : zip (x p) (y p) = f p := congrFun h p
      generalize x p = a, y p = b at *
      (first
       | (suffices q0 : ∀ (a b : GermKit.D) (capture : Type 3) (f : capture → GermKit.D) (p : capture), DFunLike.coe stdPair (a, b) = f p → a = (fun p => (DFunLike.coe (Equiv.symm stdPair) (f p)).1) p from (by
             set_option backward.isDefEq.respectTransparency false in
             let q14 := Arr P.obj Dyn
             have q30 := fun (q18 : ShelfModel.Stage) => have q28 := (fun (q19 : ShelfModel.Sample → GermKit.D) (q20 : Rep q18 a q19) => have q23 := (Transfer.Prog.models_push _ (fun ρ => GermKit.D) Dyn _ a _ q19
               (@Transfer.Prog.models_empty q18) q20 :); have q26 := (fun (q21 : ShelfModel.Sample → GermKit.D) (q22 : Rep q18 b q21) => have q24 := (Transfer.Prog.models_push _ (fun ρ => GermKit.D) Dyn _ b _ q21 q23 q22 :);
               have q25 := (Transfer.Prog.fits _ (fun ρ => GermKit.D) (fun ρ => DFunLike.coe stdPair (ρ.1.2, ρ.2)) _ Dyn _ q24 (@Transfer.tr_std q18 (Type 2) GermKit.D) :); (Transfer.doneBase q18 _ q25 :) :);
               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 (Type 2) GermKit.D) q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 (Type 2) GermKit.D) q28 :)
             let q42 := Transfer.Prog.push.{4, 3} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) (fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) => ρ.2 → GermKit.D.{1}) q14 (Transfer.Prog.push.{0, 4} PUnit.{1} (fun
               (ρ : PUnit.{1}) => Type 3) (@GermKit.U.standard.{5} (Type 4) (Type 3)) Transfer.Prog.empty (Probe.obj P)) f
             have q59 := fun (q43 : ShelfModel.Stage) => have q57 := (fun (q44 : ShelfModel.Sample → Type 3) (q45 : Rep q43 P.obj q44) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ q44
               (@Transfer.Prog.models_empty q43) q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type 2) (GermKit.U.standard (Type 2)) _ Dyn _ (fun i => GermKit.D) q46 (@Transfer.tr_std q43 (Type 2) GermKit.D) :);
               have q48 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q47 :); have q56 := (fun (q49 : Reidx q43) (q50 : (i : ShelfModel.Sample) → q44 (@Reidx.run q43 q49 i) → GermKit.D.{1}) (q51 : Rep q49.stage f q50) =>
               have q52 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q44 (q49.run i)) (@Transfer.Prog.models_empty q49.stage) (Rep.reidx q45 q49) :);
               have q53 := (Transfer.Prog.models_push _ (fun ρ => Type 2) (GermKit.U.standard (Type 2)) _ Dyn _ (fun i => GermKit.D) q52 (@Transfer.tr_std q49.stage (Type 2) GermKit.D) :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ =>
               ρ.1.2 → ρ.2) _ _ q53 :); have q55 := (Transfer.Prog.fits _ (fun (ρ : @Sigma.{4, 3} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) =>
               ρ.2 → GermKit.D.{1}) => ρ.1.2 → GermKit.D.{1}) (fun ρ p => (DFunLike.coe (Equiv.symm stdPair) (ρ.2 p)).1) _ q14 _ (@Transfer.Prog.models_push _ _ _ q14 _ f _ q50 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ P.obj _ _
               (@Transfer.Prog.models_empty _) (@Rep.reidx q43 _ _ P.obj q44 q45 q49)) q51) q54 :); (Transfer.doneBase q49.stage _ q55 :) :); (Transfer.discharge _ _ q14 _ _ q48 q56 :) :);
               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q43 (Type 4) (Type 3)) q57 :)
             have q60 := Transfer.doneClose _ _ q59
             let q61 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → GermKit.D)) (fun ρ => ρ.1.2 → GermKit.D) (fun ρ p => (DFunLike.coe (Equiv.symm stdPair) (ρ.2 p)).1) q42 q14 q60
             have q82 := fun (q1 : ShelfModel.Stage) => have q80 := (fun (q2 : ShelfModel.Sample → GermKit.D) (q3 : Rep q1 a q2) => have q78 := (fun (q4 : ShelfModel.Sample → GermKit.D) (q5 : Rep q1 b q4) => have q76 := (fun
               (q6 : ShelfModel.Sample → Type 3) (q7 : Rep q1 P.obj q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ q6 (@Transfer.Prog.models_empty q1) q7 :);
               have q9 := (Transfer.Prog.models_push _ (fun ρ => Type 2) (GermKit.U.standard (Type 2)) _ Dyn _ (fun i => GermKit.D) q8 (@Transfer.tr_std q1 (Type 2) GermKit.D) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ =>
               ρ.1.2 → ρ.2) _ _ q9 :); have q75 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → q6 (@Reidx.run q1 q11 i) → GermKit.D.{1}) (q13 : Rep q11.stage f q12) => have q73 := (fun (q15 : Reidx q11.stage)
               (q16 : (i : ShelfModel.Sample) → q6 (q11.run (q15.run i))) (q17 : Rep q15.stage p q16) => have q31 := (Transfer.Prog.models_push _ (fun ρ => GermKit.D) Dyn _ a _ (fun i => q2 (q11.run (q15.run i)))
               (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q11) q15) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => GermKit.D) Dyn _ b _ (fun i => q4 (q11.run (q15.run i))) q31 (Rep.reidx
               (Rep.reidx q5 q11) q15) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q30) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q6
               (q11.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q7 q11) q15) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type 2) (GermKit.U.standard (Type 2)) _ Dyn _ (fun i => GermKit.D) q34
               (@Transfer.tr_std q15.stage (Type 2) GermKit.D) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q14 _ f _ (fun i => q12 (q15.run i)) q35 (Rep.reidx q13 q15) :); have q37 := (Transfer.Prog.models_push _
               (fun ρ => ρ.1.1.2) P.obj _ p _ q16 q36 q17 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 P.obj Dyn f p) _ q37 :); have q39 := (Transfer.tr_eq _ _ (zip a b) (ieval f p) _ _ q33 q38 :); have q72 := (fun
               (q40 : Reidx q15.stage) (q41 : ∀ (i : ShelfModel.Sample), DFunLike.coe stdPair (q2 (q11.run (q15.run (q40.run i))), q4 (q11.run (q15.run (q40.run i)))) = q12 (q15.run (q40.run i)) (q16 (q40.run i))) =>
               have q62 := (Transfer.Prog.rep_read _ _ _ _ _ q60 _ (@Transfer.Prog.models_push _ _ _ q14 _ f _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ P.obj _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ P.obj _ (Rep.reidx
               (Rep.reidx q7 q11) q15) q40)) (@Rep.reidx _ q14 _ f _ (Rep.reidx q13 q15) q40)) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q6 (q11.run (q15.run
               (q40.run i)))) (@Transfer.Prog.models_empty q40.stage) (Rep.reidx (Rep.reidx (Rep.reidx q7 q11) q15) q40) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type 2) (GermKit.U.standard (Type 2)) _ Dyn _ (fun i =>
               GermKit.D) q63 (@Transfer.tr_std q40.stage (Type 2) GermKit.D) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q14 _ q61 _ (fun i p => (DFunLike.coe (Equiv.symm stdPair) (q12 (q15.run
               (q40.run i)) p)).1) q64 q62 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) P.obj _ p _ (fun i => q16 (q40.run i)) q65 (Rep.reidx q17 q40) :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _
               (@ieval._proof_1 P.obj Dyn q61 p) _ q66 :); have q68 := (Transfer.tr_eq _ _ _ (ieval q61 p) _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q15) q40) q67 :); have q70 := (fun (q69 : ShelfModel.Sample) => q0 _ _ _ _ _
               (q41 q69) :); (Transfer.doneBase q40.stage _ (Transfer.finish _ _ q68 q70) :) :); (Transfer.dischargeProof _ _ _ e _ q39 q72 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q7 q11) q73 :) :);
               (Transfer.discharge _ _ q14 _ _ q10 q75 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) GermKit.D) q78 :) :);
               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) GermKit.D) q80 :)
             exact Transfer.doneClose _ _ q82); clear! f h p a b e; intro a b capture f p e)
       | (suffices q0 : ∀ (a b : GermKit.D) (capture : Type 3) (f : capture → GermKit.D) (p : capture), DFunLike.coe stdPair (a, b) = f p → b = (fun p => (DFunLike.coe (Equiv.symm stdPair) (f p)).2) p from (by
             set_option backward.isDefEq.respectTransparency false in
             let q14 := Arr P.obj Dyn
             have q30 := fun (q18 : ShelfModel.Stage) => have q28 := (fun (q19 : ShelfModel.Sample → GermKit.D) (q20 : Rep q18 a q19) => have q23 := (Transfer.Prog.models_push _ (fun ρ => GermKit.D) Dyn _ a _ q19
               (@Transfer.Prog.models_empty q18) q20 :); have q26 := (fun (q21 : ShelfModel.Sample → GermKit.D) (q22 : Rep q18 b q21) => have q24 := (Transfer.Prog.models_push _ (fun ρ => GermKit.D) Dyn _ b _ q21 q23 q22 :);
               have q25 := (Transfer.Prog.fits _ (fun ρ => GermKit.D) (fun ρ => DFunLike.coe stdPair (ρ.1.2, ρ.2)) _ Dyn _ q24 (@Transfer.tr_std q18 (Type 2) GermKit.D) :); (Transfer.doneBase q18 _ q25 :) :);
               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 (Type 2) GermKit.D) q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 (Type 2) GermKit.D) q28 :)
             let q42 := Transfer.Prog.push.{4, 3} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) (fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) => ρ.2 → GermKit.D.{1}) q14 (Transfer.Prog.push.{0, 4} PUnit.{1} (fun
               (ρ : PUnit.{1}) => Type 3) (@GermKit.U.standard.{5} (Type 4) (Type 3)) Transfer.Prog.empty (Probe.obj P)) f
             have q59 := fun (q43 : ShelfModel.Stage) => have q57 := (fun (q44 : ShelfModel.Sample → Type 3) (q45 : Rep q43 P.obj q44) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ q44
               (@Transfer.Prog.models_empty q43) q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type 2) (GermKit.U.standard (Type 2)) _ Dyn _ (fun i => GermKit.D) q46 (@Transfer.tr_std q43 (Type 2) GermKit.D) :);
               have q48 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q47 :); have q56 := (fun (q49 : Reidx q43) (q50 : (i : ShelfModel.Sample) → q44 (@Reidx.run q43 q49 i) → GermKit.D.{1}) (q51 : Rep q49.stage f q50) =>
               have q52 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q44 (q49.run i)) (@Transfer.Prog.models_empty q49.stage) (Rep.reidx q45 q49) :);
               have q53 := (Transfer.Prog.models_push _ (fun ρ => Type 2) (GermKit.U.standard (Type 2)) _ Dyn _ (fun i => GermKit.D) q52 (@Transfer.tr_std q49.stage (Type 2) GermKit.D) :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ =>
               ρ.1.2 → ρ.2) _ _ q53 :); have q55 := (Transfer.Prog.fits _ (fun (ρ : @Sigma.{4, 3} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) =>
               ρ.2 → GermKit.D.{1}) => ρ.1.2 → GermKit.D.{1}) (fun ρ p => (DFunLike.coe (Equiv.symm stdPair) (ρ.2 p)).2) _ q14 _ (@Transfer.Prog.models_push _ _ _ q14 _ f _ q50 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ P.obj _ _
               (@Transfer.Prog.models_empty _) (@Rep.reidx q43 _ _ P.obj q44 q45 q49)) q51) q54 :); (Transfer.doneBase q49.stage _ q55 :) :); (Transfer.discharge _ _ q14 _ _ q48 q56 :) :);
               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q43 (Type 4) (Type 3)) q57 :)
             have q60 := Transfer.doneClose _ _ q59
             let q61 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → GermKit.D)) (fun ρ => ρ.1.2 → GermKit.D) (fun ρ p => (DFunLike.coe (Equiv.symm stdPair) (ρ.2 p)).2) q42 q14 q60
             have q82 := fun (q1 : ShelfModel.Stage) => have q80 := (fun (q2 : ShelfModel.Sample → GermKit.D) (q3 : Rep q1 a q2) => have q78 := (fun (q4 : ShelfModel.Sample → GermKit.D) (q5 : Rep q1 b q4) => have q76 := (fun
               (q6 : ShelfModel.Sample → Type 3) (q7 : Rep q1 P.obj q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ q6 (@Transfer.Prog.models_empty q1) q7 :);
               have q9 := (Transfer.Prog.models_push _ (fun ρ => Type 2) (GermKit.U.standard (Type 2)) _ Dyn _ (fun i => GermKit.D) q8 (@Transfer.tr_std q1 (Type 2) GermKit.D) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ =>
               ρ.1.2 → ρ.2) _ _ q9 :); have q75 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → q6 (@Reidx.run q1 q11 i) → GermKit.D.{1}) (q13 : Rep q11.stage f q12) => have q73 := (fun (q15 : Reidx q11.stage)
               (q16 : (i : ShelfModel.Sample) → q6 (q11.run (q15.run i))) (q17 : Rep q15.stage p q16) => have q31 := (Transfer.Prog.models_push _ (fun ρ => GermKit.D) Dyn _ a _ (fun i => q2 (q11.run (q15.run i)))
               (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q11) q15) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => GermKit.D) Dyn _ b _ (fun i => q4 (q11.run (q15.run i))) q31 (Rep.reidx
               (Rep.reidx q5 q11) q15) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q30) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q6
               (q11.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q7 q11) q15) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type 2) (GermKit.U.standard (Type 2)) _ Dyn _ (fun i => GermKit.D) q34
               (@Transfer.tr_std q15.stage (Type 2) GermKit.D) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q14 _ f _ (fun i => q12 (q15.run i)) q35 (Rep.reidx q13 q15) :); have q37 := (Transfer.Prog.models_push _
               (fun ρ => ρ.1.1.2) P.obj _ p _ q16 q36 q17 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 P.obj Dyn f p) _ q37 :); have q39 := (Transfer.tr_eq _ _ (zip a b) (ieval f p) _ _ q33 q38 :); have q72 := (fun
               (q40 : Reidx q15.stage) (q41 : ∀ (i : ShelfModel.Sample), DFunLike.coe stdPair (q2 (q11.run (q15.run (q40.run i))), q4 (q11.run (q15.run (q40.run i)))) = q12 (q15.run (q40.run i)) (q16 (q40.run i))) =>
               have q62 := (Transfer.Prog.rep_read _ _ _ _ _ q60 _ (@Transfer.Prog.models_push _ _ _ q14 _ f _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ P.obj _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ P.obj _ (Rep.reidx
               (Rep.reidx q7 q11) q15) q40)) (@Rep.reidx _ q14 _ f _ (Rep.reidx q13 q15) q40)) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q6 (q11.run (q15.run
               (q40.run i)))) (@Transfer.Prog.models_empty q40.stage) (Rep.reidx (Rep.reidx (Rep.reidx q7 q11) q15) q40) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type 2) (GermKit.U.standard (Type 2)) _ Dyn _ (fun i =>
               GermKit.D) q63 (@Transfer.tr_std q40.stage (Type 2) GermKit.D) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q14 _ q61 _ (fun i p => (DFunLike.coe (Equiv.symm stdPair) (q12 (q15.run
               (q40.run i)) p)).2) q64 q62 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) P.obj _ p _ (fun i => q16 (q40.run i)) q65 (Rep.reidx q17 q40) :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _
               (@ieval._proof_1 P.obj Dyn q61 p) _ q66 :); have q68 := (Transfer.tr_eq _ _ _ (ieval q61 p) _ _ (Rep.reidx (Rep.reidx (Rep.reidx q5 q11) q15) q40) q67 :); have q70 := (fun (q69 : ShelfModel.Sample) => q0 _ _ _ _ _
               (q41 q69) :); (Transfer.doneBase q40.stage _ (Transfer.finish _ _ q68 q70) :) :); (Transfer.dischargeProof _ _ _ e _ q39 q72 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q7 q11) q73 :) :);
               (Transfer.discharge _ _ q14 _ _ q10 q75 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) GermKit.D) q78 :) :);
               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) GermKit.D) q80 :)
             exact Transfer.doneClose _ _ q82); clear! f h p a b e; intro a b capture f p e))
      simp [← e]
  · rintro ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩
    refine ⟨(Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type 3) × ((delta% ρ.2) → GermKit.D)) × ((delta% (delta% ρ.1).2) → GermKit.D)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → GermKit.D) (fun ρ p => DFunLike.coe stdPair
      ((delta% (delta% ρ.1).2) p, (delta% ρ.2) p)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type 3) × ((delta% ρ.2) → GermKit.D)) (fun ρ => (delta% (delta% ρ.1).2) → GermKit.D) (Arr P.obj Dyn) (Transfer.Prog.push
      ((_ : PUnit.{1}) × Type 3) (fun ρ => (delta% ρ.2) → GermKit.D) (Arr P.obj Dyn) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty (delta% P.1)) x) y) (Arr P.obj Dyn) (by
                (set_option backward.isDefEq.respectTransparency false in
                 let q10 := Arr P.obj Dyn
                 have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 P.obj q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ q2
                   (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type 2) (GermKit.U.standard (Type 2)) _ Dyn _ (fun i => GermKit.D) q4 (@Transfer.tr_std q1 (Type 2) GermKit.D) :);
                   have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q23 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (@Reidx.run q1 q7 i) → GermKit.D.{1}) (q9 : Rep q7.stage x q8) =>
                   have q11 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :);
                   have q12 := (Transfer.Prog.models_push _ (fun ρ => Type 2) (GermKit.U.standard (Type 2)) _ Dyn _ (fun i => GermKit.D) q11 (@Transfer.tr_std q7.stage (Type 2) GermKit.D) :); have q13 := (Transfer.Prog.rep_readType _
                   (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q22 := (fun (q14 : Reidx q7.stage) (q15 : (i : ShelfModel.Sample) → q2 (@Reidx.run q1 q7 (@Reidx.run (@Reidx.stage q1 q7) q14 i)) → GermKit.D.{1}) (q16 : Rep q14.stage y q15) =>
                   have q17 := (Transfer.Prog.models_push _ (fun (ρ : @Sigma.{4, 3} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) => ρ.2 → GermKit.D.{1}) =>
                   ρ.1.2 → GermKit.D.{1}) q10 _ y _ q15 (@Transfer.Prog.models_push _ _ _ q10 _ x _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ P.obj _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ P.obj _
                   (Rep.reidx q3 q7) q14)) (@Rep.reidx _ q10 _ x q8 q9 q14)) q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q2 (q7.run (q14.run i)))
                   (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q3 q7) q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type 2) (GermKit.U.standard (Type 2)) _ Dyn _ (fun i => GermKit.D) q18
                   (@Transfer.tr_std q14.stage (Type 2) GermKit.D) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.fits _ (fun
                   (ρ : @Sigma.{4, 3} (@Sigma.{4, 3} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) => ρ.2 → GermKit.D.{1}) fun
                   (ρ : @Sigma.{4, 3} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) => ρ.2 → GermKit.D.{1}) => ρ.1.2 → GermKit.D.{1}) => ρ.1.1.2 → GermKit.D.{1})
                   (fun ρ p => DFunLike.coe stdPair (ρ.1.2 p, ρ.2 p)) _ q10 _ q17 q20 :); (Transfer.doneBase q14.stage _ q21 :) :); (Transfer.discharge _ _ q10 _ _ q13 q22 :) :); (Transfer.discharge _ _ q10 _ _ q6 q23 :) :);
                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q24 :)
                 exact Transfer.doneClose _ _ q26))), funext fun p => ?_⟩
    (suffices q0 : ∀ (capture : Type 3) (x : capture → GermKit.D) (p : capture) (y : capture → GermKit.D), DFunLike.coe stdPair (x p, y p) = (fun p => DFunLike.coe stdPair (x p, y p)) p from (by
        set_option backward.isDefEq.respectTransparency false in
        let q10 := Arr P.obj Dyn
        have q32 := fun (q20 : ShelfModel.Stage) => have q30 := (fun (q21 : ShelfModel.Sample → GermKit.D) (q22 : Rep q20 (ieval x p) q21) => have q25 := (Transfer.Prog.models_push _ (fun ρ => GermKit.D) Dyn _ (ieval x p) _ q21
          (@Transfer.Prog.models_empty q20) q22 :); have q28 := (fun (q23 : ShelfModel.Sample → GermKit.D) (q24 : Rep q20 (ieval y p) q23) => have q26 := (Transfer.Prog.models_push _ (fun ρ => GermKit.D) Dyn _ (ieval y p) _ q23 q25 q24 :);
          have q27 := (Transfer.Prog.fits _ (fun ρ => GermKit.D) (fun ρ => DFunLike.coe stdPair (ρ.1.2, ρ.2)) _ Dyn _ q26 (@Transfer.tr_std q20 (Type 2) GermKit.D) :); (Transfer.doneBase q20 _ q27 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q20 (Type 2) GermKit.D) q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 (Type 2) GermKit.D) q30 :)
        let q42 := Transfer.Prog.push.{4, 3} (@Sigma.{4, 3} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) => ρ.2 → GermKit.D.{1}) (fun
          (ρ : @Sigma.{4, 3} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) => ρ.2 → GermKit.D.{1}) => ρ.1.2 → GermKit.D.{1}) q10
          (Transfer.Prog.push.{4, 3} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) (fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) => ρ.2 → GermKit.D.{1}) q10 (Transfer.Prog.push.{0, 4} PUnit.{1} (fun
          (ρ : PUnit.{1}) => Type 3) (@GermKit.U.standard.{5} (Type 4) (Type 3)) Transfer.Prog.empty (Probe.obj P)) x) y
        have q67 := fun (q43 : ShelfModel.Stage) => have q65 := (fun (q44 : ShelfModel.Sample → Type 3) (q45 : Rep q43 P.obj q44) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ q44
          (@Transfer.Prog.models_empty q43) q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type 2) (GermKit.U.standard (Type 2)) _ Dyn _ (fun i => GermKit.D) q46 (@Transfer.tr_std q43 (Type 2) GermKit.D) :);
          have q48 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q47 :); have q64 := (fun (q49 : Reidx q43) (q50 : (i : ShelfModel.Sample) → q44 (@Reidx.run q43 q49 i) → GermKit.D.{1}) (q51 : Rep q49.stage x q50) =>
          have q52 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q44 (q49.run i)) (@Transfer.Prog.models_empty q49.stage) (Rep.reidx q45 q49) :); have q53 := (Transfer.Prog.models_push _
          (fun ρ => Type 2) (GermKit.U.standard (Type 2)) _ Dyn _ (fun i => GermKit.D) q52 (@Transfer.tr_std q49.stage (Type 2) GermKit.D) :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q53 :); have q63 := (fun
          (q55 : Reidx q49.stage) (q56 : (i : ShelfModel.Sample) → q44 (@Reidx.run q43 q49 (@Reidx.run (@Reidx.stage q43 q49) q55 i)) → GermKit.D.{1}) (q57 : Rep q55.stage y q56) => have q58 := (Transfer.Prog.models_push _ (fun
          (ρ : @Sigma.{4, 3} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) => ρ.2 → GermKit.D.{1}) => ρ.1.2 → GermKit.D.{1}) q10 _ y _ q56
          (@Transfer.Prog.models_push _ _ _ q10 _ x _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ P.obj _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ P.obj _ (Rep.reidx q45 q49) q55))
          (@Rep.reidx _ q10 _ x q50 q51 q55)) q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q44 (q49.run (q55.run i))) (@Transfer.Prog.models_empty q55.stage) (Rep.reidx
          (Rep.reidx q45 q49) q55) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type 2) (GermKit.U.standard (Type 2)) _ Dyn _ (fun i => GermKit.D) q59 (@Transfer.tr_std q55.stage (Type 2) GermKit.D) :);
          have q61 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q60 :); have q62 := (Transfer.Prog.fits _ (fun (ρ : @Sigma.{4, 3} (@Sigma.{4, 3} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun
          (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) => ρ.2 → GermKit.D.{1}) fun (ρ : @Sigma.{4, 3} (@Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) fun (ρ : @Sigma.{0, 4} PUnit.{1} fun (ρ : PUnit.{1}) => Type 3) =>
          ρ.2 → GermKit.D.{1}) => ρ.1.2 → GermKit.D.{1}) => ρ.1.1.2 → GermKit.D.{1}) (fun ρ p => DFunLike.coe stdPair (ρ.1.2 p, ρ.2 p)) _ q10 _ q58 q61 :); (Transfer.doneBase q55.stage _ q62 :) :);
          (Transfer.discharge _ _ q10 _ _ q54 q63 :) :); (Transfer.discharge _ _ q10 _ _ q48 q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q43 (Type 4) (Type 3)) q65 :)
        have q68 := Transfer.doneClose _ _ q67
        let q69 := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → GermKit.D)) × (ρ.1.2 → GermKit.D)) (fun ρ => ρ.1.1.2 → GermKit.D) (fun ρ p => DFunLike.coe stdPair (ρ.1.2 p, ρ.2 p)) q42 q10 q68
        have q85 := fun (q1 : ShelfModel.Stage) => have q83 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 P.obj q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type 2) (GermKit.U.standard (Type 2)) _ Dyn _ (fun i => GermKit.D) q4 (@Transfer.tr_std q1 (Type 2) GermKit.D) :);
          have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q82 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (@Reidx.run q1 q7 i) → GermKit.D.{1}) (q9 : Rep q7.stage x q8) => have q80 := (fun
          (q11 : Reidx q7.stage) (q12 : (i : ShelfModel.Sample) → q2 (q7.run (q11.run i))) (q13 : Rep q11.stage p q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q2
          (q7.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q7) q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type 2) (GermKit.U.standard (Type 2)) _ Dyn _ (fun i => GermKit.D) q14
          (@Transfer.tr_std q11.stage (Type 2) GermKit.D) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q79 := (fun (q17 : Reidx q11.stage) (q18 : (i : ShelfModel.Sample) → q2 (@Reidx.run q1 q7
          (@Reidx.run (@Reidx.stage q1 q7) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q7) q11) q17 i))) → GermKit.D.{1}) (q19 : Rep q17.stage y q18) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
          (Type 3)) _ P.obj _ (fun i => q2 (q7.run (q11.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q11) q17) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type 2)
          (GermKit.U.standard (Type 2)) _ Dyn _ (fun i => GermKit.D) q33 (@Transfer.tr_std q17.stage (Type 2) GermKit.D) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q10 _ x _ (fun i => q8 (q11.run (q17.run i))) q34
          (Rep.reidx (Rep.reidx q9 q11) q17) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) P.obj _ p _ (fun i => q12 (q17.run i)) q35 (Rep.reidx q13 q17) :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 P.obj Dyn x p) _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => GermKit.D) Dyn _ (ieval x p) _ (fun i => q8 (q11.run (q17.run i)) (q12 (q17.run i))) (@Transfer.Prog.models_empty q17.stage) q37 :);
          have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 P.obj Dyn y p) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ (@Transfer.Prog.models_push _ _ _ q10 _ y _ q18 q34 q19) (Rep.reidx q13 q17)) :);
          have q40 := (Transfer.Prog.models_push _ (fun ρ => GermKit.D) Dyn _ (ieval y p) _ (fun i => q18 i (q12 (q17.run i))) q38 q39 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q32) _ q40 :);
          have q70 := (Transfer.Prog.rep_read _ _ _ _ _ q68 _ (@Transfer.Prog.models_push _ _ _ q10 _ y _ q18 (@Transfer.Prog.models_push _ _ _ q10 _ x _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ P.obj _ _
          (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q11) q17)) (Rep.reidx (Rep.reidx q9 q11) q17)) q19) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q10 _ q69 _ (fun i p =>
          DFunLike.coe stdPair (q8 (q11.run (q17.run i)) p, q18 i p)) q34 q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) P.obj _ p _ (fun i => q12 (q17.run i)) q71 (Rep.reidx q13 q17) :);
          have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 P.obj Dyn q69 p) _ q72 :); have q74 := (Transfer.tr_eq _ _ (zip (ieval x p) (ieval y p)) (ieval q69 p) _ _ q41 q73 :); have q77 := (fun (q75 : ShelfModel.Sample) => q0
          (q2 (q7.run (q11.run (q17.run q75)))) (q8 (q11.run (q17.run q75))) (q12 (q17.run q75)) (q18 q75) :); (Transfer.doneBase q17.stage _ (Transfer.finish _ _ q74 q77) :) :); (Transfer.discharge _ _ q10 _ _ q16 q79 :) :);
          (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q7) q80 :) :); (Transfer.discharge _ _ q10 _ _ q6 q82 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q83 :)
        exact Transfer.doneClose _ _ q85); clear! x y p; intro capture x p y); rfl

structure Reel where
  G : Scale
  L : Scale
  le : L ≤ G
  K : Sig G
  C : HX G K
  tape : C.Obj

variable {r : Reel}

scoped instance (priority := low) reelSmall {I : NSA.Obj} [h : r.L.Small I] : r.G.Small I := h.mono r.le

structure Cable (r : Reel) where
  w : r.K.Wire
  J : NSA.Obj.{0}
  plug : r.K.Arr (Knobs.pi (fun _ : J => r.tape.wire)) w
  [small : r.L.Small J]

namespace Cable

attribute [instance] small

instance : Law (Cable r) (internalSpace Dyn.{1}) :=
  ⟨fun a => zip (Law.code a.w) <| zip (Law.code a.J) <|
    ibox (A := Dyn.{0}) (Law.code a.plug)⟩

theorem plot_iff {P : Probe} (a : P → Cable r) :
    Plot a ↔ Plot (fun p => (a p).w) ∧ Plot (fun p => (a p).J) ∧
      Plot (fun p => (a p).plug) :=
  zip_internal.trans <| and_congr_right fun _ =>
  zip_internal.trans <| and_congr_right fun _ =>
  plot_internal (A := Dyn.{0}) _

instance : AllLegal (Cable r) :=
  ⟨fun _ P => isInternal_const P (B := Dyn.{1}) _⟩

theorem legal_w : Legal (@w r) := legal_fun fun _ _ h => ((plot_iff _).mp h).1
theorem legal_J : Legal (@J r) := legal_fun fun _ _ h => ((plot_iff _).mp h).2.1
theorem legal_plug : Legal (@plug r) := legal_fun fun _ _ h => ((plot_iff _).mp h).2.2

theorem legal_mk : Legal (@mk r) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → r.K.Wire), Plot (α := fun i => r.K.Wire) (S := internalSpace Dyn) x → ∀ (x_1 : NSA.Obj.El ↑I → Obj.{0}), Plot (α := fun i => Obj)
    (S := internalSpace Dyn) x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → r.K.Arr (Knobs.pi (I := x_1 i) fun x => r.tape.wire) (x i)), Plot (α := fun i => r.K.Arr (Knobs.pi (I := x_1 i) fun x => r.tape.wire) (x i))
    (S := internalSpace Dyn) x_2 → ∀ (x_3 : ∀ (i : NSA.Obj.El ↑I), Scale.Small r.L (x_1 i)), Plot (α := fun i => Scale.Small r.L (x_1 i)) (S := trivialSpace Unit) x_3 → Plot (α := fun i => Cable r) (S := internalSpace Dyn) fun i =>
    { w := x i, J := x_1 i, plug := x_2 i, small := x_3 i } from fun I => plot_fun (α := fun i => r.K.Wire) (β := fun i x => (J : Obj.{0}) → r.K.Arr (Knobs.pi (I := J) fun x => r.tape.wire) x → [small : Scale.Small r.L J] → Cable r)
    fun J r_1 x a => plot_fun (α := fun i => Obj) (β := fun i x_1 => r.K.Arr (Knobs.pi (I := x_1) fun x => r.tape.wire) (x i) → [small : Scale.Small r.L x_1] → Cable r) fun J_1 r_2 x_1 a_1 => plot_fun (α := fun i => r.K.Arr (Knobs.pi
    (I := x_1 i) fun x => r.tape.wire) (x (ieval r_2 i))) (β := fun i x => [small : Scale.Small r.L (x_1 i)] → Cable r) fun J_2 r_3 x_2 a_2 => plot_fun (α := fun i => Scale.Small r.L (x_1 (ieval r_3 i))) (β := fun i x => Cable r)
    fun J_3 r_4 x_3 a_3 => h J_3 (fun j => x (ieval r_2 (ieval r_3 (ieval r_4 j)))) (Plot.reindex (α := fun j => r.K.Wire) (Plot.reindex (α := fun j => r.K.Wire) (Plot.reindex (α := fun i => r.K.Wire) a r_2) r_3) r_4) (fun j => x_1
    (ieval r_3 (ieval r_4 j))) (Plot.reindex (α := fun j => Obj) (Plot.reindex (α := fun i => Obj) a_1 r_3) r_4) (fun j => x_2 (ieval r_4 j)) (Plot.reindex (α := fun i => r.K.Arr (Knobs.pi (I := x_1 (ieval r_3 i)) fun x => r.tape.wire) (x
    (ieval r_2 (ieval r_3 i)))) a_2 r_4) x_3 a_3
  refine fun T w hw J hJ p hp _s _hs => (?_ : Plot (α := fun i => Cable r) (S := internalSpace Dyn) fun i => { w := w i, J := J i, plug := p i, small := _s i })
  rw [plot_iff]
  constructor
  · assumption
  constructor <;> assumption

def edge (a : Cable r) (Z : r.C.Zone r.tape.wire) : r.C.Zone a.w :=
  (Zone.pi (fun _ : a.J => Z)).image a.plug

set_option maxRecDepth 100000 in
theorem legal_edge : Legal (@edge r) := by unfold edge; (set_option backward.isDefEq.respectTransparency false in
                                                                  let q9 := r.tape.wire
                                                                  let q11 := r.C.zoneSpace
                                                                  have q42 := fun (q41 : Cable r) => @reelSmall _ _ (@small r q41)
                                                                  exact fun (q1 : Probe) => have q44 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Cable r) (q5 : Plot q4) => have q40 := (fun
                                                                    (q6 : Probe) (q7 : NSA.Obj.El (Arr q6.obj q2.obj)) (q8 : NSA.Obj.El q6.obj → r.C.Zone q9) (q10 : Plot q8) => have q12 := (@Knobs.Coherent.legal_pi _
                                                                    (@Sig.coherent r.G r.K) q6 :); have q13 := (Plot.app (@legal_ieval_const q6.obj q2.obj q7 q6) (plot_id q6) :); have q14 := (Plot.app (@legal_J r q6) (Plot.app
                                                                    (Plot.asLegal q5 q6) q13) :); have q17 := (fun (q15 : NSA.Obj.El q6.obj) => @Sig.arity _ r.K _ (@reelSmall _ _ (@small r (q4 (ieval q7 q15)))) :);
                                                                    have q18 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q12 q14) q17 (@plot_proof q6 _ q17) :); have q24 := (fun (q19 : Probe) (q20 : NSA.Obj.El (Arr q19.obj q6.obj))
                                                                    (q21 : (j : NSA.Obj.El q19.obj) → NSA.Obj.El (q4 (ieval q7 (ieval q20 j))).J) (q22 : Plot q21) => @legal_auto _ _ _ (Knobs.allWire r.K.toKnobs) q9 q19 :);
                                                                    have q25 := (@plot_fun q6 (fun i => NSA.Obj.El (q4 (ieval q7 i)).J) (fun i x => r.K.Wire) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn (q4
                                                                    (ieval q7 i)).J) (fun i x => r.K.wireLaw) (fun i x => q9) q24 :); have q26 := (Plot.app (@Zone.legal_image r.G r.K r.C q6) (Plot.app q18 q25) :); have q27 := (Plot.app
                                                                    (@legal_w r q6) (Plot.app (Plot.asLegal q5 q6) q13) :); have q29 := (fun (q28 : NSA.Obj.El q6.obj) => @reelSmall _ _ (@small r (q4 (ieval q7 q28))) :);
                                                                    have q30 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Zone.legal_pi r.G r.K r.C q6) q14) q29 (@plot_proof q6 _ q29) :); have q36 := (fun (q31 : Probe) (q32 : NSA.Obj.El
                                                                    (Arr q31.obj q6.obj)) (q33 : (j : NSA.Obj.El q31.obj) → NSA.Obj.El (q4 (ieval q7 (ieval q32 j))).J) (q34 : Plot q33) => have q35 := (Plot.app
                                                                    (@legal_ieval_const q31.obj q6.obj q32 q31) (plot_id q31) :); (Plot.app (Plot.asLegal q10 q31) q35 :) :); have q37 := (@plot_fun q6 (fun i => NSA.Obj.El (q4
                                                                    (ieval q7 i)).J) (fun i x => r.C.Zone q9) (internalSpace Dyn) q11 (fun i => instLawElInternalSpaceDyn (q4 (ieval q7 i)).J) (fun i x => r.C.zoneLaw q9) (fun i x =>
                                                                    q8 i) q36 :); have q38 := (Plot.app (Plot.app q26 q27) (Plot.app (Plot.app q30 q25) q37) :); have q39 := (Plot.app (@legal_plug r q6) (Plot.app
                                                                    (Plot.asLegal q5 q6) q13) :); (Plot.app q38 q39 :) :); (@plot_fun q2 (fun i => r.C.Zone q9) (fun i x => r.C.Zone (q4 i).w) q11 q11 (fun i => r.C.zoneLaw q9) (fun i x =>
                                                                    r.C.zoneLaw (q4 i).w) (fun i Z => Zone.image (Zone.pi fun x => Z) (q4 i).plug) q40 :) :);
                                                                    (@plot_fun q1 (fun i => Cable r) (fun i x => r.C.Zone q9 → r.C.Zone x.w) (internalSpace Dyn) (Space.hom q11 q11) (fun i => instLawInternalSpaceDyn) (fun i x =>
                                                                       instLawForallHom) (fun i a Z => Zone.image (Zone.pi fun x => Z) a.plug) q44 :))

theorem edge_mono (a : Cable r) {U V} (h : U ≤ V) : a.edge U ≤ a.edge V :=
  Zone.image_mono _ (Zone.pi_mono (hW := by exact fun I => plot_fun fun J r_1 x a => legal_auto r.tape.wire J) (hV := by exact fun I => plot_fun fun J r_1 x a => legal_auto V J) fun _ => h)

def tin (r : Reel) : Cable r where
  w := r.tape.wire
  J := fixed Unit
  plug := Knobs.eval _ (std ())

@[simp] theorem tin_edge (Z) : (tin r).edge Z = Z := by
  change (Zone.pi (fun _ : fixed Unit => Z)).image (Knobs.eval _ (std ())) = _
  ext x
  have p4l_1 : Legal fun (x : NSA.Obj.El (fixed Unit)) => r.tape.wire := id fun (I : Probe) => plot_fun fun (J : Probe) (r_1 : NSA.Obj.El (Arr ↑J ↑I)) (x : NSA.Obj.El ↑J → NSA.Obj.El (fixed Unit)) (a : Plot x) => legal_auto r.tape.wire J
  have p4l_2 : Legal fun (x : NSA.Obj.El (fixed Unit)) => Z := id fun (I : Probe) => plot_fun fun (J : Probe) (r_1 : NSA.Obj.El (Arr ↑J ↑I)) (x : NSA.Obj.El ↑J → NSA.Obj.El (fixed Unit)) (a : Plot x) => legal_auto Z J
  simp (disch := assumption) only [Zone.mem_image,Zone.mem_pi,Pin.act_eval]
  refine ⟨?_,?_⟩
  · rintro ⟨y,hy,rfl⟩; exact hy _
  · exact fun hx => ⟨Pin.pi (fun _ => x),by exact of_eq_true (Eq.trans (forall_congr fun i => Eq.trans (congrArg (Zone.contains Z) (Pin.eval_pi i (id fun I => plot_fun fun J r_1 x a => legal_auto r.tape.wire J) (id fun I => plot_fun
                                              fun J r_1 x_1 a => legal_auto x J))) (eq_true hx)) (implies_true (NSA.Obj.El (fixed Unit)))),
      by exact of_eq_true (Eq.trans (congrFun' (congrArg Eq (Pin.eval_pi (std ()) (id fun I => @plot_fun I (fun i => NSA.Obj.El (fixed Unit)) (fun i x => r.K.Wire) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn
        (fixed Unit)) (fun i x => r.K.wireLaw) (fun i x => r.tape.wire) fun J r_1 x a => @legal_auto r.K.Wire (internalSpace Dyn) r.K.wireLaw r.K.allWire r.tape.wire J) (id fun I => @plot_fun I (fun i => NSA.Obj.El (fixed Unit)) (fun i x =>
        r.C.Pin ⊤ r.tape.wire) (internalSpace Dyn) (r.C.pinSpace ⊤) (fun i => instLawElInternalSpaceDyn (fixed Unit)) (fun i x => r.C.pinLaw ⊤ r.tape.wire) (fun i x_1 => x) fun J r_1 x_1 a => @legal_auto (r.C.Pin ⊤ r.tape.wire)
        (r.C.pinSpace ⊤) (r.C.pinLaw ⊤ r.tape.wire) (r.C.pinAll ⊤ r.tape.wire) x J))) x) (eq_self x))⟩

end Cable
