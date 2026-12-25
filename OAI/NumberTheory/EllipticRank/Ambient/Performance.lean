-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Ambient.Production
public import OAI.NumberTheory.EllipticRank.FQ.Input

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits NSA Growth

open OAI.NumberTheory.EllipticRank.FQ

/-- FQ input side conditions. -/
structure Runnable (f : Hy Frame) (G : Scale) (A : ℝˢ) : Prop where
  ready : Oracle.Ready
  age : 1 ≤ A ∧ A ≺ (Transfer.Prog.read ((_ : PUnit.{1}) × Frame) (fun ρ => ℝ) (fun ρ => Nat.cast (delta% ρ.2).s.J) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty f) (fixed ℝ) (by
                        (set_option backward.isDefEq.respectTransparency false in
                         have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ f _ q2
                           (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast ρ.2.s.J) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q6 :)
                         exact Transfer.doneClose _ _ q8)))
  width : Oracle.width ≤ (Transfer.Prog.read ((_ : PUnit.{1}) × Frame) (fun ρ => ℝ) (fun ρ => Nat.cast (delta% ρ.2).s.M) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty f) (fixed ℝ) (by
                             (set_option backward.isDefEq.respectTransparency false in
                              have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ f _ q2
                                (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast ρ.2.s.M) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q6 :)
                              exact Transfer.doneClose _ _ q8)))
  L_mod : (Transfer.Prog.read ((_ : PUnit.{1}) × Frame) (fun ρ => ℝ) (fun ρ => (delta% ρ.2).s.L) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty f) (fixed ℝ) (by
              (set_option backward.isDefEq.respectTransparency false in
               have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ f _ q2
                 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.s.L) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q6 :)
               exact Transfer.doneClose _ _ q8))) ≼ₐ[G.v] 1
  g_large : 1 ≺ₐ[G.v] (Transfer.Prog.read ((_ : PUnit.{1}) × Frame) (fun ρ => ℝ) (fun ρ => Nat.cast (delta% ρ.2).s.G) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty f) (fixed ℝ) (by
                          (set_option backward.isDefEq.respectTransparency false in
                           have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ f _ q2
                             (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast ρ.2.s.G) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q6 :)
                           exact Transfer.doneClose _ _ q8)))
  marks_light : G.Light (I := Transfer.Prog.readType ((_ : PUnit.{1}) × Frame) (fun ρ => (delta% ρ.2).Label) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty f)) 
                                          (Transfer.Prog.read ((_ : PUnit.{1}) × Frame) (fun ρ => Finset (delta% ρ.2).Label) (fun ρ => (delta% ρ.2).labels) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty f)
                                             (HFinset (Transfer.Prog.readType ((_ : PUnit.{1}) × Frame) (fun ρ => (delta% ρ.2).Label) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty f))) (by
                                              (set_option backward.isDefEq.respectTransparency false in
                                               have q10 := fun (q1 : ShelfModel.Stage) => have q8 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ f _ q2
                                                 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Transfer.Prog.readType ((_ : PUnit.{1}) × Frame) (fun ρ =>
                                                 ρ.2.Label) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty f)) _ (fun i => (q2 i).Label) (@Transfer.Prog.models_empty q1)
                                                 (@Transfer.Prog.rep_readType q1 _ _ _ _ q4) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q5 :); have q7 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × Frame)
                                                 (fun ρ => Finset ρ.2.Label) (fun ρ => ρ.2.labels) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty f) (HFinset (Transfer.Prog.readType
                                                 ((_ : PUnit.{1}) × Frame) (fun ρ => ρ.2.Label) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty f))) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q6 :);
                                                 (Transfer.doneBase q1 _ q7 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q8 :)
                                               exact Transfer.doneClose _ _ q10)))
  places_test : Testable (Transfer.Prog.readType ((_ : PUnit.{1}) × Frame) (fun ρ => (delta% ρ.2).K.V) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty f))

theorem runnable (x : Input) : Runnable x.f x.G x.A :=
  { ready := x.ready
    age := x.age
    width := x.width
    L_mod := x.L_mod
    g_large := x.g_large
    marks_light := x.marks_light
    places_test := x.places_test }

def frameOf (p : Hy Production) : Hy Frame := Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => Frame) (fun ρ => Production.frame (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production)
  (fixed Production) Transfer.Prog.empty p) (fixed Frame) (by
                                                  (set_option backward.isDefEq.respectTransparency false in
                                                   have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                                     (fixed Production) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Frame) (fun ρ => Production.frame ρ.2) _ (fixed Frame) _ q4
                                                     (@Transfer.tr_std q1 (Type 2) Frame) :); (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q6 :)
                                                   exact Transfer.doneClose _ _ q8))

/-- A viewing at one precision. -/
structure Performance where
  p : Hy Production
  G : Scale
  A : ℝˢ
  run : Runnable (frameOf p) G A

abbrev Performance.input (z : Performance) : FQ.Input :=
  { z.run with f := frameOf z.p, G := z.G, A := z.A }


theorem Performance.label (z : Performance) :
    z.input.P = fixed Nat.Primes := by
  (suffices q0 : ∀ (P : Production), (Production.frame P).Label = Nat.Primes from (by
      set_option backward.isDefEq.respectTransparency false in
      have q13 := fun (q6 : ShelfModel.Stage) => have q11 := (fun (q7 : ShelfModel.Sample → Production) (q8 : Rep q6 z.p q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q7
        (@Transfer.Prog.models_empty q6) q8 :); have q10 := (Transfer.Prog.fits _ (fun ρ => Frame) (fun ρ => Production.frame ρ.2) _ (fixed Frame) _ q9 (@Transfer.tr_std q6 (Type 2) Frame) :); (Transfer.doneBase q6 _ q10 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 (Type 2) Production) q11 :)
      have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q22 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
        have q14 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q13) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((input z).f) _ (fun i => Production.frame (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) q15 :);
        have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.Label) _ _ q16 :); have q18 := (Transfer.tr_eq _ _ (Input.P (input z)) _ _ _ q17 (@Transfer.tr_std q4.stage Type Nat.Primes) :); have q20 := (fun (q19 : ShelfModel.Sample) =>
        q0 (q2 (q4.run q19)) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q18 q20) :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q22 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q24 :)
      exact Transfer.doneClose _ _ q26); intro P)
  rfl

end OAI.NumberTheory.EllipticRank.Casting
