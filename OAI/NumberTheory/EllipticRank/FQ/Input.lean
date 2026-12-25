-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.FQ.Frame
public import OAI.NumberTheory.RankCircuits.NSA.RTrop
public import OAI.NumberTheory.RankCircuits.NSA.Named
public import OAI.NumberTheory.RankCircuits.NSA.RSum

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ
open Gems OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
set_option synthInstance.maxSize 4096

/-- FQ parameters including base frame. `G` is our working
scale, `A` gives depth budget (times standard constants). -/
structure Input where
  ready : Oracle.Ready
  f : Hy Frame
  G : Scale
  A : ℝˢ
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


namespace Input

variable (z : Input)

def g : Hy Grid := Transfer.Prog.read ((_ : PUnit.{1}) × Frame) (fun ρ => Grid) (fun ρ => (delta% ρ.2).g) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (fixed Grid) (by
                       (set_option backward.isDefEq.respectTransparency false in
                        have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q2
                          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Grid) (fun ρ => ρ.2.g) _ (fixed Grid) _ q4 (@Transfer.tr_std q1 (Type 1) Grid) :); (Transfer.doneBase q1 _ q5 :) :);
                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q6 :)
                        exact Transfer.doneClose _ _ q8))
def loc : NSA.Obj.{0} := Transfer.Prog.readType ((_ : PUnit.{1}) × Frame) (fun ρ => (delta% ρ.2).K.V) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2))
def P : NSA.Obj.{0} := Transfer.Prog.readType ((_ : PUnit.{1}) × Frame) (fun ρ => (delta% ρ.2).Label) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2))
def marks : HFinset z.P := Transfer.Prog.read ((_ : PUnit.{1}) × Frame) (fun ρ => Finset (delta% ρ.2).Label) (fun ρ => (delta% ρ.2).labels) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2))
  (HFinset (P z)) (by
                               (set_option backward.isDefEq.respectTransparency false in
                                have q10 := fun (q1 : ShelfModel.Stage) => have q8 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q2
                                  (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (P z) _ (fun i => (q2 i).Label) (@Transfer.Prog.models_empty q1)
                                  (@Transfer.Prog.rep_readType q1 _ _ _ _ q4) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q5 :); have q7 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × Frame) (fun ρ =>
                                  Finset ρ.2.Label) (fun ρ => ρ.2.labels) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (HFinset (P z)) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q6 :);
                                  (Transfer.doneBase q1 _ q7 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q8 :)
                                exact Transfer.doneClose _ _ q10))
def Ω : NSA.Obj.{0} := Transfer.Prog.readType ((_ : PUnit.{1}) × Frame) (fun ρ => (delta% ρ.2).roll.Ω) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2))
def J : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Frame) (fun ρ => ℝ) (fun ρ => Nat.cast (delta% ρ.2).s.J) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (fixed ℝ) (by
                  (set_option backward.isDefEq.respectTransparency false in
                   have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q2
                     (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast ρ.2.s.J) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q6 :)
                   exact Transfer.doneClose _ _ q8))
def l : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Frame) (fun ρ => ℝ) (fun ρ => Nat.cast (delta% ρ.2).s.l) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (fixed ℝ) (by
                  (set_option backward.isDefEq.respectTransparency false in
                   have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q2
                     (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast ρ.2.s.l) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q6 :)
                   exact Transfer.doneClose _ _ q8))
def Gbig : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Frame) (fun ρ => ℝ) (fun ρ => Nat.cast (delta% ρ.2).s.G) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (fixed ℝ) (by
                     (set_option backward.isDefEq.respectTransparency false in
                      have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q2
                        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast ρ.2.s.G) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q6 :)
                      exact Transfer.doneClose _ _ q8))
def M : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Frame) (fun ρ => ℝ) (fun ρ => Nat.cast (delta% ρ.2).s.M) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (fixed ℝ) (by
                  (set_option backward.isDefEq.respectTransparency false in
                   have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q2
                     (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast ρ.2.s.M) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q6 :)
                   exact Transfer.doneClose _ _ q8))
def B : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Frame) (fun ρ => ℝ) (fun ρ => (delta% ρ.2).s.B) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (fixed ℝ) (by
                  (set_option backward.isDefEq.respectTransparency false in
                   have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q2
                     (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.s.B) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q6 :)
                   exact Transfer.doneClose _ _ q8))
def L : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Frame) (fun ρ => ℝ) (fun ρ => (delta% ρ.2).s.L) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (fixed ℝ) (by
                  (set_option backward.isDefEq.respectTransparency false in
                   have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q2
                     (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.s.L) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q6 :)
                   exact Transfer.doneClose _ _ q8))

/-- Reduction depth. -/
def D : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Frame) (fun ρ => ℝ) (fun ρ => (delta% ρ.2).depth) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (fixed ℝ) (by
                  (set_option backward.isDefEq.respectTransparency false in
                   have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q2
                     (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.depth) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q6 :)
                   exact Transfer.doneClose _ _ q8))

/-- Discount. -/
def d : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Frame) (fun ρ => ℝ) (fun ρ => Inv.Scale.disc (delta% ρ.2).s) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (fixed ℝ) (by
                  (set_option backward.isDefEq.respectTransparency false in
                   have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q2
                     (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Inv.Scale.disc ρ.2.s) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q6 :)
                   exact Transfer.doneClose _ _ q8))

instance : Testable z.loc := z.places_test
instance : z.G.Light z.marks := z.marks_light

theorem age_size : 1 ≤ z.A ∧ z.A ≺ z.J := z.age

theorem j_size :
    (1 ≺ z.J) ∧ 0 ≤ z.J ∧ z.J ≤ z.l ∧ z.l ≤ z.L ∧ z.G.Mod z.L := by
  have : z.J ≤ z.l ∧ z.l ^ 32 ≤ z.L := by
    (suffices q0 : ∀ (F : Frame), LE.le (α := ℝ) (Nat.cast F.s.J) (Nat.cast F.s.l) ∧ HPow.hPow (α := ℝ) (Nat.cast F.s.l) (OfNat.ofNat (nat_lit 32)) ≤ F.s.L from (by
        set_option backward.isDefEq.respectTransparency false in
        have q13 := fun (q6 : ShelfModel.Stage) => have q11 := (fun (q7 : ShelfModel.Sample → Frame) (q8 : Rep q6 z.f q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q7
          (@Transfer.Prog.models_empty q6) q8 :); have q10 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast ρ.2.s.J) _ (fixed ℝ) _ q9 (@Transfer.tr_std q6 Type ℝ) :); (Transfer.doneBase q6 _ q10 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 (Type 2) Frame) q11 :)
        have q24 := fun (q17 : ShelfModel.Stage) => have q22 := (fun (q18 : ShelfModel.Sample → Frame) (q19 : Rep q17 z.f q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q18
          (@Transfer.Prog.models_empty q17) q19 :); have q21 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast ρ.2.s.l) _ (fixed ℝ) _ q20 (@Transfer.tr_std q17 Type ℝ) :); (Transfer.doneBase q17 _ q21 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 (Type 2) Frame) q22 :)
        have q28 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 32 (l z)
        have q38 := fun (q31 : ShelfModel.Stage) => have q36 := (fun (q32 : ShelfModel.Sample → Frame) (q33 : Rep q31 z.f q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q32
          (@Transfer.Prog.models_empty q31) q33 :); have q35 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.s.L) _ (fixed ℝ) _ q34 (@Transfer.tr_std q31 Type ℝ) :); (Transfer.doneBase q31 _ q35 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 (Type 2) Frame) q36 :)
        have q49 := fun (q1 : ShelfModel.Stage) => have q47 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q45 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
          have q14 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q13) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (J z) _ (fun i => Nat.cast (q2 (q4.run i)).s.J) (@Transfer.Prog.models_empty q4.stage) q15 :);
          have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q24) _ q14 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (l z) _ (fun i => Nat.cast (q2 (q4.run i)).s.l) q16 q25 :);
          have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q26 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ q28 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q4.stage) q25) :);
          have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (l z ^ 32 :) _ ((fun i => Nat.cast (q2 (q4.run i)).s.l ^ 32 : (ShelfModel.Sample → ℝ)) :) (@Transfer.Prog.models_empty q4.stage) q29 :);
          have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ q14 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (L z) _ (fun i => (q2 (q4.run i)).s.L) q30 q39 :);
          have q41 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q40 :); have q43 := (fun (q42 : ShelfModel.Sample) => q0 (q2 (q4.run q42)) :); have q44 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q27 q41) q43 :);
          (Transfer.doneBase q4.stage _ q44 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q47 :)
        exact Transfer.doneClose _ _ q49); intro F); exact ⟨by exact_mod_cast F.s.J_le,F.s.l_le⟩
  have : 0 ≤ z.J := by (suffices q0 : ∀ (capture : Frame), @LE.le ℝ _ 0 (Nat.cast capture.s.J) from (by
                           set_option backward.isDefEq.respectTransparency false in
                           have q12 := fun (q5 : ShelfModel.Stage) => have q10 := (fun (q6 : ShelfModel.Sample → Frame) (q7 : Rep q5 z.f q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q6
                             (@Transfer.Prog.models_empty q5) q7 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast ρ.2.s.J) _ (fixed ℝ) _ q8 (@Transfer.tr_std q5 Type ℝ) :); (Transfer.doneBase q5 _ q9 :) :);
                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 (Type 2) Frame) q10 :)
                           have q21 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q19 := (fun
                             (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                             have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q12) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (J z) _ (fun i => Nat.cast (q2 i).s.J) q4 q14 :);
                             have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q15 :); have q18 := (Transfer.finish _ _ q16 (fun (q17 : ShelfModel.Sample) => q0 (q2 q17)) :); (Transfer.doneBase q1 _ q18 :) :);
                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q19 :)
                           exact Transfer.doneClose _ _ q21); intro capture); positivity
  have : 1 ≺ z.J := by (set_option backward.isDefEq.respectTransparency false in
                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                        have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                        let q6 := Tropic.Step.one q5
                        have q7 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => z.A) fun h => J z) (Tropic.fork q5 2 (fun h => q6) fun h => Tropic.Op.sub q5 q6 z.A) }) 3
                          (Tropic.Op.sub q5 q6 z.A) 7 rfl rfl
                        have q8 := @Iff.mp (1 ≤ z.A) (Tropic.Good q5 true true (Tropic.Op.sub q5 q6 z.A)) (Tropic.Op.leSub q5 q6 z.A) (And.left (age_size z))
                        have q9 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => z.A) fun h => J z) (Tropic.fork q5 2 (fun h => q6) fun h => Tropic.Op.sub q5 q6 z.A) }) 0 z.A 7 rfl rfl
                        have q13 := fun (q3 : ¬Tropic.Promo q5 true q6 z.A) => have q10 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q9 q3) (Tropic.Pack.swap
                          (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q7 q8) :); have q11 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q6 _ (@Tropic.Lin.radd q5 _ _ _
                          (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 0 _ 7 rfl rfl) q6 _ (@Tropic.spot_intro q5 _ 2 q6 7 rfl rfl) (@Tropic.Op.subRow q5 q6 _))) _ q10 :);
                          (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q5 _ 2 q6 7 rfl rfl) _ q11 0 (@Tropic.checked q5 _ _ 7 rfl rfl) (Tropic.Step.pos_one q5) :)
                        have q14 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q13)
                        let q16 := Tropic.Step.two q5
                        have q18 := @Iff.mp _ (¬Tropic.Cmp q5 q16 (J z) z.A) (Iff.refl (¬Grow 2 (J z) z.A)) (And.right (age_size z))
                        have q20 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => z.A) fun h => J z) (Tropic.fork q5 2 (fun h => q6) fun h => Tropic.Op.sub q5 q6 z.A) }) 1 (J z) 7 rfl rfl
                        have q22 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => z.A) fun h => J z) (Tropic.fork q5 2 (fun h => q6) fun h => Tropic.Op.sub q5 q6 z.A) }) (Tropic.Pack.plus
                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                          (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
                        have q24 := fun (q1 : ¬Much 2 1 (J z)) => have q17 := (fun (q15 : ¬Tropic.Cmp q5 q16 (J z) q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q15) :); have q19 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q17)
                          (Tropic.Step.cmp_z _ _ _ _ q18) :); have q21 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ q16 q16 _ _ q20 q6 _ (@Tropic.spot_intro q5 _ 2 q6 7 rfl rfl) (Classical.byContradiction q17)
                          (Tropic.Step.cmp_z _ _ _ _ q18) (@Tropic.Mag.rootMark q5 q16)) _ (@Tropic.Mag.weak q5 _ q16 q16 q6 _ (@Tropic.spot_intro q5 _ 2 q6 7 rfl rfl) _ _ q9 q14 q19 (@Tropic.Mag.rootMark q5 q16)) :);
                          have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ q20 q18 (Tropic.Step.cmp_link _ q16 _ _ q14 q19) _ q21 q22 :); (Tropic.Mag.finish _ _ q23 :)
                        exact Classical.byContradiction q24)
  refine ⟨‹_›, ‹_›, ?_, ?_, z.L_mod⟩ <;> (first
                                          | (set_option backward.isDefEq.respectTransparency false in
                                             rename_i qi1 _
                                             exact Classical.byContradiction (fun (q1 : ¬J z ≤ l z) => q1 (And.left qi1)))
                                          | (set_option backward.isDefEq.respectTransparency false in
                                             rename_i qi1 qi2
                                             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                             let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                             have q6 := fun (q2 : Tropic.Good q4 false false (Tropic.Step.one q4)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                             let q7 := Tropic.Step.two q4
                                             let q8 := l z ^ 32
                                             let q9 := Tropic.Op.sub q4 q8 (L z)
                                             let q10 := Tropic.Op.sub q4 (l z) (L z)
                                             let q11 : (Tropic.Basis q4) := { base := 257, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => J z) (Tropic.fork q4 2 (fun h => l z) fun h =>
                                                                                q8)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q9) fun h => q10) (Tropic.fork q4 6 (fun h => L z) fun h => Tropic.Op.sub q4 (J z) (l z))) }
                                             have q12 := Tropic.spot_intro q4 q11 0 (Tropic.Step.one q4) 257 rfl rfl
                                             have q13 := Tropic.Mag.ofUnit _ _ q7 _ (Tropic.Mag.ofOne _ _ _ q12)
                                             have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 4 q9 257 rfl rfl) _ _ (Tropic.spot_intro q4 q11 6 (L z) 257 rfl rfl) _ _ (Tropic.spot_intro q4 q11 3 q8 257 rfl rfl)
                                               (Tropic.Op.subRow q4 q8 (L z))
                                             have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q11 _ (@Tropic.Lin.radd q4 q11 q10 _ (Tropic.spot_intro q4 q11 5 q10 257 rfl rfl) _ _ (@Tropic.spot_intro q4 q11 6 _ 257 rfl rfl) _ _
                                               (Tropic.spot_intro q4 q11 2 (l z) 257 rfl rfl) (@Tropic.Op.subRow q4 _ _))) _ q15
                                             have q19 := Tropic.Lin.ofGood _ _ true q10 false _ _ (Tropic.spot_intro q4 q11 3 q8 257 rfl rfl) (Tropic.Step.pow_even q4 (l z) q8 16 rfl)
                                             have q20 := @Iff.mp _ (Tropic.Good q4 true true q9) (Tropic.Op.leSub q4 q8 (L z)) (And.right qi1)
                                             have q21 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q4 q11 4 q9 257 rfl rfl) q20
                                             have q22 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 257 3)) q19 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 257 4))) q21
                                             have q33 := Tropic.Mag.strong _ _ q7 _ _ _ q12 _ _ (Tropic.spot_intro q4 q11 1 (J z) 257 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) this) q6
                                             have q37 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                             have q38 := @Iff.mp _ (¬Tropic.Cmp q4 q7 (J z) (Tropic.Step.one q4)) (Iff.refl (¬Grow 2 (J z) 1)) this
                                             have q45 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q4 q11 4 q9 257 rfl rfl) q20
                                             have q61 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 257 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 257 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 257 0)) 31) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 257 2)) 32) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 257 3)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 257 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 257 0)))) 30) (Tropic.Pack.plus
                                               (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 257 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 257 1)))) 31) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                                               (Nat.pow 257 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 257 3)))) 32))))) 257 rfl rfl
                                             have q66 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 5 q10 257 rfl rfl) _ _ (Tropic.spot_intro q4 q11 6 (L z) 257 rfl rfl) _ _ (Tropic.spot_intro q4 q11 2 (l z) 257 rfl rfl)
                                               (Tropic.Op.subRow q4 (l z) (L z))
                                             have q67 := Tropic.Lin.rzPlus _ _ _ q66 _ (@Tropic.Lin.rzPlus q4 q11 _ (@Tropic.Lin.radd q4 q11 _ _ (@Tropic.spot_intro q4 q11 7 _ 257 rfl rfl) _ _ (Tropic.spot_intro q4 q11 2
                                               (l z) 257 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 (J z) 257 rfl rfl) (@Tropic.Op.subRow q4 _ _)) _ (@Tropic.Lin.rzNeg q4 q11 _ q15))
                                             have q74 := Tropic.spot_intro q4 q11 7 (Tropic.Op.sub q4 (J z) (l z)) 257 rfl rfl
                                             have q75 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (J z) (l z))) (Tropic.Op.leSub q4 (J z) (l z)) (And.left qi1)
                                             have q82 := fun (q80 : Tropic.Good q4 true true (J z)) => Tropic.Step.cmp_z _ _ _ _ q38 (Tropic.Step.sign_zero q4 (J z) qi2 q80)
                                             have q91 := Tropic.Lin.ofGood _ _ true q9 false _ _ (Tropic.spot_intro q4 q11 3 q8 257 rfl rfl) (Tropic.Step.pow_even q4 (l z) q8 16 rfl)
                                             have q95 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 257 5))
                                               (Tropic.Pack.spot (Nat.pow 257 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 257 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 257 4)) (Tropic.Pack.spot
                                               (Nat.pow 257 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 257 3))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 257 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 257 5))
                                               (Tropic.Pack.spot (Nat.pow 257 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 257 4)) 1))) 257 rfl rfl
                                             have q102 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 257 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 257 0)))) (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 257 0)) 31) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 257 2)) 32)
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 257 3))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 257 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 257 0)))) 30)))
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 257 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 257 3)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 257 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 257 1)))) 32) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 257 2)) (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 257 4)))) 32))))) 257 rfl rfl
                                             have q104 := fun (q1 : ¬l z ≤ L z) => have q24 := (fun (q23 : Tropic.Good q4 true true q10) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ _) q23) :); have q26 := (fun
                                               (q14 : ¬Tropic.Promo q4 true q10 (l z)) => have q17 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q11 2 (l z) 257 rfl rfl) q14 :); have q18 := (Tropic.Lin.plus _ _ _ _ _
                                               (Tropic.Lin.ofZero _ _ true q10 _ q16) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 257 2))) q17 :); (Tropic.Lin.finish q4 q11 true q10 true (Tropic.Pack.spot (Nat.pow 257 5))
                                               (Tropic.spot_intro q4 q11 5 q10 257 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 257 5))
                                               (Tropic.Pack.spot (Nat.pow 257 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 257 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 257 4)) (Tropic.Pack.spot
                                               (Nat.pow 257 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 257 3))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 257 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 257 3))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 257 4))))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q22) 0 (@Tropic.checked q4 q11 _ 257 rfl rfl) q24 :) :); have q27 := (Tropic.Step.promo_cmp _ _ _ _
                                               (Classical.byContradiction q26) :); have q30 := (fun (q28 : Tropic.Good q4 false false q10) => have q29 := (@Iff.mpr _ (Tropic.Good q4 true true q10) (Tropic.Op.leSub q4 (l z) (L z))
                                               (Tropic.Step.of_zero _ _ true q28) :); (q1 q29 :) :); have q31 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q4 q11 2 (l z) 257 rfl rfl) _ _ (Tropic.spot_intro q4 q11 3 q8 257 rfl rfl) _ rfl
                                               (Tropic.Step.cmp_link _ q7 _ _ q27 q30) :); have q32 := (Tropic.Mag.ofUnit _ _ q7 _ (Tropic.Mag.negUnit _ _ _ q31) :); have q34 := (Tropic.Mag.plus _ _ _ _ q32 _
                                               (Tropic.Mag.times _ _ _ _ q33 30) :); have q35 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q13 31) _ q34 :); have q43 := (fun (q41 : ¬Tropic.Good q4 true false q10) => q1
                                               (@Iff.mpr _ _ (Tropic.Op.leSub q4 (l z) (L z)) (@Tropic.Step.sign_cover q4 q10 q41)) :); have q44 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q4 q11 5 q10 257 rfl rfl)
                                               (Classical.byContradiction q43) :); have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 257 5)) q44 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 257 4))) q45 :); have q51 := (fun
                                               (q49 : Tropic.Good q4 true true q8) => Tropic.Step.cmp_link _ q7 _ _ q27 q30 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 _ q8 31 rfl) (@Tropic.Step.sign_zero q4 q8 (Tropic.Step.pow_even q4
                                               (l z) q8 16 rfl) q49)) :); have q53 := (fun (q40 : ¬Tropic.Cmp q4 q7 q8 (l z)) => have q47 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q11 2 (l z) 257 rfl rfl) q40 :);
                                               have q48 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q11 _ q8 _ q16) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 257 2))) q47 :); (Tropic.Lin.finish q4 q11 true q8 true
                                               (Tropic.Pack.spot (Nat.pow 257 3)) (Tropic.spot_intro q4 q11 3 q8 257 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 257 5)) (Tropic.Pack.spot (Nat.pow 257 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 257 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                               (Nat.pow 257 4)) (Tropic.Pack.spot (Nat.pow 257 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 257 3))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 257 2)))) (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 257 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 257 4))))) (Tropic.Lin.plus _ _ _ _ _ q48 _ q46) 0 (@Tropic.checked q4 q11 _ 257 rfl rfl) q51 :) :);
                                               have q56 := (fun (q54 : Tropic.Good q4 false false q8) => Tropic.Step.cmp_link _ q7 _ _ q27 q30 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 _ q8 31 rfl) q54) :);
                                               have q57 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 3 q8 257 rfl rfl) _ _ (Tropic.spot_intro q4 q11 2 (l z) 257 rfl rfl) (Classical.byContradiction q53) q56
                                               (Tropic.Mag.rootMark q4 q7) :); have q63 := (fun (q36 : Tropic.Cmp q4 q7 (J z) q8) => have q39 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 1 (J z) 257 rfl rfl) _ _
                                               (Tropic.spot_intro q4 q11 3 q8 257 rfl rfl) q36 (Tropic.Step.cmp_z _ _ _ _ q38) (Tropic.Mag.rootMark q4 q7) :); have q58 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q39 31) _
                                               (Tropic.Mag.times _ _ _ _ q57 32) :); have q59 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q33 30) _ q58 :); have q60 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q11 q7 _
                                               (Tropic.Mag.times _ _ _ _ q13 31) _ q32) _ q59 :); have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ (Tropic.spot_intro q4 q11 1 (J z) 257 rfl rfl) q38 q6 _ q60 q61 :);
                                               (Tropic.Mag.finish _ _ q62 :) :); have q64 := (Tropic.Mag.strong _ _ q7 _ _ _ (Tropic.spot_intro q4 q11 3 q8 257 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 (J z) 257 rfl rfl) q63 q56 :);
                                               have q71 := (fun (q68 : Tropic.Cmp q4 q7 (J z) q10) => have q69 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 q11 q7 _ (@Tropic.Mag.weak q4 q11 q7 q7 _ _ (Tropic.spot_intro q4 q11 1
                                               (J z) 257 rfl rfl) q10 _ (Tropic.spot_intro q4 q11 5 q10 257 rfl rfl) q68 (Tropic.Step.cmp_z _ _ _ _ q38) (Tropic.Mag.rootMark q4 q7)) 31) _ (@Tropic.Mag.plus q4 q11 q7 _
                                               (@Tropic.Mag.times q4 q11 q7 _ (@Tropic.Mag.weak q4 q11 q7 q7 q10 _ (Tropic.spot_intro q4 q11 5 q10 257 rfl rfl) _ _ (Tropic.spot_intro q4 q11 2 (l z) 257 rfl rfl) q27 q30
                                               (Tropic.Mag.rootMark q4 q7)) 31) _ q57) :); have q70 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ (Tropic.spot_intro q4 q11 1 (J z) 257 rfl rfl) q38 q6 _ (Tropic.Mag.plus _ _ _ _ q35 _ q69)
                                               (@Tropic.checked q4 q11 _ 257 rfl rfl) :); (Tropic.Mag.finish _ _ q70 :) :); have q72 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q11 5 q10 257 rfl rfl) q71 :);
                                               have q73 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true (J z) _ q67) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 257 5))) q72 :); have q76 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                               (Tropic.spot_intro q4 q11 3 q8 257 rfl rfl) q63 :); have q84 := (fun (q65 : ¬Tropic.Cmp q4 q7 (J z) q9) => have q77 := (Tropic.Lin.ofSmall _ _ true _ false _ _
                                               (Tropic.spot_intro q4 q11 4 q9 257 rfl rfl) q65 :); have q78 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 257 3))) q76 (Tropic.Pack.spot (Nat.pow 257 4)) q77 :);
                                               have q79 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 257 7))) (Tropic.Lin.ofGood _ _ _ (J z) _ _ _ q74 q75) _ q78 :); (Tropic.Lin.finish q4 q11 true (J z) true
                                               (Tropic.Pack.spot (Nat.pow 257 1)) (Tropic.spot_intro q4 q11 1 (J z) 257 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                               (Nat.pow 257 5)) (Tropic.Pack.spot (Nat.pow 257 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 257 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                               (Nat.pow 257 7)) (Tropic.Pack.spot (Nat.pow 257 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 257 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                               (Nat.pow 257 4)) (Tropic.Pack.spot (Nat.pow 257 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 257 3))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 257 5)))) (Tropic.Pack.plus
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 257 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 257 3))) (Tropic.Pack.spot (Nat.pow 257 4)))))
                                               (Tropic.Lin.plus _ _ _ _ _ q73 _ q79) 0 (@Tropic.checked q4 q11 _ 257 rfl rfl) q82 :) :); have q85 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 1 (J z) 257 rfl rfl) _ _
                                               (Tropic.spot_intro q4 q11 4 q9 257 rfl rfl) (Classical.byContradiction q84) (Tropic.Step.cmp_z _ _ _ _ q38) (Tropic.Mag.rootMark q4 q7) :); have q89 := (fun
                                               (q87 : Tropic.Good q4 true false q9) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q84) (Tropic.Step.cmp_z _ _ _ _ q38) (Tropic.Step.sign_zero _ _ q87 q20) :);
                                               have q90 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q4 q11 5 q10 257 rfl rfl) (Classical.byContradiction q43) :); have q92 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                               (Nat.pow 257 5)) q90 (Tropic.Pack.spot (Nat.pow 257 3)) q91 :); have q97 := (fun (q86 : ¬Tropic.Cmp q4 q7 q9 (l z)) => have q93 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                               (Tropic.spot_intro q4 q11 2 (l z) 257 rfl rfl) q86 :); have q94 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q11 _ q9 _ q16) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 257 2))) q93 :); (Tropic.Lin.finish q4 q11 true q9 false (Tropic.Pack.spot (Nat.pow 257 4)) (Tropic.spot_intro q4 q11 4 q9 257 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 257 5)) (Tropic.Pack.spot (Nat.pow 257 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 257 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 257 4)) (Tropic.Pack.spot (Nat.pow 257 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 257 3)))))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 257 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 257 5)) (Tropic.Pack.spot (Nat.pow 257 3))))
                                               (Tropic.Lin.plus _ _ _ _ _ q94 _ q92) 0 q95 q89 :) :); have q98 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q84) (Tropic.Step.cmp_z _ _ _ _ q38) :);
                                               have q99 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 4 q9 257 rfl rfl) _ _ (Tropic.spot_intro q4 q11 2 (l z) 257 rfl rfl) (Classical.byContradiction q97) q98
                                               (Tropic.Mag.rootMark q4 q7) :); have q100 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q85 32) _ (Tropic.Mag.times _ _ _ _ q99 32) :); have q101 := (Tropic.Mag.plus _ _ _ _ q35 _
                                               (Tropic.Mag.plus _ _ _ _ q64 _ q100) :); have q103 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ (Tropic.spot_intro q4 q11 1 (J z) 257 rfl rfl) q38 q6 _ q101 q102 :);
                                               (Tropic.Mag.finish _ _ q103 :)
                                             exact Classical.byContradiction q104))

theorem g_size :
    0 ≤ z.Gbig ∧ (1 ≺ₐ[z.G.v] z.Gbig) ∧ z.Gbig ≤ z.M := by
  have : 0 ≤ z.Gbig := by (suffices q0 : ∀ (capture : Frame), @LE.le ℝ _ 0 (Nat.cast capture.s.G) from (by
                              set_option backward.isDefEq.respectTransparency false in
                              have q12 := fun (q5 : ShelfModel.Stage) => have q10 := (fun (q6 : ShelfModel.Sample → Frame) (q7 : Rep q5 z.f q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q6
                                (@Transfer.Prog.models_empty q5) q7 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast ρ.2.s.G) _ (fixed ℝ) _ q8 (@Transfer.tr_std q5 Type ℝ) :); (Transfer.doneBase q5 _ q9 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 (Type 2) Frame) q10 :)
                              have q21 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q19 := (fun
                                (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q12) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Gbig z) _ (fun i => Nat.cast (q2 i).s.G) q4 q14 :);
                                have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q15 :); have q18 := (Transfer.finish _ _ q16 (fun (q17 : ShelfModel.Sample) => q0 (q2 q17)) :); (Transfer.doneBase q1 _ q18 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q19 :)
                              exact Transfer.doneClose _ _ q21); intro capture); positivity
  have : 1 ≺ₐ[z.G.v] z.Gbig := z.g_large
  have : z.Gbig ^ 64 ≤ z.M := by (suffices q0 : ∀ (F : Frame), HPow.hPow (α := ℝ) (Nat.cast F.s.G) (OfNat.ofNat (nat_lit 64)) ≤ Nat.cast F.s.M from (by
                                     set_option backward.isDefEq.respectTransparency false in
                                     have q6 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 64 (Gbig z)
                                     have q14 := fun (q7 : ShelfModel.Stage) => have q12 := (fun (q8 : ShelfModel.Sample → Frame) (q9 : Rep q7 z.f q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q8
                                       (@Transfer.Prog.models_empty q7) q9 :); have q11 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast ρ.2.s.G) _ (fixed ℝ) _ q10 (@Transfer.tr_std q7 Type ℝ) :); (Transfer.doneBase q7 _ q11 :) :);
                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 (Type 2) Frame) q12 :)
                                     have q28 := fun (q21 : ShelfModel.Stage) => have q26 := (fun (q22 : ShelfModel.Sample → Frame) (q23 : Rep q21 z.f q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                       (fixed Frame) _ z.f _ q22 (@Transfer.Prog.models_empty q21) q23 :); have q25 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast ρ.2.s.M) _ (fixed ℝ) _ q24 (@Transfer.tr_std q21 Type ℝ) :);
                                       (Transfer.doneBase q21 _ q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 (Type 2) Frame) q26 :)
                                     have q39 := fun (q1 : ShelfModel.Stage) => have q37 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q35 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2
                                       (q4.run i)) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                                       have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q14) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Gbig z) _ (fun i => Nat.cast (q2 (q4.run i)).s.G)
                                       (@Transfer.Prog.models_empty q4.stage) q16 :); have q18 := (@Transfer.Prog.models_empty q4.stage :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q17 :); have q20 := (Transfer.Prog.models_push _
                                       (fun ρ => ℝ) (fixed ℝ) _ (Gbig z ^ 64 :) _ ((fun i => Nat.cast (q2 (q4.run i)).s.G ^ 64 : (ShelfModel.Sample → ℝ)) :) q18 q19 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _
                                       (Transfer.doneClose _ _ q28) _ q15 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (M z) _ (fun i => Nat.cast (q2 (q4.run i)).s.M) q20 q29 :);
                                       have q31 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q30 :); have q33 := (fun (q32 : ShelfModel.Sample) => q0 (q2 (q4.run q32)) :); (Transfer.doneBase q4.stage _
                                       (Transfer.finish _ _ q31 q33) :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q37 :)
                                     exact Transfer.doneClose _ _ q39); intro F); exact F.s.G_le
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   have q6 := fun (q2 : Tropic.Good q4 false false (Tropic.Step.one q4)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
   let q7 := Gbig z ^ 64
   have q8 := Tropic.spot_intro q4 ({ base := 257, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Gbig z) fun h => q7)) (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4 (Gbig z) (M z))
     (Tropic.fork q4 4 (fun h => M z) fun h => Tropic.Op.sub q4 q7 (M z))) }) 0 (Tropic.Step.one q4) 257 rfl rfl
   have q9 := Tropic.Mag.ofUnit _ _ (Scale.v z.G) _ (Tropic.Mag.ofOne _ _ _ q8)
   have q10 := Tropic.Mag.strong _ _ (Scale.v z.G) _ _ _ q8 _ _ (@Tropic.spot_intro q4 _ 1 _ 257 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) qi2) q6
   have q11 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q9 63) _ (Tropic.Mag.times _ _ _ _ q10 62)
   have q12 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v z.G) (Gbig z) (Tropic.Step.one q4)) (@Iff.refl _) qi2
   have q13 := Tropic.spot_intro q4 ({ base := 257, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Gbig z) fun h => q7)) (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4 (Gbig z) (M z))
     (Tropic.fork q4 4 (fun h => M z) fun h => Tropic.Op.sub q4 q7 (M z))) }) 1 (Gbig z) 257 rfl rfl
   have q14 := Tropic.spot_intro q4 ({ base := 257, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Gbig z) fun h => q7)) (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4 (Gbig z) (M z))
     (Tropic.fork q4 4 (fun h => M z) fun h => Tropic.Op.sub q4 q7 (M z))) }) 2 q7 257 rfl rfl
   have q15 := Tropic.Mag.ofPow _ _ _ _ q13 _ _ q14 _ (@Eq.refl (Obj.El (fixed ℝ)) q7) (Tropic.Step.cmp_z _ _ _ _ q12)
   have q16 := Tropic.Mag.ofUnit _ _ (Scale.v z.G) _ (Tropic.Mag.negUnit _ _ _ q15)
   have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 3 _ 257 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 4 _ 257 rfl rfl) _ _ q13 (@Tropic.Op.subRow q4 _ _))) _
     (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 5 _ 257 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 4 _ 257 rfl rfl) q7 _ q14 (@Tropic.Op.subRow q4 q7 _))
   have q23 := Tropic.spot_intro q4 ({ base := 257, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Gbig z) fun h => q7)) (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4 (Gbig z) (M z))
     (Tropic.fork q4 4 (fun h => M z) fun h => Tropic.Op.sub q4 q7 (M z))) }) 3 (Tropic.Op.sub q4 (Gbig z) (M z)) 257 rfl rfl
   have q25 := Tropic.spot_intro q4 ({ base := 257, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Gbig z) fun h => q7)) (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4 (Gbig z) (M z))
     (Tropic.fork q4 4 (fun h => M z) fun h => Tropic.Op.sub q4 q7 (M z))) }) 5 (Tropic.Op.sub q4 q7 (M z)) 257 rfl rfl
   have q26 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q7 (M z))) (Tropic.Op.leSub q4 q7 (M z)) this
   have q30 := fun (q28 : Tropic.Good q4 true true q7) => Tropic.Step.cmp_z _ _ _ _ q12 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 _ q7 63 (@Eq.refl (Obj.El (fixed ℝ)) q7)) (@Tropic.Step.sign_zero q4 q7 (@Tropic.Step.pow_even q4 _ q7 32
     (@Eq.refl (Obj.El (fixed ℝ)) q7)) q28))
   have q35 := fun (q33 : Tropic.Good q4 false false q7) => Tropic.Step.cmp_z _ _ _ _ q12 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 _ q7 63 (@Eq.refl (Obj.El (fixed ℝ)) q7)) q33)
   have q38 := Tropic.checked q4 ({ base := 257, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Gbig z) fun h => q7)) (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4 (Gbig z) (M z))
     (Tropic.fork q4 4 (fun h => M z) fun h => Tropic.Op.sub q4 q7 (M z))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 257 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 257 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 257 0)) 63) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 257 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 257 0)))) 62)) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 257 1)) 64) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 257 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 257 1)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 257 2))))))) 257 rfl rfl
   have q40 := fun (q1 : ¬(0 ≤ Gbig z ∧ Much (Scale.v z.G) 1 (Gbig z) ∧ Gbig z ≤ M z)) => have q22 := (fun (q20 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (Gbig z) (M z))) => have q21 := (And.intro qi2 (@Iff.mpr _ _
     (@Tropic.Op.leSub q4 _ _) (@Tropic.Step.sign_cover q4 _ q20)) :); (q1 (And.intro qi1 q21) :) :); have q24 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q23 (Classical.byContradiction q22) :); have q27 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 257 3)) q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 257 5))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q25 q26) :); have q32 := (fun (q17 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q7 (Gbig z)) =>
     have q19 := (Tropic.Lin.plus q4 ({ base := 257, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Gbig z) fun h => q7)) (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4 (Gbig z) (M z))
     (Tropic.fork q4 4 (fun h => M z) fun h => Tropic.Op.sub q4 q7 (M z))) }) true q7 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 257 3)) (Tropic.Pack.spot (Nat.pow 257 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 257 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 257 5)) (Tropic.Pack.spot (Nat.pow 257 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 257 2)))))
     (Tropic.Lin.ofZero _ _ true q7 _ q18) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 257 1))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q13 q17) :); (Tropic.Lin.finish q4
     ({ base := 257, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Gbig z) fun h => q7)) (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4 (Gbig z) (M z)) (Tropic.fork q4 4 (fun h => M z)
     fun h => Tropic.Op.sub q4 q7 (M z))) }) true q7 true (Tropic.Pack.spot (Nat.pow 257 2)) q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 257 3))
     (Tropic.Pack.spot (Nat.pow 257 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 257 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 257 5)) (Tropic.Pack.spot (Nat.pow 257 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 257 2))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 257 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 257 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 257 5))))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q27) 0
     (@Tropic.checked q4 _ _ 257 rfl rfl) q30 :) :); have q36 := (Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ q13 (Classical.byContradiction q32) q35 (Tropic.Mag.twoMark q4 (Scale.v z.G)) :); have q37 := (Tropic.Mag.plus _ _ _ _ q11 _
     (Tropic.Mag.plus _ _ _ _ q16 _ q36) :); have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _ q13 q12 q6 _ q37 q38 :); (Tropic.Mag.finish _ _ q39 :)
   exact Classical.byContradiction q40)

theorem d_size :
    1 ≤ z.B ∧ 0 ≤ z.D ∧ z.D ≤ z.B ∧ z.B ≤ z.l := by
  (suffices q0 : ∀ (F : Frame), 1 ≤ F.s.B ∧ 0 ≤ F.depth ∧ F.depth ≤ F.s.B ∧ F.s.B ≤ Nat.cast F.s.l from (by
      set_option backward.isDefEq.respectTransparency false in
      have q14 := fun (q7 : ShelfModel.Stage) => have q12 := (fun (q8 : ShelfModel.Sample → Frame) (q9 : Rep q7 z.f q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q8
        (@Transfer.Prog.models_empty q7) q9 :); have q11 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.s.B) _ (fixed ℝ) _ q10 (@Transfer.tr_std q7 Type ℝ) :); (Transfer.doneBase q7 _ q11 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 (Type 2) Frame) q12 :)
      have q27 := fun (q20 : ShelfModel.Stage) => have q25 := (fun (q21 : ShelfModel.Sample → Frame) (q22 : Rep q20 z.f q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q21
        (@Transfer.Prog.models_empty q20) q22 :); have q24 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.depth) _ (fixed ℝ) _ q23 (@Transfer.tr_std q20 Type ℝ) :); (Transfer.doneBase q20 _ q24 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 (Type 2) Frame) q25 :)
      have q38 := fun (q31 : ShelfModel.Stage) => have q36 := (fun (q32 : ShelfModel.Sample → Frame) (q33 : Rep q31 z.f q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q32
        (@Transfer.Prog.models_empty q31) q33 :); have q35 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast ρ.2.s.l) _ (fixed ℝ) _ q34 (@Transfer.tr_std q31 Type ℝ) :); (Transfer.doneBase q31 _ q35 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 (Type 2) Frame) q36 :)
      have q54 := fun (q1 : ShelfModel.Stage) => have q52 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q50 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
        have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage ℝ 1) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Frame)
        (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q14) _ q15 :);
        have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (B z) _ (fun i => (q2 (q4.run i)).s.B) q6 q16 :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q17 :); have q19 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage ℝ 0) :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q27) _ q15 :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (D z) _ (fun i => (q2 (q4.run i)).depth) q19 q28 :); have q30 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q29 :);
        have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ q15 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (B z) _ (fun i => (q2 (q4.run i)).s.B)
        (@Transfer.Prog.models_empty q4.stage) q16 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (l z) _ (fun i => Nat.cast (q2 (q4.run i)).s.l) q40 q39 :); have q42 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (D z) _ (fun i => (q2 (q4.run i)).depth) (@Transfer.Prog.models_empty q4.stage) q28 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ (B z) _ (fun i => (q2 (q4.run i)).s.B) q43 q16 :); have q45 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q44 :); have q46 := (Transfer.tr_and _ _ _ _ q30 (Transfer.tr_and _ _ _ _ q45 q42) :);
        have q48 := (fun (q47 : ShelfModel.Sample) => q0 (q2 (q4.run q47)) :); have q49 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q18 q46) q48 :); (Transfer.doneBase q4.stage _ q49 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q52 :)
      exact Transfer.doneClose _ _ q54); intro F); exact ⟨F.s.B_ge,F.depth_nn,F.depth_le,F.s.B_le⟩

theorem d_eq : z.d = z.l⁻¹ := by (suffices q0 : ∀ (capture : Frame), Inv.Scale.disc capture.s = (Nat.cast capture.s.l)⁻¹ from (by
                                     set_option backward.isDefEq.respectTransparency false in
                                     have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → Frame) (q6 : Rep q4 z.f q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q5
                                       (@Transfer.Prog.models_empty q4) q6 :); have q8 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Inv.Scale.disc ρ.2.s) _ (fixed ℝ) _ q7 (@Transfer.tr_std q4 Type ℝ) :); (Transfer.doneBase q4 _ q8 :) :);
                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 (Type 2) Frame) q9 :)
                                     have q21 := fun (q14 : ShelfModel.Stage) => have q19 := (fun (q15 : ShelfModel.Sample → Frame) (q16 : Rep q14 z.f q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                       (fixed Frame) _ z.f _ q15 (@Transfer.Prog.models_empty q14) q16 :); have q18 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast ρ.2.s.l) _ (fixed ℝ) _ q17 (@Transfer.tr_std q14 Type ℝ) :);
                                       (Transfer.doneBase q14 _ q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 (Type 2) Frame) q19 :)
                                     have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q2
                                       (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q12 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _
                                       (Transfer.doneClose _ _ q21) _ q12 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (l z) _ (fun i => Nat.cast (q2 i).s.l) (@Transfer.Prog.models_empty q1) q22 :);
                                       have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv (l z)) _ q23 :); have q26 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (d z) _ _ _ q13 q24) (fun
                                       (q25 : ShelfModel.Sample) => q0 (q2 q25)) :); (Transfer.doneBase q1 _ q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q27 :)
                                     exact Transfer.doneClose _ _ q29); intro capture); rfl
