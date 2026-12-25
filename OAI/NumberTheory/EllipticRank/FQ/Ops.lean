-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.FQ.Carrier

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.FQ
open Gems OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
set_option synthInstance.maxSize 4096

namespace Input
open Classical

/-- Rebox dynamically. -/
def want (A : Type) [Zero A] {B : Type} (x : B) : A :=
  if h : B = A then cast h x else 0

@[simp] theorem want_self (A : Type) [Zero A] (x : A) : want A x = x := by simp [want]

variable (z : Input) {I : NSA.Obj.{0}}

/-- Projections. -/
def eval (w : I → z.Reg) (i : I) : z.Map (z.many w) (w i) :=
  Transfer.Prog.read ((ρ : (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Type) × ((delta% ρ.2) → Shape (delta% (delta% (delta% (delta% ρ.1).1).1).2).g)) × (delta% (delta% ρ.1).2))
    (fun ρ => Shape.Hom (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (fun ρ => want (Shape.Hom (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)
    (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (LinearMap.proj (delta% ρ.2))) (Transfer.Prog.push ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Type) × ((delta% ρ.2) → Shape
    (delta% (delta% (delta% (delta% ρ.1).1).1).2).g)) (fun ρ => (delta% (delta% ρ.1).2)) I (Transfer.Prog.push ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Type) (fun ρ =>
    (delta% ρ.2) → Shape (delta% (delta% (delta% (delta% ρ.1).1).1).2).g) (Arr I (shapes z)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) (fun ρ => Type)
    (GermKit.U.standard Type) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Shape (delta% (delta% ρ.1).2).g) (shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g)
    (shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% (many z w).1)) (delta% (w i).1)) I) (opack fun i => (w i).val)) i) (Map z (many z w) (w i)) ((by
      (set_option backward.isDefEq.respectTransparency false in
       let q7 := shapes z
       have q46 := fun (q1 : ShelfModel.Stage) => have q44 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q42 := (fun (q4 : ShelfModel.Sample → Frame) (q5 : Rep q1 z.f q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q4
         (@Transfer.Prog.models_empty q1) q5 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q7 _ (fun i => Shape
         (q4 i).g) q6 q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q41 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → q2 (q12.run i) → Shape (q4 (q12.run i)).g) (q14 : Rep q12.stage
         (opack fun i => (w i).val) q13) => have q39 := (fun (q15 : Reidx q12.stage) (q16 : (i : ShelfModel.Sample) → q2 (q12.run (q15.run i))) (q17 : Rep q15.stage i q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Frame)
         (fixed Frame) _ z.f _ (fun i => q4 (q12.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q5 q12) q15) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q18 :); have q38 := (fun
         (q20 : Reidx q15.stage) (q21 : (i : ShelfModel.Sample) → Shape (q4 (q12.run (q15.run (q20.run i)))).g) (q22 : Rep q20.stage (many z w).val q21) => have q36 := (fun (q23 : Reidx q20.stage) (q24 : (i : ShelfModel.Sample) → Shape (q4
         (q12.run (q15.run (q20.run (q23.run i))))).g) (q25 : Rep q23.stage (w i).val q24) => have q26 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q12) q15) q20) q23 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Frame)
         (fixed Frame) _ z.f _ (fun i => q4 (q12.run (q15.run (q20.run (q23.run i))))) (@Transfer.Prog.models_empty q23.stage) q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ ((many z w).val) _ (fun i => q21
         (q23.run i)) q27 (Rep.reidx q22 q23) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ ((w i).val) _ q24 q28 q25 :); have q30 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q15) q20) q23 :);
         have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q12.run (q15.run (q20.run (q23.run i))))) q29 q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ =>
         ρ.2 → Shape ρ.1.1.1.2.g) (Arr I q7) _ (opack fun i => (w i).val) _ (fun i => q13 (q15.run (q20.run (q23.run i)))) q31 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q13 q14 q15) q20) q23) :);
         have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ (fun i => q16 (q20.run (q23.run i))) q32 (Rep.reidx (Rep.reidx q17 q20) q23) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q29 :);
         have q35 := (@Transfer.Prog.fits q23.stage ((ρ : (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Type) × (ρ.2 → Shape ρ.1.1.1.2.g)) × ρ.1.2) (fun ρ => Shape.Hom ρ.1.1.1.1.2 ρ.1.1.1.2) (fun
         (ρ : (ρ : (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) × Type) × (ρ.2 → Shape (Frame.toPalette ρ.1.1.1.2).g)) × ρ.1.2) => want (Shape.Hom
         (g := (Frame.toPalette ρ.1.1.1.1.1.2).g) ρ.1.1.1.1.2 ρ.1.1.1.2) (B := LinearMap (R := Grid.𝕜 (Frame.toPalette ρ.1.1.1.1.1.2).g) (RingHom.id (Grid.𝕜 (Frame.toPalette ρ.1.1.1.1.1.2).g)) ((i : ρ.1.1.2) → Shape.Sig
         (g := (Frame.toPalette ρ.1.1.1.1.1.2).g) (ρ.1.2 i)) (Shape.Sig (g := (Frame.toPalette ρ.1.1.1.1.1.2).g) (ρ.1.2 ρ.2))) (LinearMap.proj (φ := fun (j : ρ.1.1.2) => Shape.Sig (g := (Frame.toPalette ρ.1.1.1.1.1.2).g) (ρ.1.2 j)) ρ.2))
         (Transfer.Prog.push ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Type) × (ρ.2 → Shape ρ.1.1.1.2.g)) (fun ρ => ρ.1.2) I (Transfer.Prog.push
         ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Type) (fun ρ => ρ.2 → Shape ρ.1.1.1.2.g) (Arr I q7) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Type)
         (GermKit.U.standard Type) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ =>
         Frame) (fixed Frame) Transfer.Prog.empty z.f) (many z w).val) (w i).val) I) (opack fun i => (w i).val)) i) (Map z (many z w) (w i)) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q4 (q12.run (q15.run (q20.run (q23.run i))))⟩, q21
         (q23.run i)⟩, q24 i⟩, q2 (q12.run (q15.run (q20.run (q23.run i))))⟩, q13 (q15.run (q20.run (q23.run i)))⟩, q16 (q20.run (q23.run i))⟩) q33 q34 :); (Transfer.doneBase q23.stage _ q35 :) :); (Transfer.discharge _ _ q7 _ _
         (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx q5 q12) q15) q20))) q36 :) :);
         (Transfer.discharge _ _ q7 _ _ q19 q38 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q12) q39 :) :); (Transfer.discharge _ _ (Arr I q7) _ _ q11 q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
         (Type 2) Frame) q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q44 :)
       exact Transfer.doneClose _ _ q46)) : @Transfer.Prog.Fits ((ρ : (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Type) × ((delta% ρ.2) → Shape (delta% (delta% (delta% (delta% ρ.1).1).1).2).g)) × (delta% (delta% ρ.1).2)) (fun ρ => Shape.Hom (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (fun (ρ : (ρ : (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Type) × ((delta% ρ.2) → Shape (delta% (delta% (delta% (delta% ρ.1).1).1).2).g)) × (delta% (delta% ρ.1).2)) => @want (Shape.Hom (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2)) _ (@LinearMap (Grid.𝕜 (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2).g) (Grid.𝕜 (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2).g) _ _ (@RingHom.id (Grid.𝕜 (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2).g) (@Semiring.toNonAssocSemiring (Grid.𝕜 (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2).g) _)) ((i : (delta% (delta% (delta% ρ.1).1).2)) → ((delta% (delta% ρ.1).2) i).Sig) (((delta% (delta% ρ.1).2) (delta% ρ.2)).Sig) _ _ _ _) (LinearMap.proj (delta% ρ.2))) (Transfer.Prog.push ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Type) × ((delta% ρ.2) → Shape (delta% (delta% (delta% (delta% ρ.1).1).1).2).g)) (fun ρ => (delta% (delta% ρ.1).2)) I (Transfer.Prog.push ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Type) (fun ρ => (delta% ρ.2) → Shape (delta% (delta% (delta% (delta% ρ.1).1).1).2).g) (Arr I (shapes z)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Shape (delta% (delta% ρ.1).2).g) (shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% (many z w).1)) (delta% (w i).1)) I) (opack fun i => (w i).val)) i) (Map z (many z w) (w i)))

def single (w : I → z.Reg) (i : I) : z.Map (w i) (z.many w) :=
  Transfer.Prog.read ((ρ : (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Type) × ((delta% ρ.2) → Shape (delta% (delta% (delta% (delta% ρ.1).1).1).2).g)) × (delta% (delta% ρ.1).2))
    (fun ρ => Shape.Hom (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (fun ρ => want (Shape.Hom (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)
    (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (LinearMap.single (Grid.𝕜 (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2).g) (fun j => ((delta% (delta% ρ.1).2) j).Sig) (delta% ρ.2))) (Transfer.Prog.push
    ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Type) × ((delta% ρ.2) → Shape (delta% (delta% (delta% (delta% ρ.1).1).1).2).g)) (fun ρ => (delta% (delta% ρ.1).2)) I
    (Transfer.Prog.push ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Type) (fun ρ => (delta% ρ.2) → Shape (delta% (delta% (delta% (delta% ρ.1).1).1).2).g) (Arr I (shapes z))
    (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g)
    (fun ρ => Shape (delta% (delta% ρ.1).2).g) (shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty
    (delta% z.2)) (delta% (w i).1)) (delta% (many z w).1)) I) (opack fun i => (w i).val)) i) (Map z (w i) (many z w)) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q7 := shapes z
       have q46 := fun (q1 : ShelfModel.Stage) => have q44 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q42 := (fun (q4 : ShelfModel.Sample → Frame) (q5 : Rep q1 z.f q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q4
         (@Transfer.Prog.models_empty q1) q5 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q7 _ (fun i => Shape
         (q4 i).g) q6 q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q41 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → q2 (q12.run i) → Shape (q4 (q12.run i)).g) (q14 : Rep q12.stage
         (opack fun i => (w i).val) q13) => have q39 := (fun (q15 : Reidx q12.stage) (q16 : (i : ShelfModel.Sample) → q2 (q12.run (q15.run i))) (q17 : Rep q15.stage i q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Frame)
         (fixed Frame) _ z.f _ (fun i => q4 (q12.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q5 q12) q15) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q18 :); have q38 := (fun
         (q20 : Reidx q15.stage) (q21 : (i : ShelfModel.Sample) → Shape (q4 (q12.run (q15.run (q20.run i)))).g) (q22 : Rep q20.stage (w i).val q21) => have q36 := (fun (q23 : Reidx q20.stage) (q24 : (i : ShelfModel.Sample) → Shape (q4
         (q12.run (q15.run (q20.run (q23.run i))))).g) (q25 : Rep q23.stage (many z w).val q24) => have q26 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q12) q15) q20) q23 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Frame)
         (fixed Frame) _ z.f _ (fun i => q4 (q12.run (q15.run (q20.run (q23.run i))))) (@Transfer.Prog.models_empty q23.stage) q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ ((w i).val) _ (fun i => q21
         (q23.run i)) q27 (Rep.reidx q22 q23) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ ((many z w).val) _ q24 q28 q25 :); have q30 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q15) q20) q23 :);
         have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q12.run (q15.run (q20.run (q23.run i))))) q29 q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ =>
         ρ.2 → Shape ρ.1.1.1.2.g) (Arr I q7) _ (opack fun i => (w i).val) _ (fun i => q13 (q15.run (q20.run (q23.run i)))) q31 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q13 q14 q15) q20) q23) :);
         have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ (fun i => q16 (q20.run (q23.run i))) q32 (Rep.reidx (Rep.reidx q17 q20) q23) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q29 :);
         have q35 := (@Transfer.Prog.fits q23.stage ((ρ : (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Type) × (ρ.2 → Shape ρ.1.1.1.2.g)) × ρ.1.2) (fun ρ => Shape.Hom ρ.1.1.1.1.2 ρ.1.1.1.2) (fun ρ => want
         (Shape.Hom ρ.1.1.1.1.2 ρ.1.1.1.2) (LinearMap.single (Grid.𝕜 ρ.1.1.1.1.1.2.g) (fun j => (ρ.1.2 j).Sig) ρ.2)) (Transfer.Prog.push
         ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Type) × (ρ.2 → Shape ρ.1.1.1.2.g)) (fun ρ => ρ.1.2) I (Transfer.Prog.push
         ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Type) (fun ρ => ρ.2 → Shape ρ.1.1.1.2.g) (Arr I q7) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Type)
         (GermKit.U.standard Type) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ =>
         Frame) (fixed Frame) Transfer.Prog.empty z.f) (w i).val) (many z w).val) I) (opack fun i => (w i).val)) i) (Map z (w i) (many z w)) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q4 (q12.run (q15.run (q20.run (q23.run i))))⟩, q21
         (q23.run i)⟩, q24 i⟩, q2 (q12.run (q15.run (q20.run (q23.run i))))⟩, q13 (q15.run (q20.run (q23.run i)))⟩, q16 (q20.run (q23.run i))⟩) q33 q34 :); (Transfer.doneBase q23.stage _ q35 :) :); (Transfer.discharge _ _ q7 _ _
         (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx q5 q12) q15) q20))) q36 :) :);
         (Transfer.discharge _ _ q7 _ _ q19 q38 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q12) q39 :) :); (Transfer.discharge _ _ (Arr I q7) _ _ q11 q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
         (Type 2) Frame) q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q44 :)
       exact Transfer.doneClose _ _ q46))

def tuple {a : z.Reg} {w : I → z.Reg} (f : ∀ i, z.Map a (w i)) :
    z.Map a (z.many w) :=
  Transfer.Prog.read ((ρ : (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Type) × ((delta% ρ.2) → Shape
    (delta% (delta% (delta% (delta% ρ.1).1).1).2).g)) × ((delta% (delta% ρ.1).2) → GermKit.D)) (fun ρ => Shape.Hom (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (fun ρ => want
    (Shape.Hom (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (LinearMap.pi fun i => want (Shape.Hom (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)
    ((delta% (delta% ρ.1).2) i)) ((delta% ρ.2) i).val)) (Transfer.Prog.push ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Type) × ((delta% ρ.2) → Shape
    (delta% (delta% (delta% (delta% ρ.1).1).1).2).g)) (fun ρ => (delta% (delta% ρ.1).2) → GermKit.D) (Arr I Dyn) (Transfer.Prog.push ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Type)
    (fun ρ => (delta% ρ.2) → Shape (delta% (delta% (delta% (delta% ρ.1).1).1).2).g) (Arr I (shapes z)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) (fun ρ => Type)
    (GermKit.U.standard Type) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Shape (delta% (delta% ρ.1).2).g) (shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g)
    (shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) (delta% (many z w).1)) I) (opack fun i => (w i).val)) (opack fun i => ibox (f i))) (Map z a (many z w)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q49 := fun (q1 : ShelfModel.Stage) => have q47 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q45 := (fun (q4 : ShelfModel.Sample → Frame) (q5 : Rep q1 z.f q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q4
         (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (shapes z) _ (fun i =>
         Shape (q4 i).g) q6 q8 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q43 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → q2 (q11.run i) → Shape (q4 (q11.run i)).g)
         (q13 : Rep q11.stage (opack fun i => (w i).val) q12) => have q41 := (fun (q14 : Reidx q11.stage) (q15 : (i : ShelfModel.Sample) → Shape (q4 (q11.run (q14.run i))).g) (q16 : Rep q14.stage a.val q15) =>
         have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q11.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q3 q11) q14) :);
         have q18 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ Dyn _ (fun i => GermKit.D) q17 (@Transfer.tr_std q14.stage (Type 1) GermKit.D) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ =>
         ρ.1.2 → ρ.2) _ _ q18 :); have q40 := (fun (q20 : Reidx q14.stage) (q21 : (i : ShelfModel.Sample) → q2 (q11.run (q14.run (q20.run i))) → GermKit.D) (q22 : Rep q20.stage (opack fun i => ibox (f i)) q21) =>
         have q23 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q4 (q11.run (q14.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx (Rep.reidx q5 q11) q14) q20) :);
         have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q23 :); have q39 := (fun (q25 : Reidx q20.stage) (q26 : (i : ShelfModel.Sample) → Shape (q4 (q11.run (q14.run (q20.run (q25.run i))))).g) (q27 : Rep q25.stage
         (many z w).val q26) => have q28 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q11) q14) q20) q25 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q4 (q11.run (q14.run (q20.run
         (q25.run i))))) (@Transfer.Prog.models_empty q25.stage) q28 :); have q30 := (Rep.reidx (@Rep.reidx _ _ _ a.val q15 q16 q20) q25 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ (fun i => q15
         (q20.run (q25.run i))) q29 q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) (shapes z) _ ((many z w).val) _ q26 q31 q27 :); have q33 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q14) q20) q25 :);
         have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q11.run (q14.run (q20.run (q25.run i))))) q32 q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ =>
         ρ.2 → Shape ρ.1.1.1.2.g) (Arr I (shapes z)) _ (opack fun i => (w i).val) _ (fun i => q12 (q14.run (q20.run (q25.run i)))) q34 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q12 q13 q14) q20) q25) :);
         have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → GermKit.D) (Arr I Dyn) _ (opack fun i => ibox (f i)) _ (fun i => q21 (q25.run i)) q35 (@Rep.reidx _ _ _ _ q21 q22 q25) :); have q37 := (Transfer.Prog.rep_readType _
         (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q32 :); have q38 := (@Transfer.Prog.fits q25.stage (@Sigma.{2, 1} (@Sigma.{2, 1} (@Sigma.{2, 1} (@Sigma.{2, 1} (@Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun
         (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape (Inv.Palette.g (Frame.toPalette ρ.2))) fun (ρ : @Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma.{0, 2} PUnit.{1} fun
         (ρ : PUnit.{1}) => Frame) => Shape (Inv.Palette.g (Frame.toPalette ρ.2))) => Shape (Inv.Palette.g (Frame.toPalette ρ.1.2))) fun (ρ : @Sigma.{2, 1} (@Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun
         (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape (Inv.Palette.g (Frame.toPalette ρ.2))) fun (ρ : @Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma.{0, 2} PUnit.{1} fun
         (ρ : PUnit.{1}) => Frame) => Shape (Inv.Palette.g (Frame.toPalette ρ.2))) => Shape (Inv.Palette.g (Frame.toPalette ρ.1.2))) => Type) fun (ρ : @Sigma.{2, 1} (@Sigma.{2, 1} (@Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun
         (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape (Inv.Palette.g (Frame.toPalette ρ.2))) fun (ρ : @Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun
         (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape (Inv.Palette.g (Frame.toPalette ρ.2))) => Shape (Inv.Palette.g (Frame.toPalette ρ.1.2))) fun (ρ : @Sigma.{2, 1} (@Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun
         (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape (Inv.Palette.g (Frame.toPalette ρ.2))) fun (ρ : @Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun
         (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape (Inv.Palette.g (Frame.toPalette ρ.2))) => Shape (Inv.Palette.g (Frame.toPalette ρ.1.2))) => Type) => ρ.2 → Shape (Inv.Palette.g (Frame.toPalette ρ.1.1.1.2))) fun
         (ρ : @Sigma.{2, 1} (@Sigma.{2, 1} (@Sigma.{2, 1} (@Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape (Inv.Palette.g (Frame.toPalette ρ.2)))
         fun (ρ : @Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape (Inv.Palette.g (Frame.toPalette ρ.2))) => Shape (Inv.Palette.g
         (Frame.toPalette ρ.1.2))) fun (ρ : @Sigma.{2, 1} (@Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape (Inv.Palette.g (Frame.toPalette ρ.2)))
         fun (ρ : @Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape (Inv.Palette.g (Frame.toPalette ρ.2))) => Shape (Inv.Palette.g
         (Frame.toPalette ρ.1.2))) => Type) fun (ρ : @Sigma.{2, 1} (@Sigma.{2, 1} (@Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape (Inv.Palette.g
         (Frame.toPalette ρ.2))) fun (ρ : @Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape (Inv.Palette.g (Frame.toPalette ρ.2))) => Shape
         (Inv.Palette.g (Frame.toPalette ρ.1.2))) fun (ρ : @Sigma.{2, 1} (@Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape (Inv.Palette.g
         (Frame.toPalette ρ.2))) fun (ρ : @Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape (Inv.Palette.g (Frame.toPalette ρ.2))) => Shape
         (Inv.Palette.g (Frame.toPalette ρ.1.2))) => Type) => ρ.2 → Shape (Inv.Palette.g (Frame.toPalette ρ.1.1.1.2))) => ρ.1.2 → GermKit.D.{0}) (fun ρ => Shape.Hom ρ.1.1.1.1.2 ρ.1.1.1.2) (fun ρ => want (Shape.Hom ρ.1.1.1.1.2 ρ.1.1.1.2)
         (LinearMap.pi fun i => want (Shape.Hom ρ.1.1.1.1.2 (ρ.1.2 i)) (ρ.2 i).val)) (Transfer.Prog.push ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Type) × (ρ.2 → Shape ρ.1.1.1.2.g)) (fun ρ =>
         ρ.1.2 → GermKit.D) (Arr I Dyn) (Transfer.Prog.push ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Type) (fun ρ => ρ.2 → Shape ρ.1.1.1.2.g) (Arr I (shapes z)) (Transfer.Prog.push
         ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (shapes z) (Transfer.Prog.push
         ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) (many z w).val) I) (opack fun i => (w i).val)) (opack fun i => ibox (f i)))
         (Map z a (many z w)) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q4 (q11.run (q14.run (q20.run (q25.run i))))⟩, q15 (q20.run (q25.run i))⟩, q26 i⟩, q2 (q11.run (q14.run (q20.run (q25.run i))))⟩, q12 (q14.run (q20.run (q25.run i)))⟩, q21
         (q25.run i)⟩) q36 q37 :); (Transfer.doneBase q25.stage _ q38 :) :); (Transfer.discharge _ _ (shapes z) _ _ q24 q39 :) :); (Transfer.discharge _ _ (Arr I Dyn) _ _ q19 q40 :) :); (Transfer.discharge _ _ (shapes z) _ _
         (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q4 q5 q11))) q41 :) :); (Transfer.discharge _ _ (Arr I
         (shapes z)) _ _ q10 q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q47 :)
       exact Transfer.doneClose _ _ q49))

def diag (I : NSA.Obj.{0}) (a : z.Reg) : z.Map a (z.many fun _ : I => a) :=
  Transfer.Prog.read ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Type) (fun ρ => Shape.Hom (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)) (fun ρ => want (Shape.Hom
    (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)) (LinearMap.pi fun x => LinearMap.id)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) (fun ρ => Type)
    (GermKit.U.standard Type) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Shape (delta% (delta% ρ.1).2).g) (shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g)
    (shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) (delta% (many z fun x => a).1)) I) (Map z a (many z fun x => a)) ((by
      (set_option backward.isDefEq.respectTransparency false in
       have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q22 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
         (q6 : Rep q4.stage a.val q5) => have q20 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q4.stage I q7) => have q18 := (fun (q9 : Reidx q4.stage) (q10 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q9.run i))).g)
         (q11 : Rep q9.stage (many z fun (x : Obj.El I) => a).val q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx
         (Rep.reidx q3 q4) q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ (fun i => q5 (q9.run i)) q12 (@Rep.reidx _ _ _ a.val q5 q6 q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ =>
         Shape ρ.1.2.g) (shapes z) _ ((many z fun (x : Obj.El I) => a).val) _ q10 q13 q11 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q7 (q9.run i)) q14 (Rep.reidx q8 q9) :);
         have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q14 :); have q17 := (@Transfer.Prog.fits q9.stage ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Type) (fun ρ =>
         Shape.Hom ρ.1.1.2 ρ.1.2) (fun (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) × Type) => want (Shape.Hom (g := (Frame.toPalette ρ.1.1.1.2).g) ρ.1.1.2 ρ.1.2)
         (B := LinearMap (R := Grid.𝕜 (Frame.toPalette ρ.1.1.1.2).g) (RingHom.id (Grid.𝕜 (Frame.toPalette ρ.1.1.1.2).g)) (Shape.Sig (g := (Frame.toPalette ρ.1.1.1.2).g) ρ.1.1.2) (ρ.2 → Shape.Sig
         (g := (Frame.toPalette ρ.1.1.1.2).g) ρ.1.1.2)) (LinearMap.pi (φ := fun (x : ρ.2) => Shape.Sig (g := (Frame.toPalette ρ.1.1.1.2).g) ρ.1.1.2) fun (x : ρ.2) => LinearMap.id)) (Transfer.Prog.push
         ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) => Type) (GermKit.U.standard Type) (Transfer.Prog.push
         ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) => Shape ρ.1.2.g) (shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun (ρ : (_ : PUnit.{1}) × Frame) => Shape ρ.2.g)
         (shapes z) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) (many z fun (x : Obj.El I) => a).val) I) (Map z a (many z fun (x : Obj.El I) => a)) (fun i => ⟨⟨⟨⟨PUnit.unit, q2
         (q4.run (q9.run i))⟩, q5 (q9.run i)⟩, q10 i⟩, q7 (q9.run i)⟩) q15 q16 :); (Transfer.doneBase q9.stage _ q17 :) :); (Transfer.discharge _ _ (shapes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
         (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage (Type 1) Type) q20 :) :); (Transfer.discharge _ _ (shapes z) _ _
         (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q24 :)
       exact Transfer.doneClose _ _ q26)) : @Transfer.Prog.Fits ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Type) (fun ρ => Shape.Hom (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)) (fun (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Type) => @want (Shape.Hom (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)) _ (@LinearMap (Grid.𝕜 (delta% (delta% (delta% (delta% ρ.1).1).1).2).g) (Grid.𝕜 (delta% (delta% (delta% (delta% ρ.1).1).1).2).g) _ _ (@RingHom.id (Grid.𝕜 (delta% (delta% (delta% (delta% ρ.1).1).1).2).g) (@Semiring.toNonAssocSemiring (Grid.𝕜 (delta% (delta% (delta% (delta% ρ.1).1).1).2).g) _)) (delta% (delta% (delta% ρ.1).1).2).Sig ((delta% ρ.2) → (delta% (delta% (delta% ρ.1).1).2).Sig) _ _ _ (Pi.module (delta% ρ.2) (fun x => (delta% (delta% (delta% ρ.1).1).2).Sig) (Grid.𝕜 (delta% (delta% (delta% (delta% ρ.1).1).1).2).g))) (LinearMap.pi fun x => LinearMap.id)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) => Shape (delta% (delta% ρ.1).2).g) (shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun (ρ : (_ : PUnit.{1}) × Frame) => Shape (delta% ρ.2).g) (shapes z) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) (delta% (many z fun (x : Obj.El I) => a).1)) I) (Map z a (many z fun (x : Obj.El I) => a)))

def subtotal (a : z.Reg) (p : IPred I) :
    z.Map (z.many fun _ : I => a) a :=
  Transfer.Prog.read ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Type) × ((delta% ρ.2) → Prop)) (fun ρ => Shape.Hom (delta% (delta% (delta% (delta% ρ.1).1).1).2)
    (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => want (Shape.Hom (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2)) (∑ᶠ (i : (delta% (delta% ρ.1).2)), if (delta% ρ.2) i then LinearMap.proj i else 0))
    (Transfer.Prog.push ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Type) (fun ρ => (delta% ρ.2) → Prop) (IPred I) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape
    (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Shape (delta% (delta% ρ.1).2).g) (shapes z)
    (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% (many z fun x => a).1)) (delta% a.1)) I) p)
    (Map z (many z fun x => a) a) ((by
      (set_option backward.isDefEq.respectTransparency false in
       have q35 := fun (q1 : ShelfModel.Stage) => have q33 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q31 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
         (q6 : Rep q4.stage a.val q5) => have q29 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q4.stage I q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q7
         (@Transfer.Prog.models_empty q4.stage) q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q9 (@Transfer.tr_std q4.stage Type Prop) :);
         have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q28 := (fun (q12 : Reidx q4.stage) (q13 : (i : ShelfModel.Sample) → q7 (q12.run i) → Prop) (q14 : Rep q12.stage p q13) =>
         have q15 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q4) q12) :);
         have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q15 :); have q27 := (fun (q17 : Reidx q12.stage) (q18 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q12.run (q17.run i)))).g) (q19 : Rep q17.stage (many z fun
         (x : Obj.El I) => a).val q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q12.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx
         (Rep.reidx q3 q4) q12) q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ ((many z fun (x : Obj.El I) => a).val) _ q18 q20 q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g)
         (shapes z) _ a.val _ (fun i => q5 (q12.run (q17.run i))) q21 (Rep.reidx (@Rep.reidx _ _ _ a.val q5 q6 q12) q17) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q7 (q12.run
         (q17.run i))) q22 (Rep.reidx (Rep.reidx q8 q12) q17) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ p _ (fun i => q13 (q17.run i)) q23 (Rep.reidx q14 q17) :);
         have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q22 :); have q26 := (@Transfer.Prog.fits q17.stage ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Type) × (ρ.2 → Prop))
         (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (fun (ρ : (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) × Type) × (ρ.2 → Prop)) => want (Shape.Hom
         (g := (Frame.toPalette ρ.1.1.1.1.2).g) ρ.1.1.1.2 ρ.1.1.2) (B := LinearMap (R := Grid.𝕜 (Frame.toPalette ρ.1.1.1.1.2).g) (RingHom.id (Grid.𝕜 (Frame.toPalette ρ.1.1.1.1.2).g)) (ρ.1.2 → Shape.Sig
         (g := (Frame.toPalette ρ.1.1.1.1.2).g) ρ.1.1.2) (Shape.Sig (g := (Frame.toPalette ρ.1.1.1.1.2).g) ρ.1.1.2)) (∑ᶠ (i : ρ.1.2), if ρ.2 i then LinearMap.proj (φ := fun (x : ρ.1.2) => Shape.Sig
         (g := (Frame.toPalette ρ.1.1.1.1.2).g) ρ.1.1.2) i else OfNat.ofNat (nat_lit 0))) (Transfer.Prog.push ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Type) (fun
         (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Type) => ρ.2 → Prop) (IPred I) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun
         (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) =>
         Shape ρ.1.2.g) (shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun (ρ : (_ : PUnit.{1}) × Frame) => Shape ρ.2.g) (shapes z) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Frame)
         (fixed Frame) Transfer.Prog.empty z.f) (many z fun (x : Obj.El I) => a).val) a.val) I) p) (Map z (many z fun (x : Obj.El I) => a) a) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q12.run (q17.run i)))⟩, q18 i⟩, q5 (q12.run
         (q17.run i))⟩, q7 (q12.run (q17.run i))⟩, q13 (q17.run i)⟩) q24 q25 :); (Transfer.doneBase q17.stage _ q26 :) :); (Transfer.discharge _ _ (shapes z) _ _ q16 q27 :) :); (Transfer.discharge _ _ (IPred I) _ _ q11 q28 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage (Type 1) Type) q29 :) :); (Transfer.discharge _ _ (shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
         (@Transfer.Prog.models_empty q1) q3)) q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q33 :)
       exact Transfer.doneClose _ _ q35)) : @Transfer.Prog.Fits ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Type) × ((delta% ρ.2) → Prop)) (fun ρ => Shape.Hom (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2)) (fun (ρ : (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Type) × ((delta% ρ.2) → Prop)) => @want (Shape.Hom (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2)) _ (@LinearMap (Grid.𝕜 (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).g) (Grid.𝕜 (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).g) _ _ (@RingHom.id (Grid.𝕜 (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).g) (@Semiring.toNonAssocSemiring (Grid.𝕜 (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).g) _)) ((delta% (delta% ρ.1).2) → (delta% (delta% (delta% ρ.1).1).2).Sig) (delta% (delta% (delta% ρ.1).1).2).Sig _ _ (Pi.module (delta% (delta% ρ.1).2) (fun x => (delta% (delta% (delta% ρ.1).1).2).Sig) (Grid.𝕜 (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).g)) _) (∑ᶠ (i : (delta% (delta% ρ.1).2)), if (delta% ρ.2) i then LinearMap.proj i else 0)) (Transfer.Prog.push ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Type) (fun (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Type) => (delta% ρ.2) → Prop) (IPred I) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) => Shape (delta% (delta% ρ.1).2).g) (shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun (ρ : (_ : PUnit.{1}) × Frame) => Shape (delta% ρ.2).g) (shapes z) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% (many z fun (x : Obj.El I) => a).1)) (delta% a.1)) I) p) (Map z (many z fun (x : Obj.El I) => a) a))

theorem legal_eval : Legal (fun (I : NSA.Obj.{0}) [z.G.Small I] => @eval z I) := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Transfer.Prog.plot_read
                                                                                      ((ρ : (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Type) × (ρ.2 → Shape ρ.1.1.1.2.g)) × ρ.1.2) (fun ρ =>
                                                                                      Shape.Hom ρ.1.1.1.1.2 ρ.1.1.1.2) (fun ρ => want (Shape.Hom ρ.1.1.1.1.2 ρ.1.1.1.2) (LinearMap.proj ρ.2)) (Transfer.Prog.plot_push
  ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Type) × (ρ.2 → Shape ρ.1.1.1.2.g)) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Type)
  (fun ρ => ρ.2 → Shape ρ.1.1.1.2.g) (Transfer.Prog.plot_push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Type) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ =>
  Shape ρ.1.2.g) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) J_3) (plot_val (Plot.app (Plot.app (Plot.app
  (legal_many z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (plot_proof fun i => x_1 (ieval r_1
  (ieval r_2 i)))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (plot_val (Plot.app (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3)
  (plot_id J_3))) ‹Plot x_3›))) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (plot_opack (Plot.app
  (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (legal_auto (shapes z) J_3) (plot_fun fun J_4 r_3 x_4 a => plot_val (Plot.app
  (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) ‹Plot x_4›)))) ‹Plot x_3›)
theorem legal_single : Legal (fun (I : NSA.Obj.{0}) [z.G.Small I] => @single z I) := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Transfer.Prog.plot_read
                                                                                          ((ρ : (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Type) × (ρ.2 → Shape ρ.1.1.1.2.g)) × ρ.1.2) (fun ρ =>
                                                                                          Shape.Hom ρ.1.1.1.1.2 ρ.1.1.1.2) (fun ρ => want (Shape.Hom ρ.1.1.1.1.2 ρ.1.1.1.2) (LinearMap.single (Grid.𝕜 ρ.1.1.1.1.1.2.g) (fun j =>
                                                                                          (ρ.1.2 j).Sig) ρ.2)) (Transfer.Prog.plot_push
  ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Type) × (ρ.2 → Shape ρ.1.1.1.2.g)) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Type)
  (fun ρ => ρ.2 → Shape ρ.1.1.1.2.g) (Transfer.Prog.plot_push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Type) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ =>
  Shape ρ.1.2.g) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) J_3) (plot_val (Plot.app (Plot.app
  (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))) ‹Plot x_3›))) (plot_val (Plot.app (Plot.app (Plot.app (legal_many z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3)
  (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 i)))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3)
  (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (plot_opack (Plot.app (Plot.asLegal ‹Plot x› J_3)
  (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (legal_auto (shapes z) J_3) (plot_fun fun J_4 r_3 x_4 a => plot_val (Plot.app (Plot.app
  (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) ‹Plot x_4›)))) ‹Plot x_3›)
theorem legal_tuple : Legal (fun (I : NSA.Obj.{0}) [z.G.Small I] => @tuple z I) := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun
                                                                                        fun J_4 r_3 x_4 a => Transfer.Prog.plot_read
                                                                                        ((ρ : (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Type) × (ρ.2 → Shape ρ.1.1.1.2.g)) × (ρ.1.2 → GermKit.D)) (fun ρ =>
                                                                                        Shape.Hom ρ.1.1.1.1.2 ρ.1.1.1.2) (fun ρ => want (Shape.Hom ρ.1.1.1.1.2 ρ.1.1.1.2) (LinearMap.pi fun i => want (Shape.Hom ρ.1.1.1.1.2 (ρ.1.2 i))
                                                                                        (ρ.2 i).val)) (Transfer.Prog.plot_push
  ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Type) × (ρ.2 → Shape ρ.1.1.1.2.g)) (fun ρ => ρ.1.2 → GermKit.D) (Transfer.Prog.plot_push
  ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Type) (fun ρ => ρ.2 → Shape ρ.1.1.1.2.g) (Transfer.Prog.plot_push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Type)
  (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
  (fixed Frame) Transfer.Prog.empty z.2) J_4) (plot_val (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (plot_val (Plot.app (Plot.app (Plot.app
  (legal_many z J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (plot_proof
  fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app
  (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (plot_opack (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app
  (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (legal_auto (shapes z) J_4) (plot_fun fun J_5 r_4 x_5 a => plot_val (Plot.app (Plot.app
  (Plot.asLegal ‹Plot x_3› J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))) ‹Plot x_5›)))) (plot_opack (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app
  (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (legal_auto Dyn J_4) (plot_fun fun J_5 r_4 x_5 a => plot_ibox (Plot.app (Plot.app (Plot.asLegal ‹Plot x_4› J_5)
  (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))) ‹Plot x_5›))))
theorem legal_diag : Legal (fun (I : NSA.Obj.{0}) [z.G.Small I] => z.diag I) := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Transfer.Prog.plot_read
                                                                                     ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Type) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) (fun ρ => want
                                                                                     (Shape.Hom ρ.1.1.2 ρ.1.2) (LinearMap.pi fun x => LinearMap.id)) (Transfer.Prog.plot_push
  ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Type) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame)
  (fun ρ => Shape ρ.2.g) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) J_2) (plot_val ‹Plot x_2›)) (plot_val (Plot.app (Plot.app (Plot.app (legal_many z J_2) (Plot.app
  (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (plot_proof fun i => x_1 (ieval r_1 i))) (plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.asLegal ‹Plot x_2› J_3)
  (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))
theorem legal_subtotal : Legal (fun (I : NSA.Obj.{0}) [z.G.Small I] => @subtotal z I) := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a =>
                                                                                              Transfer.Prog.plot_read ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Type) × (ρ.2 → Prop)) (fun ρ =>
                                                                                              Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (fun ρ => want (Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (∑ᶠ (i : ρ.1.2), if ρ.2 i then LinearMap.proj i else 0))
                                                                                              (Transfer.Prog.plot_push ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Type) (fun ρ => ρ.2 → Prop)
  (Transfer.Prog.plot_push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Type) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (Transfer.Prog.plot_push
  ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) J_3) (plot_val (Plot.app (Plot.app (Plot.app (legal_many z J_3) (Plot.app
  (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 i)))) (plot_fun
  fun J_4 r_3 x_4 a => Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (plot_val (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app
  (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) ‹Plot x_3›)

set_option maxHeartbeats 4000000 in
abbrev knobs : HX.Knobs where
  Wire := z.Reg
  Arr a b := z.Map a b
  ar := z.G.Small
  prodCore := z.pair
  idCore A := (@Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) => @LinearMap (Grid.𝕜 (delta% (delta% ρ.1).2).g) (Grid.𝕜
    (delta% (delta% ρ.1).2).g) _ _ (@RingHom.id (Grid.𝕜 (delta% (delta% ρ.1).2).g) (@Semiring.toNonAssocSemiring (Grid.𝕜 (delta% (delta% ρ.1).2).g) _)) (delta% ρ.2).Sig (delta% ρ.2).Sig _ _ _ _) (fun ρ => LinearMap.id) (Transfer.Prog.push
    ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% A.1)) (Map z A A) (by
                  (set_option backward.isDefEq.respectTransparency false in
                   have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q12 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
                     (q6 : Rep q4.stage A.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                     have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ A.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) (shapes z) _ A.val _ q5 q8 q6 :);
                     have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q9 :); have q11 := (@Transfer.Prog.fits q4.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => ρ.2.Sig →ₗ[Grid.𝕜 ρ.1.2.g] ρ.2.Sig)
                     (fun ρ => LinearMap.id) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) A.val) (Map z A A) (fun i =>
                     ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) q8 q10 :); (Transfer.doneBase q4.stage _ q11 :) :); (Transfer.discharge _ _ (shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                     (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q14 :)
                   exact Transfer.doneClose _ _ q16)))
  compCore {A B D} g f := (@Transfer.Prog.read ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Shape (delta% (delta% (delta% ρ.1).1).2).g) × Shape.Hom (delta% (delta% ρ.1).2)
    (delta% ρ.2)) × Shape.Hom (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).Sig →ₗ[Grid.𝕜
    (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2).g] (delta% (delta% (delta% ρ.1).1).2).Sig) (fun (ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape
    (delta% (delta% ρ.1).2).g) × Shape (delta% (delta% (delta% ρ.1).1).2).g) × Shape.Hom (delta% (delta% ρ.1).2) (delta% ρ.2)) × Shape.Hom (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2)) => @LinearMap.comp
    (Grid.𝕜 (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2).g) (Grid.𝕜 (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2).g) (Grid.𝕜 (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2).g)
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).Sig (delta% (delta% (delta% (delta% ρ.1).1).1).2).Sig (delta% (delta% (delta% ρ.1).1).2).Sig _ _ _ _ _ _ (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).mod
    (delta% (delta% (delta% (delta% ρ.1).1).1).2).mod (delta% (delta% (delta% ρ.1).1).2).mod (RingHom.id (Grid.𝕜 (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2).g)) (RingHom.id (Grid.𝕜
    (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2).g)) (RingHom.id (Grid.𝕜 (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2).g)) (((fun hpb0 => (by
                              (set_option backward.isDefEq.respectTransparency false in
                               let q1 := hpb0.fst.fst.fst.fst.fst.snd.g
                               exact @RingHomCompTriple.ids (Grid.𝕜 q1) (Grid.𝕜 q1) Pi.semiring Pi.semiring (RingHom.id
                                 (Grid.𝕜 q1))))) : ∀ (ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Shape (delta% (delta% (delta% ρ.1).1).2).g) × Shape.Hom (delta% (delta% ρ.1).2) (delta% ρ.2)) × Shape.Hom (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2)), @RingHomCompTriple (Grid.𝕜 (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2).g) (Grid.𝕜 (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2).g) (Grid.𝕜 (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2).g) _ _ _ (@RingHom.id (Grid.𝕜 (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2).g) (@Semiring.toNonAssocSemiring (Grid.𝕜 (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2).g) _)) (RingHom.id (Grid.𝕜 (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2).g)) (RingHom.id (Grid.𝕜 (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2).g))) ρ) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Shape (delta% (delta% (delta% ρ.1).1).2).g) × Shape.Hom (delta% (delta% ρ.1).2) (delta% ρ.2)) (fun ρ => Shape.Hom (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2)) (Map z A B) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Shape (delta% (delta% (delta% ρ.1).1).2).g) (fun ρ => Shape.Hom (delta% (delta% ρ.1).2) (delta% ρ.2)) (Map z B D) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) (fun ρ => Shape (delta% (delta% (delta% ρ.1).1).2).g) (shapes z) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Shape (delta% (delta% ρ.1).2).g) (shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% A.1)) (delta% B.1)) (delta% D.1)) g) f) (Map z A D) (by
                              (set_option backward.isDefEq.respectTransparency false in
                               let q7 := shapes z
                               have q49 := fun (q1 : ShelfModel.Stage) => have q47 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q45 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
                                 (q6 : Rep q4.stage B.val q5) => have q43 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q8.run i))).g) (q10 : Rep q8.stage D.val q9) =>
                                 have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :);
                                 have q12 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ B.val _ (fun i => q5 (q8.run i)) q11 (@Rep.reidx _ q7 _ B.val q5 q6 q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ =>
                                 Shape ρ.1.2.g) q7 _ D.val _ q9 q12 q10 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q13 :); have q42 := (fun (q15 : Reidx q8.stage)
                                 (q16 : (i : ShelfModel.Sample) → Shape.Hom (q5 (q8.run (q15.run i))) (q9 (q15.run i))) (q17 : Rep q15.stage g q16) => have q40 := (fun (q18 : Reidx q15.stage) (q19 : (i : ShelfModel.Sample) → Shape (q2
                                 (q4.run (q8.run (q15.run (q18.run i))))).g) (q20 : Rep q18.stage A.val q19) => have q21 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q15) q18 :); have q22 := (Transfer.Prog.models_push _
                                 (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q15.run (q18.run i))))) (@Transfer.Prog.models_empty q18.stage) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ =>
                                 Shape ρ.2.g) q7 _ A.val _ q19 q22 q20 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ B.val _ (fun i => q5 (q8.run (q15.run (q18.run i)))) q23 (@Rep.reidx _ q7 _ B.val _
                                 (@Rep.reidx _ q7 _ B.val _ (@Rep.reidx _ q7 _ B.val q5 q6 q8) q15) q18) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q24 :); have q39 := (fun (q26 : Reidx q18.stage)
                                 (q27 : (i : ShelfModel.Sample) → Shape.Hom (q19 (q26.run i)) (q5 (q8.run (q15.run (q18.run (q26.run i)))))) (q28 : Rep q26.stage f q27) => have q29 := (Rep.reidx (@Rep.reidx _ q7 _ B.val _
                                 (@Rep.reidx _ q7 _ B.val _ (@Rep.reidx _ q7 _ B.val q5 q6 q8) q15) q18) q26 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q15.run (q18.run
                                 (q26.run i)))))) (@Transfer.Prog.models_empty q26.stage) (@Rep.reidx _ _ _ z.f _ q21 q26) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ A.val _ (fun i => q19 (q26.run i)) q30
                                 (Rep.reidx q20 q26) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ B.val _ (fun i => q5 (q8.run (q15.run (q18.run (q26.run i))))) q31 q29 :);
                                 have q33 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q7 _ D.val _ (fun i => q9 (q15.run (q18.run (q26.run i)))) q32 (@Rep.reidx _ q7 _ D.val _ (@Rep.reidx _ q7 _ D.val _
                                 (@Rep.reidx _ q7 _ D.val q9 q10 q15) q18) q26) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) (Map z B D) _ g _ (fun i => q16 (q18.run (q26.run i))) q33 (@Rep.reidx _ _ _ g _
                                 (@Rep.reidx _ _ _ g q16 q17 q18) q26) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Map z A B) _ f _ q27 q34 q28 :); have q36 := (Transfer.Prog.models_push _ (fun ρ =>
                                 Shape ρ.1.2.g) q7 _ D.val _ (fun i => q9 (q15.run (q18.run (q26.run i)))) q31 (@Rep.reidx _ q7 _ D.val _ (@Rep.reidx _ q7 _ D.val _ (@Rep.reidx _ q7 _ D.val q9 q10 q15) q18) q26) :);
                                 have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q36 :); have q38 := (@Transfer.Prog.fits q26.stage
                                 ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2) × Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (fun ρ =>
                                 ρ.1.1.1.1.2.Sig →ₗ[Grid.𝕜 ρ.1.1.1.1.1.2.g] ρ.1.1.2.Sig) (fun ρ => ρ.1.2 ∘ₗ ρ.2) (Transfer.Prog.push
                                 ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Map z A B) (Transfer.Prog.push
                                 ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (Map z B D) (Transfer.Prog.push
                                 ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q7 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7
                                 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) A.val) B.val) D.val) g) f) (Map z A D) (fun i =>
                                 ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q15.run (q18.run (q26.run i)))))⟩, q19 (q26.run i)⟩, q5 (q8.run (q15.run (q18.run (q26.run i))))⟩, q9 (q15.run (q18.run (q26.run i)))⟩, q16 (q18.run
                                 (q26.run i))⟩, q27 i⟩) q35 q37 :); (Transfer.doneBase q26.stage _ q38 :) :); (Transfer.discharge _ _ (Map z A B) _ _ q25 q39 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
                                 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx q3 q4) q8) q15))) q40 :) :); (Transfer.discharge _ _
                                 (Map z B D) _ _ q14 q42 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
                                 (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q43 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
                                 (@Transfer.Prog.models_empty q1) q3)) q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q47 :)
                               exact Transfer.doneClose _ _ q49)))
  pairCore {A B D} f g :=
    ((@Transfer.Prog.read ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Shape (delta% (delta% (delta% ρ.1).1).2).g) × Shape.Hom (delta% (delta% (delta% ρ.1).1).2)
      (delta% (delta% ρ.1).2)) × Shape.Hom (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% ρ.1).2)) (fun (ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Shape
      (delta% (delta% (delta% ρ.1).1).2).g) × Shape.Hom (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)) × Shape.Hom (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% ρ.1).2)) => @LinearMap (Grid.𝕜
      (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2).g) (Grid.𝕜 (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2).g) _ _ (@RingHom.id (Grid.𝕜
      (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2).g) (@Semiring.toNonAssocSemiring (Grid.𝕜 (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2).g) _))
      (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).Sig ((delta% (delta% (delta% (delta% ρ.1).1).1).2).Sig × (delta% (delta% (delta% ρ.1).1).2).Sig) _ _ _ _) (fun ρ => LinearMap.prod (delta% (delta% ρ.1).2) (delta% ρ.2))
      (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Shape (delta% (delta% (delta% ρ.1).1).2).g) × Shape.Hom (delta% (delta% (delta% ρ.1).1).2)
      (delta% (delta% ρ.1).2)) (fun ρ => Shape.Hom (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% ρ.1).2)) (Map z D B) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape
      (delta% (delta% ρ.1).2).g) × Shape (delta% (delta% (delta% ρ.1).1).2).g) (fun ρ => Shape.Hom (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)) (Map z D A) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape
      (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) (fun ρ => Shape (delta% (delta% (delta% ρ.1).1).2).g) (shapes z) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Shape (delta% (delta% ρ.1).2).g)
      (shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% D.1)) (delta% A.1))
      (delta% B.1)) f) g) (Map z D ⟨pairShape z A.val B.val, (by
         (set_option backward.isDefEq.respectTransparency false in
          exact @Subtype.property (Obj.El (shapes z)) (fun a => Active z a) (pair z A B)))⟩) (by
         (set_option backward.isDefEq.respectTransparency false in
          let q7 := shapes z
          have q38 := @Subtype.property (Obj.El q7) (fun a => Active z a) (pair z A B)
          have q52 := fun (q1 : ShelfModel.Stage) => have q50 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q48 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
            (q6 : Rep q4.stage D.val q5) => have q46 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q8.run i))).g) (q10 : Rep q8.stage A.val q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame)
            (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ D.val _ (fun i => q5
            (q8.run i)) q11 (@Rep.reidx _ q7 _ D.val q5 q6 q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ A.val _ q9 q12 q10 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
            Shape.Hom ρ.1.2 ρ.2) _ _ q13 :); have q45 := (fun (q15 : Reidx q8.stage) (q16 : (i : ShelfModel.Sample) → Shape.Hom (q5 (q8.run (q15.run i))) (q9 (q15.run i))) (q17 : Rep q15.stage f q16) => have q43 := (fun
            (q18 : Reidx q15.stage) (q19 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q8.run (q15.run (q18.run i))))).g) (q20 : Rep q18.stage B.val q19) => have q21 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q15) q18 :);
            have q22 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q15.run (q18.run i))))) (@Transfer.Prog.models_empty q18.stage) q21 :); have q23 := (Rep.reidx
            (@Rep.reidx _ q7 _ D.val _ (@Rep.reidx _ q7 _ D.val q5 q6 q8) q15) q18 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ D.val _ (fun i => q5 (q8.run (q15.run (q18.run i)))) q22 q23 :);
            have q25 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ B.val _ q19 q24 q20 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q25 :); have q42 := (fun (q27 : Reidx q18.stage)
            (q28 : (i : ShelfModel.Sample) → Shape.Hom (q5 (q8.run (q15.run (q18.run (q27.run i))))) (q19 (q27.run i))) (q29 : Rep q27.stage g q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i =>
            q2 (q4.run (q8.run (q15.run (q18.run (q27.run i)))))) (@Transfer.Prog.models_empty q27.stage) (@Rep.reidx _ _ _ z.f _ q21 q27) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ D.val _ (fun i => q5 (q8.run
            (q15.run (q18.run (q27.run i))))) q30 (Rep.reidx q23 q27) :); have q32 := (Rep.reidx (@Rep.reidx _ q7 _ A.val _ (@Rep.reidx _ q7 _ A.val q9 q10 q15) q18) q27 :); have q33 := (Transfer.Prog.models_push _ (fun ρ =>
            Shape ρ.1.2.g) q7 _ A.val _ (fun i => q9 (q15.run (q18.run (q27.run i)))) q31 q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q7 _ B.val _ (fun i => q19 (q27.run i)) q33
            (@Rep.reidx _ q7 _ B.val q19 q20 q27) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) (Map z D A) _ f _ (fun i => q16 (q18.run (q27.run i))) q34 (@Rep.reidx _ _ _ f _
            (@Rep.reidx _ _ _ f q16 q17 q18) q27) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.2) (Map z D B) _ g _ q28 q35 q29 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _
            (pairShape._proof_1 z A.val B.val) _ (@Transfer.Prog.models_push _ _ _ q7 _ _ _ _ (@Transfer.Prog.models_push _ _ _ q7 _ _ _ _ q30 q32) (@Rep.reidx _ q7 _ B.val q19 q20 q27)) :); have q39 := (@Transfer.Prog.models_push q27.stage
            ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
            (fixed Frame) Transfer.Prog.empty z.f) D.val) ((⟨pairShape z (A.val (p := fun (a : Obj.El q7) => Active z a)) (B.val (p := fun (a : Obj.El q7) => Active z a)), q38⟩ : { a : Obj.El q7 // Active z a }).val (p := fun
            (a : Obj.El q7) => Active z a)) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q15.run (q18.run (q27.run i)))))⟩, q5 (q8.run (q15.run (q18.run (q27.run i))))⟩) (fun i => Shape.prod (q9 (q15.run (q18.run (q27.run i)))) (q19
            (q27.run i))) q31 q37 :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q39 :); have q41 := (@Transfer.Prog.fits q27.stage
            ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.1.2 ρ.1.2) × Shape.Hom ρ.1.1.1.2 ρ.1.2) (fun ρ =>
            ρ.1.1.1.1.2.Sig →ₗ[Grid.𝕜 ρ.1.1.1.1.1.2.g] ρ.1.1.1.2.Sig × ρ.1.1.2.Sig) (fun ρ => LinearMap.prod ρ.1.2 ρ.2) (Transfer.Prog.push
            ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.1.2 ρ.1.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.2) (Map z D B) (Transfer.Prog.push
            ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) (Map z D A) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g)
            (fun ρ => Shape ρ.1.1.2.g) q7 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7
            (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) D.val) A.val) B.val) f) g) (Map z D ⟨pairShape z A.val B.val, q38⟩) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q15.run (q18.run
            (q27.run i)))))⟩, q5 (q8.run (q15.run (q18.run (q27.run i))))⟩, q9 (q15.run (q18.run (q27.run i)))⟩, q19 (q27.run i)⟩, q16 (q18.run (q27.run i))⟩, q28 i⟩) q36 q40 :); (Transfer.doneBase q27.stage _ q41 :) :);
            (Transfer.discharge _ _ (Map z D B) _ _ q26 q42 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
            (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx q3 q4) q8) q15))) q43 :) :); (Transfer.discharge _ _ (Map z D A) _ _ q14 q45 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
            (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q46 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
            (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q50 :)
          exact Transfer.doneClose _ _ q52))) : z.Map D ⟨z.pairShape A.val B.val, (z.pair A B).property⟩)
  fstCore A B :=
    ((@Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) => @LinearMap
      (Grid.𝕜 (delta% (delta% (delta% ρ.1).1).2).g) (Grid.𝕜 (delta% (delta% (delta% ρ.1).1).2).g) _ _ (@RingHom.id (Grid.𝕜 (delta% (delta% (delta% ρ.1).1).2).g) (@Semiring.toNonAssocSemiring (Grid.𝕜 (delta% (delta% (delta% ρ.1).1).2).g) _))
      ((delta% (delta% ρ.1).2).Sig × (delta% ρ.2).Sig) (delta% (delta% ρ.1).2).Sig _ _ _ _) (fun ρ => LinearMap.fst (Grid.𝕜 (delta% (delta% (delta% ρ.1).1).2).g) (delta% (delta% ρ.1).2).Sig (delta% ρ.2).Sig) (Transfer.Prog.push
      ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Shape (delta% (delta% ρ.1).2).g) (shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (shapes z)
      (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% A.1)) (delta% B.1)) (Map z ⟨pairShape z A.val B.val, (by
         (set_option backward.isDefEq.respectTransparency false in
          exact @Subtype.property (Obj.El (shapes z)) (fun a => Active z a) (pair z A B)))⟩ A) (by
         (set_option backward.isDefEq.respectTransparency false in
          let q7 := shapes z
          have q17 := @Subtype.property (Obj.El q7) (fun a => Active z a) (pair z A B)
          have q28 := fun (q1 : ShelfModel.Stage) => have q26 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q24 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
            (q6 : Rep q4.stage A.val q5) => have q22 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q8.run i))).g) (q10 : Rep q8.stage B.val q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame)
            (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ A.val _ (fun i => q5
            (q8.run i)) q11 (@Rep.reidx _ q7 _ A.val q5 q6 q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ B.val _ q9 q12 q10 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ A.val _
            (fun i => q5 (q8.run i)) q11 (@Rep.reidx _ q7 _ A.val q5 q6 q8) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ B.val _ q9 q14 q10 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _
            (pairShape._proof_1 z A.val B.val) _ q15 :); have q18 := (@Transfer.Prog.models_push q8.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
            (fixed Frame) Transfer.Prog.empty z.f) ((⟨pairShape z (A.val (p := fun (a : Obj.El q7) => Active z a)) (B.val (p := fun (a : Obj.El q7) => Active z a)), q17⟩ : { a : Obj.El q7 // Active z a }).val (p := fun (a : Obj.El q7) =>
            Active z a)) (fun i => ⟨PUnit.unit, q2 (q4.run (q8.run i))⟩) (fun i => Shape.prod (q5 (q8.run i)) (q9 i)) q11 q16 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ A.val _ (fun i => q5 (q8.run i)) q18
            (@Rep.reidx _ q7 _ A.val q5 q6 q8) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q19 :); have q21 := (@Transfer.Prog.fits q8.stage
            ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => ρ.1.2.Sig × ρ.2.Sig →ₗ[Grid.𝕜 ρ.1.1.2.g] ρ.1.2.Sig) (fun ρ => LinearMap.fst (Grid.𝕜 ρ.1.1.2.g) ρ.1.2.Sig ρ.2.Sig) (Transfer.Prog.push
            ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
            (fixed Frame) Transfer.Prog.empty z.f) A.val) B.val) (Map z ⟨pairShape z A.val B.val, q17⟩ A) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run i))⟩, q5 (q8.run i)⟩, q9 i⟩) q13 q20 :); (Transfer.doneBase q8.stage _ q21 :) :);
            (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q22 :) :);
            (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q24 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q26 :)
          exact Transfer.doneClose _ _ q28))) : z.Map ⟨z.pairShape A.val B.val, (z.pair A B).property⟩ A)
  sndCore A B :=
    ((@Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) => @LinearMap
      (Grid.𝕜 (delta% (delta% (delta% ρ.1).1).2).g) (Grid.𝕜 (delta% (delta% (delta% ρ.1).1).2).g) _ _ (@RingHom.id (Grid.𝕜 (delta% (delta% (delta% ρ.1).1).2).g) (@Semiring.toNonAssocSemiring (Grid.𝕜 (delta% (delta% (delta% ρ.1).1).2).g) _))
      ((delta% (delta% ρ.1).2).Sig × (delta% ρ.2).Sig) (delta% ρ.2).Sig _ _ _ _) (fun ρ => LinearMap.snd (Grid.𝕜 (delta% (delta% (delta% ρ.1).1).2).g) (delta% (delta% ρ.1).2).Sig (delta% ρ.2).Sig) (Transfer.Prog.push
      ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Shape (delta% (delta% ρ.1).2).g) (shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (shapes z)
      (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% A.1)) (delta% B.1)) (Map z ⟨pairShape z A.val B.val, (by
         (set_option backward.isDefEq.respectTransparency false in
          exact @Subtype.property (Obj.El (shapes z)) (fun a => Active z a) (pair z A B)))⟩ B) (by
         (set_option backward.isDefEq.respectTransparency false in
          let q7 := shapes z
          have q17 := @Subtype.property (Obj.El q7) (fun a => Active z a) (pair z A B)
          have q28 := fun (q1 : ShelfModel.Stage) => have q26 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q24 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
            (q6 : Rep q4.stage A.val q5) => have q22 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q8.run i))).g) (q10 : Rep q8.stage B.val q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame)
            (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ A.val _ (fun i => q5
            (q8.run i)) q11 (@Rep.reidx _ q7 _ A.val q5 q6 q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ B.val _ q9 q12 q10 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ A.val _
            (fun i => q5 (q8.run i)) q11 (@Rep.reidx _ q7 _ A.val q5 q6 q8) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ B.val _ q9 q14 q10 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _
            (pairShape._proof_1 z A.val B.val) _ q15 :); have q18 := (@Transfer.Prog.models_push q8.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
            (fixed Frame) Transfer.Prog.empty z.f) ((⟨pairShape z (A.val (p := fun (a : Obj.El q7) => Active z a)) (B.val (p := fun (a : Obj.El q7) => Active z a)), q17⟩ : { a : Obj.El q7 // Active z a }).val (p := fun (a : Obj.El q7) =>
            Active z a)) (fun i => ⟨PUnit.unit, q2 (q4.run (q8.run i))⟩) (fun i => Shape.prod (q5 (q8.run i)) (q9 i)) q11 q16 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ B.val _ q9 q18 q10 :);
            have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q19 :); have q21 := (@Transfer.Prog.fits q8.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ =>
            ρ.1.2.Sig × ρ.2.Sig →ₗ[Grid.𝕜 ρ.1.1.2.g] ρ.2.Sig) (fun ρ => LinearMap.snd (Grid.𝕜 ρ.1.1.2.g) ρ.1.2.Sig ρ.2.Sig) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7 (Transfer.Prog.push
            ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) A.val) B.val) (Map z ⟨pairShape z A.val B.val, q17⟩ B) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run
            (q8.run i))⟩, q5 (q8.run i)⟩, q9 i⟩) q13 q20 :); (Transfer.doneBase q8.stage _ q21 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
            (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q22 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
            (@Transfer.Prog.models_empty q1) q3)) q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q26 :)
          exact Transfer.doneClose _ _ q28))) : z.Map ⟨z.pairShape A.val B.val, (z.pair A B).property⟩ B)
  inlCore A B :=
    ((@Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) => @LinearMap
      (Grid.𝕜 (delta% (delta% (delta% ρ.1).1).2).g) (Grid.𝕜 (delta% (delta% (delta% ρ.1).1).2).g) _ _ (@RingHom.id (Grid.𝕜 (delta% (delta% (delta% ρ.1).1).2).g) (@Semiring.toNonAssocSemiring (Grid.𝕜 (delta% (delta% (delta% ρ.1).1).2).g) _))
      (delta% (delta% ρ.1).2).Sig ((delta% (delta% ρ.1).2).Sig × (delta% ρ.2).Sig) _ _ _ _) (fun ρ => LinearMap.inl (Grid.𝕜 (delta% (delta% (delta% ρ.1).1).2).g) (delta% (delta% ρ.1).2).Sig (delta% ρ.2).Sig) (Transfer.Prog.push
      ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Shape (delta% (delta% ρ.1).2).g) (shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (shapes z)
      (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% A.1)) (delta% B.1)) (Map z A ⟨pairShape z A.val B.val, (by
         (set_option backward.isDefEq.respectTransparency false in
          exact @Subtype.property (Obj.El (shapes z)) (fun a => Active z a) (pair z A B)))⟩) (by
         (set_option backward.isDefEq.respectTransparency false in
          have q16 := @Subtype.property (Obj.El (shapes z)) (fun a => Active z a) (pair z A B)
          have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q22 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
            (q6 : Rep q4.stage A.val q5) => have q20 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q7.run i))).g) (q9 : Rep q7.stage B.val q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame)
            (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ A.val _ (fun i =>
            q5 (q7.run i)) q10 (@Rep.reidx _ _ _ A.val q5 q6 q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) (shapes z) _ B.val _ q8 q11 q9 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g)
            (shapes z) _ A.val _ (fun i => q5 (q7.run i)) q10 (@Rep.reidx _ _ _ A.val q5 q6 q7) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) (shapes z) _ B.val _ q8 q13 q9 :);
            have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (pairShape._proof_1 z A.val B.val) _ q14 :); have q17 := (@Transfer.Prog.models_push q7.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (shapes z)
            (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) A.val) ((⟨pairShape z (A.val (p := fun (a : Obj.El
            (shapes z)) => Active z a)) (B.val (p := fun (a : Obj.El (shapes z)) => Active z a)), q16⟩ : { a : Obj.El (shapes z) // Active z a }).val (p := fun (a : Obj.El (shapes z)) => Active z a)) (fun i => ⟨⟨PUnit.unit, q2 (q4.run
            (q7.run i))⟩, q5 (q7.run i)⟩) (fun i => Shape.prod (q5 (q7.run i)) (q8 i)) q11 q15 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q17 :); have q19 := (@Transfer.Prog.fits q7.stage
            ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => ρ.1.2.Sig →ₗ[Grid.𝕜 ρ.1.1.2.g] ρ.1.2.Sig × ρ.2.Sig) (fun ρ => LinearMap.inl (Grid.𝕜 ρ.1.1.2.g) ρ.1.2.Sig ρ.2.Sig) (Transfer.Prog.push
            ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
            (fixed Frame) Transfer.Prog.empty z.f) A.val) B.val) (Map z A ⟨pairShape z A.val B.val, q16⟩) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run i))⟩, q5 (q7.run i)⟩, q8 i⟩) q12 q18 :); (Transfer.doneBase q7.stage _ q19 :) :);
            (Transfer.discharge _ _ (shapes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q20 :) :);
            (Transfer.discharge _ _ (shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q22 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q24 :)
          exact Transfer.doneClose _ _ q26))) : z.Map A ⟨z.pairShape A.val B.val, (z.pair A B).property⟩)
  inrCore A B :=
    ((@Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) => @LinearMap
      (Grid.𝕜 (delta% (delta% (delta% ρ.1).1).2).g) (Grid.𝕜 (delta% (delta% (delta% ρ.1).1).2).g) _ _ (@RingHom.id (Grid.𝕜 (delta% (delta% (delta% ρ.1).1).2).g) (@Semiring.toNonAssocSemiring (Grid.𝕜 (delta% (delta% (delta% ρ.1).1).2).g) _))
      (delta% ρ.2).Sig ((delta% (delta% ρ.1).2).Sig × (delta% ρ.2).Sig) _ _ _ _) (fun ρ => LinearMap.inr (Grid.𝕜 (delta% (delta% (delta% ρ.1).1).2).g) (delta% (delta% ρ.1).2).Sig (delta% ρ.2).Sig) (Transfer.Prog.push
      ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Shape (delta% (delta% ρ.1).2).g) (shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (shapes z)
      (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% A.1)) (delta% B.1)) (Map z B ⟨pairShape z A.val B.val, (by
         (set_option backward.isDefEq.respectTransparency false in
          exact @Subtype.property (Obj.El (shapes z)) (fun a => Active z a) (pair z A B)))⟩) (by
         (set_option backward.isDefEq.respectTransparency false in
          have q16 := @Subtype.property (Obj.El (shapes z)) (fun a => Active z a) (pair z A B)
          have q27 := fun (q1 : ShelfModel.Stage) => have q25 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q23 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
            (q6 : Rep q4.stage B.val q5) => have q21 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q7.run i))).g) (q9 : Rep q7.stage A.val q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame)
            (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g)
            (shapes z) _ A.val _ q8 q10 q9 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) (shapes z) _ B.val _ (fun i => q5 (q7.run i)) q11 (@Rep.reidx _ _ _ B.val q5 q6 q7) :);
            have q13 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ A.val _ q8 q10 q9 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) (shapes z) _ B.val _ (fun i => q5 (q7.run i)) q13
            (Rep.reidx q6 q7) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (pairShape._proof_1 z A.val B.val) _ q14 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ B.val _ (fun i => q5 (q7.run i)) q10
            (Rep.reidx q6 q7) :); have q18 := (@Transfer.Prog.models_push q7.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g)
            (shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) B.val) ((⟨pairShape z (A.val (p := fun (a : Obj.El (shapes z)) => Active z a)) (B.val (p := fun (a : Obj.El (shapes z)) =>
            Active z a)), q16⟩ : { a : Obj.El (shapes z) // Active z a }).val (p := fun (a : Obj.El (shapes z)) => Active z a)) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q7.run i))⟩, q5 (q7.run i)⟩) (fun i => Shape.prod (q8 i) (q5
            (q7.run i))) q17 q15 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q18 :); have q20 := (@Transfer.Prog.fits q7.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g)
            (fun ρ => ρ.2.Sig →ₗ[Grid.𝕜 ρ.1.1.2.g] ρ.1.2.Sig × ρ.2.Sig) (fun ρ => LinearMap.inr (Grid.𝕜 ρ.1.1.2.g) ρ.1.2.Sig ρ.2.Sig) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (shapes z)
            (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) A.val) B.val) (Map z B ⟨pairShape z A.val B.val, q16⟩)
            (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run i))⟩, q8 i⟩, q5 (q7.run i)⟩) q12 q19 :); (Transfer.doneBase q7.stage _ q20 :) :); (Transfer.discharge _ _ (shapes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
            (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q21 :) :); (Transfer.discharge _ _ (shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
            (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q25 :)
          exact Transfer.doneClose _ _ q27))) : z.Map B ⟨z.pairShape A.val B.val, (z.pair A B).property⟩)
  piCore := z.many
  tupleCore := z.tuple
  evalCore := z.eval
  diagCore := z.diag
  singleCore := z.single
  subtotalCore := z.subtotal
