-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.FMeasure
public import OAI.NumberTheory.RankCircuits.NSA.Real
public import OAI.NumberTheory.RankCircuits.NSA.Opack

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

/-!
# Hyperreal summation against internal discrete measures

All domains may be internal (not necessarily hyperfinite).
-/

def HFinset (I : Obj) : Obj := Transfer.Prog.readType ((ρ : PUnit.{1}) × Type _) (fun ρ => Finset (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I)
def HMeasure (I : Obj) : Obj := Transfer.Prog.readType ((ρ : PUnit.{1}) × Type _) (fun ρ => FMeasure (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I)
def HDist (I : Obj) : Obj := Transfer.Prog.readType ((ρ : PUnit.{1}) × Type _) (fun ρ => FProb (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I)

variable {I : Obj.{u}} {J : Obj.{v}}

namespace HFinset

instance : Membership I (HFinset I) := ⟨fun s i => Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × Finset (delta% ρ.2)) × (delta% (delta% ρ.1).2)) (fun ρ => (delta% ρ.2) ∈ (delta% (delta% ρ.1).2)) (Transfer.Prog.push
  ((ρ : (_ : PUnit.{1}) × Type u) × Finset (delta% ρ.2)) (fun ρ => (delta% (delta% ρ.1).2)) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Finset (delta% ρ.2)) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u)
  (GermKit.U.standard (Type u)) Transfer.Prog.empty I) s) i)⟩

instance : HasSubset (HFinset I) := ⟨fun s t => ∀ ⦃i⦄, i ∈ s → i ∈ t⟩

instance : EmptyCollection (HFinset I) := ⟨(Transfer.Prog.read ((_ : PUnit.{1}) × Type u) (fun ρ => Finset (delta% ρ.2)) (fun ρ => ∅) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I)
  (HFinset I) (by
                                               (set_option backward.isDefEq.respectTransparency false in
                                                have q9 := fun (q1 : ShelfModel.Stage) => have q7 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
                                                  (Type u)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q4 :); have q6 := (@Transfer.Prog.fits q1
                                                  ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (fun ρ => ∅) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) (HFinset I) (fun i =>
                                                  ⟨PUnit.unit, q2 i⟩) q4 q5 :); (Transfer.doneBase q1 _ q6 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q7 :)
                                                exact Transfer.doneClose _ _ q9)))⟩
instance : Singleton I (HFinset I) := ⟨fun i => Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type u) × (delta% ρ.2)) (fun ρ => Finset (delta% (delta% ρ.1).2)) (fun ρ => {(delta% ρ.2)}) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ =>
  (delta% ρ.2)) I (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) i) (HFinset I) (by
                                                    (set_option backward.isDefEq.respectTransparency false in
                                                     have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q11 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2
                                                       (q4.run i)) (q6 : Rep q4.stage i q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run i))
                                                       (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) I _ i _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _
                                                       (fun ρ => Finset ρ.2) _ _ q7 :); have q10 := (@Transfer.Prog.fits q4.stage ((ρ : (_ : PUnit.{1}) × Type u) × ρ.2) (fun ρ => Finset ρ.1.2) (fun ρ => {ρ.2}) (Transfer.Prog.push
                                                       ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2) I (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) i) (HFinset I) (fun i =>
                                                       ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) q8 q9 :); (Transfer.doneBase q4.stage _ q10 :) :); (Transfer.discharge _ _ _ _ _ q3 q11 :) :);
                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q12 :)
                                                     exact Transfer.doneClose _ _ q14))⟩

open Classical

instance : Insert I (HFinset I) := ⟨fun i s => Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (delta% ρ.2)) × Finset (delta% (delta% ρ.1).2)) (fun ρ => Finset (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => insert
  (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u) × (delta% ρ.2)) (fun ρ => Finset (delta% (delta% ρ.1).2)) (HFinset I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => (delta% ρ.2)) I
  (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) i) s) (HFinset I) (by
                                                   (set_option backward.isDefEq.respectTransparency false in
                                                    have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q17 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2
                                                      (q4.run i)) (q6 : Rep q4.stage i q5) => have q15 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Finset (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage s q8) =>
                                                      have q10 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx
                                                      (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) I _ i _ (fun i => q5 (q7.run i)) q10 (Rep.reidx q6 q7) :); have q12 := (Transfer.Prog.models_push _
                                                      (fun ρ => Finset ρ.1.2) (HFinset I) _ s _ q8 q11 q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q10 :); have q14 := (@Transfer.Prog.fits q7.stage
                                                      ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × ρ.2) × Finset ρ.1.2) (fun ρ => Finset ρ.1.1.2) (fun ρ => insert ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u) × ρ.2) (fun ρ =>
                                                      Finset ρ.1.2) (HFinset I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2) I (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard
                                                      (Type u)) Transfer.Prog.empty I) i) s) (HFinset I) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run i))⟩, q5 (q7.run i)⟩, q8 i⟩) q12 q13 :); (Transfer.doneBase q7.stage _ q14 :) :);
                                                      (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _)
                                                      (@Rep.reidx q1 _ _ I q2 q3 q4))) q15 :) :); (Transfer.discharge _ _ _ _ _ q3 q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q18 :)
                                                    exact Transfer.doneClose _ _ q20))⟩
instance : Union (HFinset I) := ⟨fun s t => Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × Finset (delta% ρ.2)) × Finset (delta% (delta% ρ.1).2)) (fun ρ => Finset (delta% (delta% (delta% ρ.1).1).2)) (fun ρ =>
  (delta% (delta% ρ.1).2) ∪ (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u) × Finset (delta% ρ.2)) (fun ρ => Finset (delta% (delta% ρ.1).2)) (HFinset I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Finset
  (delta% ρ.2)) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) s) t) (HFinset I) (by
                                                (set_option backward.isDefEq.respectTransparency false in
                                                 have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q17 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset (q2
                                                   (q4.run i))) (q6 : Rep q4.stage s q5) => have q15 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Finset (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage t q8) =>
                                                   have q10 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx
                                                   (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ (fun i => q5 (q7.run i)) q10 (Rep.reidx q6 q7) :);
                                                   have q12 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) (HFinset I) _ t _ q8 q11 q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q10 :);
                                                   have q14 := (@Transfer.Prog.fits q7.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × Finset ρ.2) × Finset ρ.1.2) (fun ρ => Finset ρ.1.1.2) (fun ρ => ρ.1.2 ∪ ρ.2) (Transfer.Prog.push
                                                   ((ρ : (_ : PUnit.{1}) × Type u) × Finset ρ.2) (fun ρ => Finset ρ.1.2) (HFinset I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (HFinset I)
                                                   (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) s) t) (HFinset I) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run i))⟩, q5
                                                   (q7.run i)⟩, q8 i⟩) q12 q13 :); (Transfer.doneBase q7.stage _ q14 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                   (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ I q2 q3 q4))) q15 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                                   (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q17 :) :);
                                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q19 :)
                                                 exact Transfer.doneClose _ _ q21))⟩
instance : Inter (HFinset I) := ⟨fun s t => Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × Finset (delta% ρ.2)) × Finset (delta% (delta% ρ.1).2)) (fun ρ => Finset (delta% (delta% (delta% ρ.1).1).2)) (fun ρ =>
  (delta% (delta% ρ.1).2) ∩ (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u) × Finset (delta% ρ.2)) (fun ρ => Finset (delta% (delta% ρ.1).2)) (HFinset I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Finset
  (delta% ρ.2)) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) s) t) (HFinset I) (by
                                                (set_option backward.isDefEq.respectTransparency false in
                                                 have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q17 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset (q2
                                                   (q4.run i))) (q6 : Rep q4.stage s q5) => have q15 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Finset (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage t q8) =>
                                                   have q10 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx
                                                   (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ (fun i => q5 (q7.run i)) q10 (Rep.reidx q6 q7) :);
                                                   have q12 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) (HFinset I) _ t _ q8 q11 q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q10 :);
                                                   have q14 := (@Transfer.Prog.fits q7.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × Finset ρ.2) × Finset ρ.1.2) (fun ρ => Finset ρ.1.1.2) (fun ρ => ρ.1.2 ∩ ρ.2) (Transfer.Prog.push
                                                   ((ρ : (_ : PUnit.{1}) × Type u) × Finset ρ.2) (fun ρ => Finset ρ.1.2) (HFinset I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (HFinset I)
                                                   (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) s) t) (HFinset I) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run i))⟩, q5
                                                   (q7.run i)⟩, q8 i⟩) q12 q13 :); (Transfer.doneBase q7.stage _ q14 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                   (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ I q2 q3 q4))) q15 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                                   (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q17 :) :);
                                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q19 :)
                                                 exact Transfer.doneClose _ _ q21))⟩
instance : SDiff (HFinset I) := ⟨fun s t => Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × Finset (delta% ρ.2)) × Finset (delta% (delta% ρ.1).2)) (fun ρ => Finset (delta% (delta% (delta% ρ.1).1).2)) (fun ρ =>
  (delta% (delta% ρ.1).2) \ (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u) × Finset (delta% ρ.2)) (fun ρ => Finset (delta% (delta% ρ.1).2)) (HFinset I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Finset
  (delta% ρ.2)) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) s) t) (HFinset I) (by
                                                (set_option backward.isDefEq.respectTransparency false in
                                                 have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q17 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset (q2
                                                   (q4.run i))) (q6 : Rep q4.stage s q5) => have q15 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Finset (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage t q8) =>
                                                   have q10 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx
                                                   (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ (fun i => q5 (q7.run i)) q10 (Rep.reidx q6 q7) :);
                                                   have q12 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) (HFinset I) _ t _ q8 q11 q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q10 :);
                                                   have q14 := (@Transfer.Prog.fits q7.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × Finset ρ.2) × Finset ρ.1.2) (fun ρ => Finset ρ.1.1.2) (fun ρ => ρ.1.2 \ ρ.2) (Transfer.Prog.push
                                                   ((ρ : (_ : PUnit.{1}) × Type u) × Finset ρ.2) (fun ρ => Finset ρ.1.2) (HFinset I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (HFinset I)
                                                   (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) s) t) (HFinset I) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run i))⟩, q5
                                                   (q7.run i)⟩, q8 i⟩) q12 q13 :); (Transfer.doneBase q7.stage _ q14 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                   (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ I q2 q3 q4))) q15 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                                   (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q17 :) :);
                                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q19 :)
                                                 exact Transfer.doneClose _ _ q21))⟩

variable {s t : HFinset I}

theorem ext : (∀ i, i ∈ s ↔ i ∈ t) → s = t := by (suffices q0 : ∀ {I : Type u} {s t : Finset I}, (∀ (i : I), i ∈ s ↔ i ∈ t) → s = t from (by
                                                     set_option backward.isDefEq.respectTransparency false in
                                                     have q34 := fun (q1 : ShelfModel.Stage) => have q32 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q30 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset
                                                       (q2 (q4.run i))) (q6 : Rep q4.stage s q5) => have q28 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Finset (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage t q8) =>
                                                       have q21 := (fun (q10 : Obj.El I) (q11 : Reidx q7.stage) (q12 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run (q11.run i)))) (q13 : Rep q11.stage q10 q12) =>
                                                       have q14 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run (q7.run (q11.run i)))) (@Transfer.Prog.models_empty q11.stage)
                                                       (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ (fun i => q5 (q7.run (q11.run i))) q14 (Rep.reidx
                                                       (Rep.reidx q6 q7) q11) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q10 _ q12 q15 q13 :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                       ρ.2 ∈ ρ.1.2) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ t _ (fun i => q8 (q11.run i)) q14 (Rep.reidx q9 q11) :);
                                                       have q19 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q10 _ q12 q18 q13 :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q19 :);
                                                       (Transfer.tr_iff _ _ _ _ q17 q20 :) :); have q22 := (@Transfer.tr_all q7.stage I (fun i => q2 (q4.run (q7.run i))) (fun i => i ∈ s ↔ i ∈ t) (fun i i_1 => i_1 ∈ q5
                                                       (q7.run i) ↔ i_1 ∈ q8 i) (Rep.reidx (Rep.reidx q3 q4) q7) q21 :); have q23 := (Transfer.tr_arrow _ _ _ _ q22 (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q6 q7) q9) :); have q26 := (fun
                                                       (q24 : ShelfModel.Sample) => @q0 (q2 (q4.run (q7.run q24))) (q5 (q7.run q24)) (q8 q24) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q23 q26) :) :); (Transfer.discharge _ _
                                                       (HFinset I) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ I q2 q3 q4))) q28 :) :);
                                                       (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q30 :) :);
                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q32 :)
                                                     exact Transfer.doneClose _ _ q34); clear I s t ext; intro I s t); exact Finset.ext

def card (s : HFinset I) : ℕˢ := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type u) × Finset (delta% ρ.2)) (fun ρ => ℕ) (fun ρ => Finset.card (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Finset (delta% ρ.2))
  (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) s) (fixed ℕ) (by
                                     (set_option backward.isDefEq.respectTransparency false in
                                      have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q10 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset (q2
                                        (q4.run i))) (q6 : Rep q4.stage s q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                        (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ q5 q7 q6 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Finset.card ρ.2) _
                                        (fixed ℕ) _ q8 (@Transfer.tr_std q4.stage Type ℕ) :); (Transfer.doneBase q4.stage _ q9 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q12 :)
                                      exact Transfer.doneClose _ _ q14))


def pred (s : HFinset I) : IPred I := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type u) × Finset (delta% ρ.2)) (fun ρ => (delta% (delta% ρ.1).2) → Prop) (fun ρ i => i ∈ (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ =>
  Finset (delta% ρ.2)) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) s) (IPred I) (by
                                          (set_option backward.isDefEq.respectTransparency false in
                                           have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q12 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset (q2
                                             (q4.run i))) (q6 : Rep q4.stage s q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run i))
                                             (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q7
                                             (@Transfer.tr_std q4.stage Type Prop) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2)
                                             (HFinset I) _ s _ q5 q7 q6 :); have q11 := (@Transfer.Prog.fits q4.stage ((ρ : (_ : PUnit.{1}) × Type u) × Finset ρ.2) (fun ρ => ρ.1.2 → Prop) (fun ρ i => i ∈ ρ.2) (Transfer.Prog.push
                                             ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) s) (IPred I) (fun i =>
                                             ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) q10 q9 :); (Transfer.doneBase q4.stage _ q11 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                             (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q14 :)
                                           exact Transfer.doneClose _ _ q16))

instance (s : HFinset I) : HFinite (ISub (pred s)) := by (suffices q0 : ∀ {I : Type u} (s : Finset I), Finite ↥s from (by
                                                             set_option backward.isDefEq.respectTransparency false in
                                                             have q23 := fun (q8 : ShelfModel.Stage) => have q21 := (fun (q9 : ShelfModel.Sample → Type u) (q10 : Rep q8 I q9) => have q19 := (fun (q11 : Reidx q8)
                                                               (q12 : (i : ShelfModel.Sample) → Finset (q9 (q11.run i))) (q13 : Rep q11.stage s q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
                                                               (Type u)) _ I _ (fun i => q9 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q10 q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                               (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q14 (@Transfer.tr_std q11.stage Type Prop) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                               ρ.1.2 → ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ q12 q14 q13 :); have q18 := (@Transfer.Prog.fits q11.stage
                                                               ((ρ : (_ : PUnit.{1}) × Type u) × Finset ρ.2) (fun ρ => ρ.1.2 → Prop) (fun ρ i => i ∈ ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (HFinset I)
                                                               (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) s) (IPred I) (fun i => ⟨⟨PUnit.unit, q9 (q11.run i)⟩, q12 i⟩) q17 q16 :);
                                                               (Transfer.doneBase q11.stage _ q18 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q8 _ _ _ _ (@Transfer.Prog.models_push q8 (PUnit.{1}) _ _ _ I _ q9
                                                               (@Transfer.Prog.models_empty q8) q10)) q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 (Type (u + 1)) (Type u)) q21 :)
                                                             have q38 := fun (q1 : ShelfModel.Stage) => have q36 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q34 := (fun (q4 : Reidx q1)
                                                               (q5 : (i : ShelfModel.Sample) → Finset (q2 (q4.run i))) (q6 : Rep q4.stage s q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _
                                                               (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2)
                                                               (HFinset I) _ s _ q5 q7 q6 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q23) _ q24 :); have q26 := (@Transfer.Prog.models_push q4.stage
                                                               ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) (pred s)
                                                               (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i i_1 => i_1 ∈ q5 i) q7 q25 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q26 :);
                                                               have q28 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ (ISub (pred s)) _ (fun i => ↥(q5 i)) (@Transfer.Prog.models_empty q4.stage) q27 :);
                                                               have q29 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q28 :); have q30 := (Transfer.tr_fact (IsHFinite (ISub (pred s))) _ q29 :); have q32 := (fun
                                                               (q31 : ShelfModel.Sample) => @q0 (q2 (q4.run q31)) (q5 q31) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q30 q32) :) :); (Transfer.discharge _ _ (HFinset I) _ _
                                                               (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q34 :) :);
                                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q36 :)
                                                             exact Transfer.doneClose _ _ q38); rename_i qc0; clear I qc0 t instHFiniteISubPred s; intro I s); infer_instance

@[simp] theorem mem_pred {i : I} : i ∈ pred s ↔ i ∈ s := by (suffices q0 : ∀ {I : Type u} {s : Finset I} {i : I}, (fun i => i ∈ s) i ↔ i ∈ s from (by
                                                                set_option backward.isDefEq.respectTransparency false in
                                                                have q25 := fun (q10 : ShelfModel.Stage) => have q23 := (fun (q11 : ShelfModel.Sample → Type u) (q12 : Rep q10 I q11) => have q21 := (fun (q13 : Reidx q10)
                                                                  (q14 : (i : ShelfModel.Sample) → Finset (q11 (q13.run i))) (q15 : Rep q13.stage s q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
                                                                  (Type u)) _ I _ (fun i => q11 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q12 q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                  (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q16 (@Transfer.tr_std q13.stage Type Prop) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                  ρ.1.2 → ρ.2) _ _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ q14 q16 q15 :); have q20 := (@Transfer.Prog.fits q13.stage
                                                                  ((ρ : (_ : PUnit.{1}) × Type u) × Finset ρ.2) (fun ρ => ρ.1.2 → Prop) (fun ρ i => i ∈ ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (HFinset I)
                                                                  (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) s) (IPred I) (fun i => ⟨⟨PUnit.unit, q11
                                                                  (q13.run i)⟩, q14 i⟩) q19 q18 :); (Transfer.doneBase q13.stage _ q20 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q10 _ _ _ _
                                                                  (@Transfer.Prog.models_push q10 (PUnit.{1}) _ _ _ I _ q11 (@Transfer.Prog.models_empty q10) q12)) q21 :) :);
                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type (u + 1)) (Type u)) q23 :)
                                                                have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q43 := (fun (q4 : Reidx q1)
                                                                  (q5 : (i : ShelfModel.Sample) → Finset (q2 (q4.run i))) (q6 : Rep q4.stage s q5) => have q41 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → q2 (q4.run
                                                                  (q7.run i))) (q9 : Rep q7.stage i q8) => have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q25) _ (@Transfer.Prog.models_push _ _ _ _ _ s _ _
                                                                  (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty q7.stage) (@Rep.reidx _ _ _ I _ (Rep.reidx q3 q4) q7)) (@Rep.reidx _ _ _ s q5 q6 q7)) :);
                                                                  have q27 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage)
                                                                  (Rep.reidx (Rep.reidx q3 q4) q7) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q27
                                                                  (@Transfer.tr_std q7.stage Type Prop) :); have q29 := (@Transfer.Prog.models_push q7.stage ((_ : (_ : PUnit.{1}) × Type u) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed Prop))
                                                                  (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard
                                                                  (Type u)) Transfer.Prog.empty I) (fixed Prop)) (pred s) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q7.run i))⟩, Prop⟩) (fun i i_1 => i_1 ∈ q5 (q7.run i)) q28 q26 :);
                                                                  have q30 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q8 q29 q9 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed Prop)
                                                                  (pred s) i) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval (pred s) i) _ (fun i => q8 i ∈ q5 (q7.run i))
                                                                  (@Transfer.Prog.models_empty q7.stage) q31 :); have q33 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  Finset ρ.2) (HFinset I) _ s _ (fun i => q5 (q7.run i)) q27 (Rep.reidx q6 q7) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q8 q34 q9 :);
                                                                  have q36 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q35 :); have q39 := (fun (q37 : ShelfModel.Sample) => @q0 (q2 (q4.run (q7.run q37))) (q5 (q7.run q37))
                                                                  (q8 q37) :); have q40 := (Transfer.finish _ _ (Transfer.tr_iff (i ∈ pred s) _ _ _ q33 q36) q39 :); (Transfer.doneBase q7.stage _ q40 :) :); (Transfer.discharge _ _ _ _ _
                                                                  (Rep.reidx q3 q4) q41 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2
                                                                  (@Transfer.Prog.models_empty q1) q3)) q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q45 :)
                                                                exact Transfer.doneClose _ _ q47); clear I s mem_pred i; intro I s i); rfl

@[simp] theorem hcard_sub (s : HFinset I) : hcard (ISub (pred s)) = card s := by
  (suffices q0 : ∀ {I : Type u} (s : Finset I), Nat.card ↥s = Finset.card s from (by
      set_option backward.isDefEq.respectTransparency false in
      have q23 := fun (q8 : ShelfModel.Stage) => have q21 := (fun (q9 : ShelfModel.Sample → Type u) (q10 : Rep q8 I q9) => have q19 := (fun (q11 : Reidx q8) (q12 : (i : ShelfModel.Sample) → Finset (q9 (q11.run i)))
        (q13 : Rep q11.stage s q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q9 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q10 q11) :);
        have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q14 (@Transfer.tr_std q11.stage Type Prop) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ q12 q14 q13 :); have q18 := (@Transfer.Prog.fits q11.stage ((ρ : (_ : PUnit.{1}) × Type u) × Finset ρ.2) (fun ρ =>
        ρ.1.2 → Prop) (fun ρ i => i ∈ ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) s) (IPred I)
        (fun i => ⟨⟨PUnit.unit, q9 (q11.run i)⟩, q12 i⟩) q17 q16 :); (Transfer.doneBase q11.stage _ q18 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q8 _ _ _ _ (@Transfer.Prog.models_push q8
        (PUnit.{1}) _ _ _ I _ q9 (@Transfer.Prog.models_empty q8) q10)) q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 (Type (u + 1)) (Type u)) q21 :)
      have q43 := fun (q30 : ShelfModel.Stage) => have q41 := (fun (q31 : ShelfModel.Sample → Type u) (q32 : Rep q30 I q31) => have q39 := (fun (q33 : Reidx q30) (q34 : (i : ShelfModel.Sample) → Finset (q31 (q33.run i)))
        (q35 : Rep q33.stage s q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q31 (q33.run i)) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx q32 q33) :);
        have q37 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ q34 q36 q35 :); have q38 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Finset.card ρ.2) _ (fixed ℕ) _ q37 (@Transfer.tr_std q33.stage Type ℕ) :);
        (Transfer.doneBase q33.stage _ q38 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q30 _ _ _ _ (@Transfer.Prog.models_push q30 (PUnit.{1}) _ _ _ I _ q31 (@Transfer.Prog.models_empty q30) q32)) q39 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 (Type (u + 1)) (Type u)) q41 :)
      have q53 := fun (q1 : ShelfModel.Stage) => have q51 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q49 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset (q2 (q4.run i))) (q6 : Rep q4.stage s q5) =>
        have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
        Finset ρ.2) (HFinset I) _ s _ q5 q7 q6 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q23) _ q24 :); have q26 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Prop)
        (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) (pred s) (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i i_1 => i_1 ∈ q5 i) q7 q25 :);
        have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ (ISub (pred s)) _ (fun i => ↥(q5 i))
        (@Transfer.Prog.models_empty q4.stage) q27 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (ISub (pred s))) _ q28 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q43) _ q24 :);
        have q45 := (Transfer.tr_eq _ _ (hcard (ISub (pred s))) (card s) _ _ q29 q44 :); have q47 := (fun (q46 : ShelfModel.Sample) => @q0 (q2 (q4.run q46)) (q5 q46) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q45 q47) :) :);
        (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q49 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q51 :)
      exact Transfer.doneClose _ _ q53); clear I hcard_sub s; intro I s); simp

def product (s : HFinset I) (t : HFinset J) : HFinset (I ×ᵢ J) :=
  Transfer.Prog.read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × Finset (delta% (delta% ρ.1).2)) × Finset (delta% (delta% ρ.1).2)) (fun ρ => Finset
    ((delta% (delta% (delta% (delta% ρ.1).1).1).2) × (delta% (delta% (delta% ρ.1).1).2))) (fun ρ => (delta% (delta% ρ.1).2) ×ˢ (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × Finset
    (delta% (delta% ρ.1).2)) (fun ρ => Finset (delta% (delta% ρ.1).2)) (HFinset J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => Finset (delta% (delta% ρ.1).2)) (HFinset I) (Transfer.Prog.push
    ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) J) s) t) (HFinset (ProdObj I J)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q21 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset (q2 (q4.run i))) (q6 : Rep q4.stage s q5) =>
         have q7 := (@Transfer.tr_std q4.stage (Type (v + 1)) (Type v) :); have q20 := (fun (q8 : ShelfModel.Sample → Type v) (q9 : Rep q4.stage J q8) => have q18 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Finset (q8
         (q10.run i))) (q12 : Rep q10.stage t q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx
         (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q8 (q10.run i)) q13 (Rep.reidx q9 q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ =>
         Finset ρ.1.2) (HFinset I) _ s _ (fun i => q5 (q10.run i)) q14 (Rep.reidx q6 q10) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) (HFinset J) _ t _ q11 q15 q12 :); have q17 := (Transfer.Prog.fits _ (fun ρ =>
         Finset (ρ.1.1.1.2 × ρ.1.1.2)) (fun ρ => ρ.1.2 ×ˢ ρ.2) _ (HFinset (ProdObj I J)) _ q16 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q10.stage)
         (@Transfer.Prog.rep_readType _ _ _ _ _ q14))) :); (Transfer.doneBase q10.stage _ q17 :) :); (Transfer.discharge _ _ (HFinset J) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ q8
         (@Transfer.Prog.models_empty _) q9)) q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ q7 q20 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
         (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q23 :)
       exact Transfer.doneClose _ _ q25))

def univ (I : Obj) [h : HFinite I] : HFinset I :=
  @Transfer.Prog.read ({ ρ : (_ : PUnit.{1}) × Type _ // Finite (delta% ρ.2) }) (fun ρ => Finset (delta% (delta% ρ.1).2)) (fun (ρ : { ρ : (_ : PUnit.{1}) × Type _ // Finite (delta% ρ.2) }) => @Finset.univ (delta% (delta% ρ.1).2)
    (@Fintype.ofFinite (delta% (delta% ρ.1).2) (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact @Subtype.property ((_ : PUnit.{1}) × Type _) (fun ρ =>
         Finite ρ.2) hpb0))) : ∀ (ρ : { ρ : (_ : PUnit.{1}) × Type _ // Finite (delta% ρ.2) }), Finite (delta% (delta% ρ.1).2)) ρ))) (Transfer.Prog.assumeProof ((_ : PUnit.{1}) × Type _) (fun ρ => Finite (delta% ρ.2)) (HFinite I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) h) (HFinset I) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
         (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q11 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type _)
         (GermKit.U.standard (Type _)) _ I _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q8 := (@Transfer.Prog.models_assumeProof q5.stage ((_ : PUnit.{1}) × Type _) (fun ρ => Finite ρ.2) _
         (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) h (fun i => ⟨PUnit.unit, q2 (q5.run i)⟩) q6 q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q7 :);
         have q10 := (@Transfer.Prog.fits q5.stage ({ ρ : (_ : PUnit.{1}) × Type _ // Finite ρ.2 }) (fun ρ => Finset ρ.1.2) (fun (ρ : { ρ : (_ : PUnit.{1}) × Type _ // Finite ρ.2 }) => @Finset.univ ρ.1.2 (@Fintype.ofFinite ρ.1.2 ρ.2))
         (Transfer.Prog.assumeProof ((_ : PUnit.{1}) × Type _) (fun ρ => Finite ρ.2) (HFinite I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) h) (HFinset I) (fun i => ⟨⟨PUnit.unit, q2
         (q5.run i)⟩, q6 i⟩) q8 q9 :); (Transfer.doneBase q5.stage _ q10 :) :); (Transfer.dischargeProof _ _ _ h _ q4 q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type _) (Type _)) q12 :)
       exact Transfer.doneClose _ _ q14))

@[simp] theorem mem_univ [HFinite I] (i : I) : i ∈ univ I := by (suffices q0 : ∀ {x4 : Type u}, ∀ [x5 : Finite x4], ∀ (x6 : x4), @Membership.mem x4 (Finset x4) _ (@Finset.univ x4 (@Fintype.ofFinite x4 (univ._proof_1
                                                                   ⟨⟨PUnit.unit, x4⟩, x5⟩))) x6 from (by
                                                                    set_option backward.isDefEq.respectTransparency false in
                                                                    rename_i qi1
                                                                    have q24 := fun (q11 : ShelfModel.Stage) => have q22 := (fun (q12 : ShelfModel.Sample → Type u) (q13 : Rep q11 I q12) => have q14 := (Transfer.tr_fact (IsHFinite I) _
                                                                      (@Transfer.Prog.tr_readProp q11 _ _ _ _ (@Transfer.Prog.models_push q11 (PUnit.{1}) _ _ _ I _ q12 (@Transfer.Prog.models_empty q11) q13)) :); have q21 := (fun
                                                                      (q15 : Reidx q11) (q16 : ∀ (i : ShelfModel.Sample), Finite (q12 (q15.run i))) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
                                                                      (Type u)) _ I _ (fun i => q12 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q13 q15) :); have q18 := (@Transfer.Prog.models_assumeProof q15.stage
                                                                      ((_ : PUnit.{1}) × Type u) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) qi1 (fun i =>
                                                                      ⟨PUnit.unit, q12 (q15.run i)⟩) q16 q17 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q17 :); have q20 := (@Transfer.Prog.fits q15.stage
                                                                      ({ ρ : (_ : PUnit.{1}) × Type u // Finite ρ.2 }) (fun ρ => Finset ρ.1.2) (fun (ρ : { ρ : (_ : PUnit.{1}) × Type u // Finite ρ.2 }) => @Finset.univ ρ.1.2
                                                                      (@Fintype.ofFinite ρ.1.2 ρ.2)) (Transfer.Prog.assumeProof ((_ : PUnit.{1}) × Type u) (fun ρ => Finite ρ.2) (HFinite I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u)
                                                                      (GermKit.U.standard (Type u)) Transfer.Prog.empty I) qi1) (HFinset I) (fun i => ⟨⟨PUnit.unit, q12 (q15.run i)⟩, q16 i⟩) q18 q19 :);
                                                                      (Transfer.doneBase q15.stage _ q20 :) :); (Transfer.dischargeProof _ _ _ qi1 _ q14 q21 :) :);
                                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 (Type (u + 1)) (Type u)) q22 :)
                                                                    have q39 := fun (q1 : ShelfModel.Stage) => have q37 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _
                                                                      (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q36 := (fun (q5 : Reidx q1)
                                                                      (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q34 := (fun (q7 : Reidx q5.stage) (q8 : (i : ShelfModel.Sample) → q2 (q5.run (q7.run i)))
                                                                      (q9 : Rep q7.stage i q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q5.run (q7.run i)))
                                                                      (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q5) q7) :); have q26 := (@Transfer.Prog.models_assumeProof q7.stage ((_ : PUnit.{1}) × Type u) (fun ρ =>
                                                                      Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) qi1 (fun i => ⟨PUnit.unit, q2 (q5.run (q7.run i))⟩)
                                                                      (fun (q25 : ShelfModel.Sample) => q6 (q7.run q25)) q10 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q24) _ q26 :);
                                                                      have q28 := (@Transfer.Prog.models_push q7.stage ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u)
                                                                      (GermKit.U.standard (Type u)) Transfer.Prog.empty I) (univ I) (fun i => ⟨PUnit.unit, q2 (q5.run (q7.run i))⟩) (fun (x18 : ShelfModel.Sample) => @Finset.univ (q2 (q5.run
                                                                      (q7.run x18))) (Fintype.ofFinite (q2 (q5.run (q7.run x18))))) q10 q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q8 q28 q9 :);
                                                                      have q30 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q29 :); have q32 := (fun (q31 : ShelfModel.Sample) => @q0 _ (q6 (q7.run q31)) (q8 q31) :);
                                                                      (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q30 q32) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q5) q34 :) :);
                                                                      (Transfer.dischargeProof _ _ _ qi1 _ q4 q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q37 :)
                                                                    exact Transfer.doneClose _ _ q39); rename_i qc0; clear I mem_univ qc0 i; intro I _ i); simp

@[simp] theorem card_univ [HFinite I] : card (univ I) = hcard I := by
  (suffices q0 : ∀ {x3 : Type u}, ∀ [x4 : Finite x3], @Eq ℕ (@Finset.card x3 (@Finset.univ x3 (@Fintype.ofFinite x3 (univ._proof_1 ⟨⟨PUnit.unit, x3⟩, x4⟩)))) (Nat.card x3) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q20 := fun (q7 : ShelfModel.Stage) => have q18 := (fun (q8 : ShelfModel.Sample → Type u) (q9 : Rep q7 I q8) => have q16 := (fun (q10 : Reidx q7) (q11 : (i : ShelfModel.Sample) → Finset (q8 (q10.run i))) (q12 : Rep q10.stage
        (univ I) q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q8 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q9 q10) :);
        have q14 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ (univ I) _ q11 q13 q12 :); have q15 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Finset.card ρ.2) _ (fixed ℕ) _ q14
        (@Transfer.tr_std q10.stage Type ℕ) :); (Transfer.doneBase q10.stage _ q15 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q7 _ _ _ _ (@Transfer.Prog.models_push q7 (PUnit.{1}) _ _ _ I _ q8
        (@Transfer.Prog.models_empty q7) q9)) q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 (Type (u + 1)) (Type u)) q18 :)
      have q35 := fun (q22 : ShelfModel.Stage) => have q33 := (fun (q23 : ShelfModel.Sample → Type u) (q24 : Rep q22 I q23) => have q25 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q22 _ _ _ _
        (@Transfer.Prog.models_push q22 (PUnit.{1}) _ _ _ I _ q23 (@Transfer.Prog.models_empty q22) q24)) :); have q32 := (fun (q26 : Reidx q22) (q27 : ∀ (i : ShelfModel.Sample), Finite (q23 (q26.run i))) =>
        have q28 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q23 (q26.run i)) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx q24 q26) :);
        have q29 := (@Transfer.Prog.models_assumeProof q26.stage ((_ : PUnit.{1}) × Type u) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) qi1 (fun i =>
        ⟨PUnit.unit, q23 (q26.run i)⟩) q27 q28 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q28 :); have q31 := (@Transfer.Prog.fits q26.stage ({ ρ : (_ : PUnit.{1}) × Type u // Finite ρ.2 }) (fun ρ =>
        Finset ρ.1.2) (fun (ρ : { ρ : (_ : PUnit.{1}) × Type u // Finite ρ.2 }) => @Finset.univ ρ.1.2 (@Fintype.ofFinite ρ.1.2 ρ.2)) (Transfer.Prog.assumeProof ((_ : PUnit.{1}) × Type u) (fun ρ => Finite ρ.2) (HFinite I)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) qi1) (HFinset I) (fun i => ⟨⟨PUnit.unit, q23 (q26.run i)⟩, q27 i⟩) q29 q30 :); (Transfer.doneBase q26.stage _ q31 :) :);
        (Transfer.dischargeProof _ _ _ qi1 _ q25 q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 (Type (u + 1)) (Type u)) q33 :)
      have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q44 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type u)
        (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q36 := (@Transfer.Prog.models_assumeProof q5.stage ((_ : PUnit.{1}) × Type u) (fun ρ => Finite ρ.2) _
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) qi1 (fun i => ⟨PUnit.unit, q2 (q5.run i)⟩) q6 q21 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q35) _ q36 :); have q38 := (@Transfer.Prog.models_push q5.stage ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard
        (Type u)) Transfer.Prog.empty I) (univ I) (fun i => ⟨PUnit.unit, q2 (q5.run i)⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (q2 (q5.run i)) (Fintype.ofFinite (q2 (q5.run i)))) q21 q37 :);
        have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q20) _ q38 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 I) _ q21 :); have q41 := (Transfer.tr_eq _ _ (card (univ I))
        (hcard I) _ _ q39 q40 :); have q43 := (Transfer.finish _ _ q41 (fun (q42 : ShelfModel.Sample) => @q0 _ (q6 q42)) :); (Transfer.doneBase q5.stage _ q43 :) :); (Transfer.dischargeProof _ _ _ qi1 _ q4 q44 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q45 :)
      exact Transfer.doneClose _ _ q47); rename_i qc0; clear I card_univ qc0; intro I _)
  let := Fintype.ofFinite I
  simp [Nat.card_eq_fintype_card]

@[simp] theorem mem_singleton {i j : I} : i ∈ ({j} : HFinset I) ↔ i = j := by (suffices q0 : ∀ {I : Type u} {j i : I}, Membership.mem (γ := Finset I) {j} i ↔ i = j from (by
                                                                                  set_option backward.isDefEq.respectTransparency false in
                                                                                  have q24 := fun (q11 : ShelfModel.Stage) => have q22 := (fun (q12 : ShelfModel.Sample → Type u) (q13 : Rep q11 I q12) => have q21 := (fun (q14 : Reidx q11)
                                                                                    (q15 : (i : ShelfModel.Sample) → q12 (q14.run i)) (q16 : Rep q14.stage j q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type u)
                                                                                    (GermKit.U.standard (Type u)) _ I _ (fun i => q12 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q13 q14) :);
                                                                                    have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) I _ j _ q15 q17 q16 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q17 :);
                                                                                    have q20 := (@Transfer.Prog.fits q14.stage ((ρ : (_ : PUnit.{1}) × Type u) × ρ.2) (fun ρ => Finset ρ.1.2) (fun ρ => {ρ.2}) (Transfer.Prog.push
                                                                                    ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2) I (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) j)
                                                                                    (HFinset I) (fun i => ⟨⟨PUnit.unit, q12 (q14.run i)⟩, q15 i⟩) q18 q19 :); (Transfer.doneBase q14.stage _ q20 :) :);
                                                                                    (Transfer.discharge _ _ _ _ _ q13 q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 (Type (u + 1)) (Type u)) q22 :)
                                                                                  have q39 := fun (q1 : ShelfModel.Stage) => have q37 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q36 := (fun (q4 : Reidx q1)
                                                                                    (q5 : (i : ShelfModel.Sample) → q2 (q4.run i)) (q6 : Rep q4.stage j q5) => have q34 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → q2 (q4.run
                                                                                    (q7.run i))) (q9 : Rep q7.stage i q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run
                                                                                    (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                    (Transfer.doneClose _ _ q24) _ (@Transfer.Prog.models_push _ _ _ I _ j _ _ q10 (@Rep.reidx _ I _ j q5 q6 q7)) :);
                                                                                    have q26 := (@Transfer.Prog.models_push q7.stage ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                                    Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) ({j}) (fun i => ⟨PUnit.unit, q2 (q4.run (q7.run i))⟩) (fun i => {q5 (q7.run i)}) q10 q25 :);
                                                                                    have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q8 q26 q9 :); have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q27 :);
                                                                                    have q29 := (Transfer.tr_iff _ _ _ _ q28 (Transfer.tr_eq _ _ _ _ _ _ q9 (Rep.reidx q6 q7)) :); have q32 := (fun (q30 : ShelfModel.Sample) => @q0 (q2 (q4.run
                                                                                    (q7.run q30))) (q5 (q7.run q30)) (q8 q30) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q29 q32) :) :); (Transfer.discharge _ _ _ _ _
                                                                                    (Rep.reidx q3 q4) q34 :) :); (Transfer.discharge _ _ _ _ _ q3 q36 :) :);
                                                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q37 :)
                                                                                  exact Transfer.doneClose _ _ q39); clear I mem_singleton i j; intro I j i); simp

@[simp] theorem mem_insert {i j : I} : i ∈ insert j s ↔ i = j ∨ i ∈ s := by (suffices q0 : ∀ {I : Type u} {j : I} {s : Finset I} {i : I}, i ∈ insert j s ↔ i = j ∨ i ∈ s from (by
                                                                                set_option backward.isDefEq.respectTransparency false in
                                                                                let q10 := HFinset I
                                                                                have q34 := fun (q15 : ShelfModel.Stage) => have q32 := (fun (q16 : ShelfModel.Sample → Type u) (q17 : Rep q15 I q16) => have q31 := (fun (q18 : Reidx q15)
                                                                                  (q19 : (i : ShelfModel.Sample) → q16 (q18.run i)) (q20 : Rep q18.stage j q19) => have q29 := (fun (q21 : Reidx q18.stage)
                                                                                  (q22 : (i : ShelfModel.Sample) → Finset (q16 (q18.run (q21.run i)))) (q23 : Rep q21.stage s q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type u)
                                                                                  (GermKit.U.standard (Type u)) _ I _ (fun i => q16 (q18.run (q21.run i))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx q17 q18) q21) :);
                                                                                  have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) I _ j _ (fun i => q19 (q21.run i)) q24 (Rep.reidx q20 q21) :);
                                                                                  have q26 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) q10 _ s _ q22 q25 q23 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                  Finset ρ.2) _ _ q24 :); have q28 := (@Transfer.Prog.fits q21.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × ρ.2) × Finset ρ.1.2) (fun ρ => Finset ρ.1.1.2)
                                                                                  (fun ρ => insert ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u) × ρ.2) (fun ρ => Finset ρ.1.2) q10 (Transfer.Prog.push
                                                                                  ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2) I (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) j) s) q10
                                                                                  (fun i => ⟨⟨⟨PUnit.unit, q16 (q18.run (q21.run i))⟩, q19 (q21.run i)⟩, q22 i⟩) q26 q27 :); (Transfer.doneBase q21.stage _ q28 :) :);
                                                                                  (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _)
                                                                                  (@Rep.reidx q15 _ _ I q16 q17 q18))) q29 :) :); (Transfer.discharge _ _ _ _ _ q17 q31 :) :);
                                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 (Type (u + 1)) (Type u)) q32 :)
                                                                                have q57 := fun (q1 : ShelfModel.Stage) => have q55 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q54 := (fun (q4 : Reidx q1)
                                                                                  (q5 : (i : ShelfModel.Sample) → q2 (q4.run i)) (q6 : Rep q4.stage j q5) => have q52 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Finset (q2
                                                                                  (q4.run (q7.run i)))) (q9 : Rep q7.stage s q8) => have q50 := (fun (q11 : Reidx q7.stage) (q12 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run (q11.run i))))
                                                                                  (q13 : Rep q11.stage i q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run (q7.run
                                                                                  (q11.run i)))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q11) :); have q35 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                  ρ.2) I _ j _ (fun i => q5 (q7.run (q11.run i))) q14 (Rep.reidx (Rep.reidx q6 q7) q11) :); have q36 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                  Finset ρ.1.2) q10 _ s _ (fun i => q8 (q11.run i)) q35 (Rep.reidx q9 q11) :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                  (Transfer.doneClose _ _ q34) _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q10 _ (insert j s) _ (fun i => insert (q5 (q7.run
                                                                                  (q11.run i))) (q8 (q11.run i))) q14 q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q12 q38 q13 :);
                                                                                  have q40 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q39 :); have q41 := (Transfer.tr_eq _ _ _ _ _ _ q13 (Rep.reidx (Rep.reidx q6 q7) q11) :);
                                                                                  have q42 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q10 _ s _ (fun i => q8 (q11.run i)) q14 (Rep.reidx q9 q11) :);
                                                                                  have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q12 q42 q13 :); have q44 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q43 :);
                                                                                  have q45 := (Transfer.tr_iff _ _ _ _ q40 (Transfer.tr_or _ _ _ _ q41 q44) :); have q48 := (fun (q46 : ShelfModel.Sample) => @q0 (q2 (q4.run (q7.run
                                                                                  (q11.run q46)))) (q5 (q7.run (q11.run q46))) (q8 (q11.run q46)) (q12 q46) :); (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q45 q48) :) :);
                                                                                  (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q4) q7) q50 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
                                                                                  (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ I q2 q3 q4))) q52 :) :);
                                                                                  (Transfer.discharge _ _ _ _ _ q3 q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q55 :)
                                                                                exact Transfer.doneClose _ _ q57); clear I s mem_insert i j; intro I j s i); simp

theorem card_le [HFinite I] (s : HFinset I) : card s ≤ hcard I := by
  rw [← card_univ]
  (suffices q0 : ∀ {x4 : Type u}, ∀ (x5 : Finset x4), ∀ [x6 : Finite x4], @LE.le ℕ _ (Finset.card x5) (@Finset.card x4 (@Finset.univ x4 (@Fintype.ofFinite x4 (univ._proof_1 ⟨⟨PUnit.unit, x4⟩, x6⟩)))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q7 := HFinset I
      have q24 := fun (q11 : ShelfModel.Stage) => have q22 := (fun (q12 : ShelfModel.Sample → Type u) (q13 : Rep q11 I q12) => have q20 := (fun (q14 : Reidx q11) (q15 : (i : ShelfModel.Sample) → Finset (q12 (q14.run i)))
        (q16 : Rep q14.stage s q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q12 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q13 q14) :);
        have q18 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q7 _ s _ q15 q17 q16 :); have q19 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Finset.card ρ.2) _ (fixed ℕ) _ q18 (@Transfer.tr_std q14.stage Type ℕ) :);
        (Transfer.doneBase q14.stage _ q19 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q11 _ _ _ _ (@Transfer.Prog.models_push q11 (PUnit.{1}) _ _ _ I _ q12 (@Transfer.Prog.models_empty q11) q13)) q20 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 (Type (u + 1)) (Type u)) q22 :)
      have q42 := fun (q29 : ShelfModel.Stage) => have q40 := (fun (q30 : ShelfModel.Sample → Type u) (q31 : Rep q29 I q30) => have q38 := (fun (q32 : Reidx q29) (q33 : (i : ShelfModel.Sample) → Finset (q30 (q32.run i)))
        (q34 : Rep q32.stage (univ I) q33) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q30 (q32.run i)) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx q31 q32) :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q7 _ (univ I) _ q33 q35 q34 :); have q37 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Finset.card ρ.2) _ (fixed ℕ) _ q36 (@Transfer.tr_std q32.stage Type ℕ) :);
        (Transfer.doneBase q32.stage _ q37 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q29 _ _ _ _ (@Transfer.Prog.models_push q29 (PUnit.{1}) _ _ _ I _ q30 (@Transfer.Prog.models_empty q29) q31)) q38 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 (Type (u + 1)) (Type u)) q40 :)
      let q50 := Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I
      have q57 := fun (q43 : ShelfModel.Stage) => have q55 := (fun (q44 : ShelfModel.Sample → Type u) (q45 : Rep q43 I q44) => have q46 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q43 _ _ _ _
        (@Transfer.Prog.models_push q43 (PUnit.{1}) _ _ _ I _ q44 (@Transfer.Prog.models_empty q43) q45)) :); have q54 := (fun (q47 : Reidx q43) (q48 : ∀ (i : ShelfModel.Sample), Finite (q44 (q47.run i))) =>
        have q49 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q44 (q47.run i)) (@Transfer.Prog.models_empty q47.stage) (Rep.reidx q45 q47) :);
        have q51 := (@Transfer.Prog.models_assumeProof q47.stage ((_ : PUnit.{1}) × Type u) (fun ρ => Finite ρ.2) _ q50 qi1 (fun i => ⟨PUnit.unit, q44 (q47.run i)⟩) q48 q49 :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Finset ρ.2) _ _ q49 :); have q53 := (@Transfer.Prog.fits q47.stage ({ ρ : (_ : PUnit.{1}) × Type u // Finite ρ.2 }) (fun ρ => Finset ρ.1.2) (fun (ρ : { ρ : (_ : PUnit.{1}) × Type u // Finite ρ.2 }) => @Finset.univ ρ.1.2
        (@Fintype.ofFinite ρ.1.2 ρ.2)) (Transfer.Prog.assumeProof ((_ : PUnit.{1}) × Type u) (fun ρ => Finite ρ.2) (HFinite I) q50 qi1) q7 (fun i => ⟨⟨PUnit.unit, q44 (q47.run i)⟩, q48 i⟩) q51 q52 :);
        (Transfer.doneBase q47.stage _ q53 :) :); (Transfer.dischargeProof _ _ _ qi1 _ q46 q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q43 (Type (u + 1)) (Type u)) q55 :)
      have q72 := fun (q1 : ShelfModel.Stage) => have q70 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q68 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset (q2 (q4.run i))) (q6 : Rep q4.stage s q5) =>
        have q8 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ I q2 q3 q4))) :); have q67 := (fun
        (q9 : Reidx q4.stage) (q10 : ∀ (i : ShelfModel.Sample), Finite (q2 (q4.run (q9.run i)))) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run (q9.run i)))
        (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q4) q9) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q7 _ s _ (fun i => q5 (q9.run i)) q25 (Rep.reidx q6 q9) :);
        have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q24) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (card s) _ (fun i => Finset.card (q5 (q9.run i)))
        (@Transfer.Prog.models_empty q9.stage) q27 :); have q58 := (@Transfer.Prog.models_assumeProof q9.stage ((_ : PUnit.{1}) × Type u) (fun ρ => Finite ρ.2) _ q50 qi1 (fun i => ⟨PUnit.unit, q2 (q4.run (q9.run i))⟩) q10 q25 :);
        have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q57) _ q58 :); have q60 := (@Transfer.Prog.models_push q9.stage ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) q7 q50 (univ I) (fun i => ⟨PUnit.unit, q2 (q4.run
        (q9.run i))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (q2 (q4.run (q9.run i))) (Fintype.ofFinite (q2 (q4.run (q9.run i))))) q25 q59 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q42) _ q60 :);
        have q62 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (card (univ I)) _ (fun (i : ShelfModel.Sample) => @Finset.card (q2 (q4.run (q9.run i))) (@Finset.univ (q2 (q4.run (q9.run i))) (Fintype.ofFinite (q2 (q4.run
        (q9.run i)))))) q28 q61 :); have q63 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q62 :); have q65 := (fun (q64 : ShelfModel.Sample) => @q0 _ (q5 (q9.run q64)) (q10 q64) :); (Transfer.doneBase q9.stage _
        (Transfer.finish _ _ q63 q65) :) :); (Transfer.dischargeProof _ _ _ qi1 _ q8 q67 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2
        (@Transfer.Prog.models_empty q1) q3)) q68 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q70 :)
      exact Transfer.doneClose _ _ q72); rename_i qc0; clear I card_le qc0 s; intro I s _)
  let := Fintype.ofFinite I
  exact Finset.card_le_card (Finset.subset_univ _)

end HFinset


namespace HMeasure

def eval (μ : HMeasure I) (f : I ⟶ᵢ ℝˢ) : ℝˢ := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × FMeasure (delta% ρ.2)) × ((delta% (delta% ρ.1).2) → ℝ)) (fun ρ => ℝ) (fun ρ => (delta% (delta% ρ.1).2).eval (delta% ρ.2))
  (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u) × FMeasure (delta% ρ.2)) (fun ρ => (delta% (delta% ρ.1).2) → ℝ) (Arr I (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => FMeasure (delta% ρ.2)) (HMeasure I)
  (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) μ) f) (fixed ℝ) (by
                                                    (set_option backward.isDefEq.respectTransparency false in
                                                     have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q19 := (fun (q4 : Reidx q1)
                                                       (q5 : (i : ShelfModel.Sample) → FMeasure (q2 (q4.run i))) (q6 : Rep q4.stage μ q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _
                                                       (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _
                                                       (fun i => ℝ) q7 (@Transfer.tr_std q4.stage Type ℝ) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q17 := (fun (q10 : Reidx q4.stage)
                                                       (q11 : (i : ShelfModel.Sample) → q2 (q4.run (q10.run i)) → ℝ) (q12 : Rep q10.stage f q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
                                                       (Type u)) _ I _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ =>
                                                       FMeasure ρ.2) (HMeasure I) _ μ _ (fun i => q5 (q10.run i)) q13 (Rep.reidx q6 q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr I
                                                       (fixed ℝ)) _ f _ q11 q14 q12 :); have q16 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.1.2.eval ρ.2) _ (fixed ℝ) _ q15 (@Transfer.tr_std q10.stage Type ℝ) :);
                                                       (Transfer.doneBase q10.stage _ q16 :) :); (Transfer.discharge _ _ (Arr I (fixed ℝ)) _ _ q9 q17 :) :); (Transfer.discharge _ _ (HMeasure I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                                       (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q19 :) :);
                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q21 :)
                                                     exact Transfer.doneClose _ _ q23))
def mass (μ : HMeasure I) : ℝˢ := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type u) × FMeasure (delta% ρ.2)) (fun ρ => ℝ) (fun ρ => FMeasure.mass (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => FMeasure (delta% ρ.2))
  (HMeasure I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) μ) (fixed ℝ) (by
                                      (set_option backward.isDefEq.respectTransparency false in
                                       have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q10 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → FMeasure (q2
                                         (q4.run i))) (q6 : Rep q4.stage μ q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                         (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure I) _ μ _ q5 q7 q6 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => FMeasure.mass ρ.2) _
                                         (fixed ℝ) _ q8 (@Transfer.tr_std q4.stage Type ℝ) :); (Transfer.doneBase q4.stage _ q9 :) :); (Transfer.discharge _ _ (HMeasure I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                         (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q12 :)
                                       exact Transfer.doneClose _ _ q14))
def weight (μ : HMeasure I) (i : I) : ℝˢ := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × FMeasure (delta% ρ.2)) × (delta% (delta% ρ.1).2)) (fun ρ => ℝ) (fun ρ => FMeasure.weight (delta% (delta% ρ.1).2) (delta% ρ.2))
  (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u) × FMeasure (delta% ρ.2)) (fun ρ => (delta% (delta% ρ.1).2)) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => FMeasure (delta% ρ.2)) (HMeasure I)
  (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) μ) i) (fixed ℝ) (by
                                                (set_option backward.isDefEq.respectTransparency false in
                                                 have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q16 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → FMeasure
                                                   (q2 (q4.run i))) (q6 : Rep q4.stage μ q5) => have q14 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run i))) (q9 : Rep q7.stage i q8) =>
                                                   have q10 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx
                                                   (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure I) _ μ _ (fun i => q5 (q7.run i)) q10 (Rep.reidx q6 q7) :);
                                                   have q12 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q8 q11 q9 :); have q13 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => FMeasure.weight ρ.1.2 ρ.2) _ (fixed ℝ) _ q12
                                                   (@Transfer.tr_std q7.stage Type ℝ) :); (Transfer.doneBase q7.stage _ q13 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q4) q14 :) :); (Transfer.discharge _ _ (HMeasure I) _ _
                                                   (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q16 :) :);
                                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q18 :)
                                                 exact Transfer.doneClose _ _ q20))
def supp (μ : HMeasure I) : HFinset I := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type u) × FMeasure (delta% ρ.2)) (fun ρ => Finset (delta% (delta% ρ.1).2)) (fun ρ => FMeasure.supp (delta% ρ.2)) (Transfer.Prog.push
  ((_ : PUnit.{1}) × Type u) (fun ρ => FMeasure (delta% ρ.2)) (HMeasure I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) μ) (HFinset I) (by
                                             (set_option backward.isDefEq.respectTransparency false in
                                              have q15 := fun (q1 : ShelfModel.Stage) => have q13 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q11 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → FMeasure (q2
                                                (q4.run i))) (q6 : Rep q4.stage μ q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run i))
                                                (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure I) _ μ _ q5 q7 q6 :);
                                                have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q7 :); have q10 := (@Transfer.Prog.fits q4.stage ((ρ : (_ : PUnit.{1}) × Type u) × FMeasure ρ.2) (fun ρ => Finset ρ.1.2)
                                                (fun ρ => FMeasure.supp ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => FMeasure ρ.2) (HMeasure I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard
                                                (Type u)) Transfer.Prog.empty I) μ) (HFinset I) (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) q8 q9 :); (Transfer.doneBase q4.stage _ q10 :) :); (Transfer.discharge _ _ (HMeasure I) _ _
                                                (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q11 :) :);
                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q13 :)
                                              exact Transfer.doneClose _ _ q15))

def count (s : HFinset I) : HMeasure I := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type u) × Finset (delta% ρ.2)) (fun ρ => FMeasure (delta% (delta% ρ.1).2)) (fun ρ => FMeasure.count (delta% ρ.2)) (Transfer.Prog.push
  ((_ : PUnit.{1}) × Type u) (fun ρ => Finset (delta% ρ.2)) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) s) (HMeasure I) (by
                                              (set_option backward.isDefEq.respectTransparency false in
                                               have q15 := fun (q1 : ShelfModel.Stage) => have q13 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q11 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset (q2
                                                 (q4.run i))) (q6 : Rep q4.stage s q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run i))
                                                 (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ q5 q7 q6 :);
                                                 have q9 := (Transfer.Prog.rep_readType _ (fun ρ => FMeasure ρ.2) _ _ q7 :); have q10 := (@Transfer.Prog.fits q4.stage ((ρ : (_ : PUnit.{1}) × Type u) × Finset ρ.2) (fun ρ => FMeasure ρ.1.2)
                                                 (fun ρ => FMeasure.count ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard
                                                 (Type u)) Transfer.Prog.empty I) s) (HMeasure I) (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) q8 q9 :); (Transfer.doneBase q4.stage _ q10 :) :); (Transfer.discharge _ _ (HFinset I) _ _
                                                 (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q11 :) :);
                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q13 :)
                                               exact Transfer.doneClose _ _ q15))
def dirac (i : I) : HMeasure I := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type u) × (delta% ρ.2)) (fun ρ => FMeasure (delta% (delta% ρ.1).2)) (fun ρ => FMeasure.dirac (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ =>
  (delta% ρ.2)) I (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) i) (HMeasure I) (by
                                      (set_option backward.isDefEq.respectTransparency false in
                                       have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q11 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2 (q4.run i))
                                         (q6 : Rep q4.stage i q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                         (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) I _ i _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => FMeasure ρ.2) _ _ q7 :);
                                         have q10 := (@Transfer.Prog.fits q4.stage ((ρ : (_ : PUnit.{1}) × Type u) × ρ.2) (fun ρ => FMeasure ρ.1.2) (fun ρ => FMeasure.dirac ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ =>
                                         ρ.2) I (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) i) (HMeasure I) (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) q8 q9 :);
                                         (Transfer.doneBase q4.stage _ q10 :) :); (Transfer.discharge _ _ _ _ _ q3 q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q12 :)
                                       exact Transfer.doneClose _ _ q14))

def map (μ : HMeasure I) (g : I → J) : HMeasure J :=
  Transfer.Prog.read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × FMeasure (delta% (delta% ρ.1).2)) × ((delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2))) (fun ρ => FMeasure (delta% (delta% (delta% ρ.1).1).2)) (fun ρ =>
    FMeasure.map (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × FMeasure (delta% (delta% ρ.1).2)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2)) (Arr I J)
    (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => FMeasure (delta% (delta% ρ.1).2)) (HMeasure I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v))
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) J) μ) (opack g)) (HMeasure J) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q25 := (fun (q4 : ShelfModel.Sample → Type v) (q5 : Rep q1 J q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ q4 q6 q5 :);
         have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q24 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → q4 (q9.run i)) (q11 : Rep q9.stage (opack g) q10) => have q22 := (fun
         (q12 : Reidx q9.stage) (q13 : (i : ShelfModel.Sample) → FMeasure (q2 (q9.run (q12.run i)))) (q14 : Rep q12.stage μ q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2
         (q9.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q9) q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q4 (q9.run
         (q12.run i))) q15 (Rep.reidx (Rep.reidx q5 q9) q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.1.2) (HMeasure I) _ μ _ q13 q16 q14 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2)
         (Arr I J) _ (opack g) _ (fun i => q10 (q12.run i)) q17 (Rep.reidx q11 q12) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q4 (q9.run (q12.run i)))
         (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q5 q9) q12) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => FMeasure ρ.2) _ _ q19 :); have q21 := (@Transfer.Prog.fits q12.stage
         ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × FMeasure ρ.1.2) × (ρ.1.1.2 → ρ.1.2)) (fun ρ => FMeasure ρ.1.1.2) (fun ρ => FMeasure.map ρ.1.2 ρ.2) (Transfer.Prog.push
         ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × FMeasure ρ.1.2) (fun ρ => ρ.1.1.2 → ρ.1.2) (Arr I J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => FMeasure ρ.1.2) (HMeasure I) (Transfer.Prog.push
         ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) J) μ) (opack g)) (HMeasure J) (fun i =>
         ⟨⟨⟨⟨PUnit.unit, q2 (q9.run (q12.run i))⟩, q4 (q9.run (q12.run i))⟩, q13 i⟩, q10 (q12.run i)⟩) q18 q20 :); (Transfer.doneBase q12.stage _ q21 :) :); (Transfer.discharge _ _ (HMeasure I) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
         (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ I q2 q3 q9))) q22 :) :); (Transfer.discharge _ _ (Arr I J) _ _ q8 q24 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q27 :)
       exact Transfer.doneClose _ _ q29))

def bind (μ : HMeasure I) (ν : I → HMeasure J) : HMeasure J :=
  Transfer.Prog.read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × FMeasure (delta% (delta% ρ.1).2)) × ((delta% (delta% (delta% ρ.1).1).2) → FMeasure (delta% (delta% ρ.1).2))) (fun ρ => FMeasure (delta% (delta% (delta% ρ.1).1).2))
    (fun ρ => FMeasure.bind (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × FMeasure (delta% (delta% ρ.1).2)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → FMeasure
    (delta% (delta% ρ.1).2)) (Arr I (HMeasure J)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => FMeasure (delta% (delta% ρ.1).2)) (HMeasure I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v)
    (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) J) μ) (opack ν)) (HMeasure J) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q28 := (fun (q4 : ShelfModel.Sample → Type v) (q5 : Rep q1 J q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ q4
         (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => FMeasure ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ (HMeasure J) _ (fun i =>
         FMeasure (q4 i)) q6 q8 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q26 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → q2 (q11.run i) → FMeasure (q4 (q11.run i)))
         (q13 : Rep q11.stage (opack ν) q12) => have q24 := (fun (q14 : Reidx q11.stage) (q15 : (i : ShelfModel.Sample) → FMeasure (q2 (q11.run (q14.run i)))) (q16 : Rep q14.stage μ q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ =>
         Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q11.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q3 q11) q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type v)
         (GermKit.U.standard (Type v)) _ J _ (fun i => q4 (q11.run (q14.run i))) q17 (Rep.reidx (Rep.reidx q5 q11) q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.1.2) (HMeasure I) _ μ _ q15 q18 q16 :);
         have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → FMeasure ρ.1.2) (Arr I (HMeasure J)) _ (opack ν) _ (fun i => q12 (q14.run i)) q19 (@Rep.reidx _ _ _ _ q12 q13 q14) :); have q21 := (Transfer.Prog.models_push _ (fun ρ =>
         Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q4 (q11.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q5 q11) q14) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ =>
         FMeasure ρ.2) _ _ q21 :); have q23 := (@Transfer.Prog.fits q14.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × FMeasure ρ.1.2) × (ρ.1.1.2 → FMeasure ρ.1.2)) (fun ρ => FMeasure ρ.1.1.2) (fun ρ => FMeasure.bind ρ.1.2 ρ.2)
         (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × FMeasure ρ.1.2) (fun ρ => ρ.1.1.2 → FMeasure ρ.1.2) (Arr I (HMeasure J)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => FMeasure ρ.1.2)
         (HMeasure I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) J) μ) (opack ν))
         (HMeasure J) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q11.run (q14.run i))⟩, q4 (q11.run (q14.run i))⟩, q15 i⟩, q12 (q14.run i)⟩) q20 q22 :); (Transfer.doneBase q14.stage _ q23 :) :); (Transfer.discharge _ _ (HMeasure I) _ _
         (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ I q2 q3 q11))) q24 :) :); (Transfer.discharge _ _ (Arr I
         (HMeasure J)) _ _ q10 q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q30 :)
       exact Transfer.doneClose _ _ q32))

def prod (μ : HMeasure I) (ν : HMeasure J) : HMeasure (I ×ᵢ J) :=
  Transfer.Prog.read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × FMeasure (delta% (delta% ρ.1).2)) × FMeasure (delta% (delta% ρ.1).2)) (fun ρ => FMeasure
    ((delta% (delta% (delta% (delta% ρ.1).1).1).2) × (delta% (delta% (delta% ρ.1).1).2))) (fun ρ => FMeasure.prod (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × FMeasure
    (delta% (delta% ρ.1).2)) (fun ρ => FMeasure (delta% (delta% ρ.1).2)) (HMeasure J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => FMeasure (delta% (delta% ρ.1).2)) (HMeasure I) (Transfer.Prog.push
    ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) J) μ) ν) (HMeasure (ProdObj I J)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q21 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → FMeasure (q2 (q4.run i)))
         (q6 : Rep q4.stage μ q5) => have q7 := (@Transfer.tr_std q4.stage (Type (v + 1)) (Type v) :); have q20 := (fun (q8 : ShelfModel.Sample → Type v) (q9 : Rep q4.stage J q8) => have q18 := (fun (q10 : Reidx q4.stage)
         (q11 : (i : ShelfModel.Sample) → FMeasure (q8 (q10.run i))) (q12 : Rep q10.stage ν q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run (q10.run i)))
         (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q8 (q10.run i)) q13 (Rep.reidx q9 q10) :);
         have q15 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.1.2) (HMeasure I) _ μ _ (fun i => q5 (q10.run i)) q14 (Rep.reidx q6 q10) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.1.2)
         (HMeasure J) _ ν _ q11 q15 q12 :); have q17 := (Transfer.Prog.fits _ (fun ρ => FMeasure (ρ.1.1.1.2 × ρ.1.1.2)) (fun ρ => FMeasure.prod ρ.1.2 ρ.2) _ (HMeasure (ProdObj I J)) _ q16 (@Transfer.Prog.rep_readType _ _ _ _ _
         (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q10.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q14))) :); (Transfer.doneBase q10.stage _ q17 :) :); (Transfer.discharge _ _ (HMeasure J) _ _
         (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ q8 (@Transfer.Prog.models_empty _) q9)) q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ q7 q20 :) :); (Transfer.discharge _ _ (HMeasure I) _ _
         (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q21 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q23 :)
       exact Transfer.doneClose _ _ q25))

def density (μ : HMeasure I) (w : I ⟶ᵢ ℝˢ)
    (h : ∀ i ∈ supp μ, 0 ≤ w i) : HMeasure I :=
  Transfer.Prog.read { ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type u) × FMeasure (delta% ρ.2)) × ((delta% (delta% ρ.1).2) → ℝ) // ∀ i ∈ FMeasure.supp (delta% (delta% ρ.1).2), OfNat.ofNat (nat_lit 0) ≤ (delta% ρ.2) i } (fun
    (ρ : { ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type u) × FMeasure (delta% ρ.2)) × ((delta% (delta% ρ.1).2) → ℝ) // ∀ i ∈ FMeasure.supp (delta% (delta% ρ.1).2), OfNat.ofNat (nat_lit 0) ≤ (delta% ρ.2) i }) => FMeasure
    (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (fun (ρ : { ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type u) × FMeasure (delta% ρ.2)) × ((delta% (delta% ρ.1).2) → ℝ) // ∀ i ∈ FMeasure.supp (delta% (delta% ρ.1).2), OfNat.ofNat
                                                                 (nat_lit 0) ≤ (delta% ρ.2) i }) => FMeasure.density (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact @Subtype.property ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × FMeasure ρ.2) × (ρ.1.2 → ℝ)) (fun ρ =>
         ∀ i ∈ FMeasure.supp ρ.1.2, 0 ≤ ρ.2 i) hpb0))) : ∀ (ρ : { ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type u) × FMeasure (delta% ρ.2)) × ((delta% (delta% ρ.1).2) → ℝ) // ∀ i ∈ FMeasure.supp (delta% (delta% ρ.1).2), OfNat.ofNat (nat_lit 0) ≤ (delta% ρ.2) i }), ∀ i ∈ FMeasure.supp (delta% (delta% (delta% ρ.1).1).2), OfNat.ofNat (nat_lit 0) ≤ (delta% (delta% ρ.1).2) i) ρ)) (Transfer.Prog.assumeProof ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × FMeasure (delta% ρ.2)) × ((delta% (delta% ρ.1).2) → ℝ)) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type u) × FMeasure (delta% ρ.2)) × ((delta% (delta% ρ.1).2) → ℝ)) => ∀ i ∈ FMeasure.supp (delta% (delta% ρ.1).2), OfNat.ofNat (nat_lit 0) ≤ (delta% ρ.2) i) (∀ i ∈ supp μ, OfNat.ofNat (nat_lit 0) ≤ ieval w i) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u) × FMeasure (delta% ρ.2)) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type u) × FMeasure (delta% ρ.2)) => (delta% (delta% ρ.1).2) → ℝ) (Arr I (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun (ρ : (_ : PUnit.{1}) × Type u) => FMeasure (delta% ρ.2)) (HMeasure I) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) μ) w) h) (HMeasure I) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q32 := fun (q18 : ShelfModel.Stage) => have q30 := (fun (q19 : ShelfModel.Sample → Type u) (q20 : Rep q18 I q19) => have q28 := (fun (q21 : Reidx q18) (q22 : (i : ShelfModel.Sample) → FMeasure (q19 (q21.run i)))
         (q23 : Rep q21.stage μ q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q19 (q21.run i)) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx q20 q21) :);
         have q25 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure I) _ μ _ q22 q24 q23 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q24 :); have q27 := (@Transfer.Prog.fits q21.stage
         ((ρ : (_ : PUnit.{1}) × Type u) × FMeasure ρ.2) (fun ρ => Finset ρ.1.2) (fun ρ => FMeasure.supp ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => FMeasure ρ.2) (HMeasure I) (Transfer.Prog.push PUnit.{1} (fun ρ =>
         Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) μ) (HFinset I) (fun i => ⟨⟨PUnit.unit, q19 (q21.run i)⟩, q22 i⟩) q25 q26 :); (Transfer.doneBase q21.stage _ q27 :) :); (Transfer.discharge _ _ (HMeasure I) _ _
         (@Transfer.Prog.rep_readType q18 _ _ _ _ (@Transfer.Prog.models_push q18 (PUnit.{1}) _ _ _ I _ q19 (@Transfer.Prog.models_empty q18) q20)) q28 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 (Type (u + 1)) (Type u)) q30 :)
       have q61 := fun (q1 : ShelfModel.Stage) => have q59 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q57 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → FMeasure (q2 (q4.run i)))
         (q6 : Rep q4.stage μ q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
         have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q7 (@Transfer.tr_std q4.stage Type ℝ) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :);
         have q55 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → q2 (q4.run (q10.run i)) → ℝ) (q12 : Rep q10.stage w q11) => have q44 := (fun (q13 : Obj.El I) (q14 : Reidx q10.stage) (q15 : (i : ShelfModel.Sample) → q2
         (q4.run (q10.run (q14.run i)))) (q16 : Rep q14.stage q13 q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run (q10.run (q14.run i))))
         (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q14) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q32) _ (@Transfer.Prog.models_push _ _ _ _ _ μ _ _ q17
         (@Rep.reidx _ _ _ μ _ (@Rep.reidx _ _ _ μ q5 q6 q10) q14)) :); have q34 := (@Transfer.Prog.models_push q14.stage ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u)
         (GermKit.U.standard (Type u)) Transfer.Prog.empty I) (supp μ) (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run (q14.run i)))⟩) (fun i => FMeasure.supp (q5 (q10.run (q14.run i)))) q17 q33 :); have q35 := (Transfer.Prog.models_push _
         (fun ρ => ρ.1.2) I _ q13 _ q15 q34 q16 :); have q36 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0)
         (@Transfer.Prog.models_empty q14.stage) (@Transfer.tr_std q14.stage ℝ 0) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q17 (@Transfer.tr_std q14.stage Type ℝ) :);
         have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed ℝ)) _ w _ (fun i => q11 (q14.run i)) q38 (Rep.reidx q12 q14) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q13 _ q15 q39 q16 :);
         have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed ℝ) w q13) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (ieval w q13) _ (fun i => q11 (q14.run i) (q15 i)) q37 q41 :);
         have q43 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q42 :); (Transfer.tr_arrow _ _ _ _ q36 q43 :) :); have q45 := (Transfer.tr_all _ _ (fun i => i ∈ supp μ → 0 ≤ ieval w i) (fun i i_1 => i_1 ∈ FMeasure.supp (q5
         (q10.run i)) → 0 ≤ q11 i i_1) (Rep.reidx (Rep.reidx q3 q4) q10) q44 :); have q54 := (fun (q46 : Reidx q10.stage) (q47 : ∀ (i : ShelfModel.Sample), ∀ i_1 ∈ FMeasure.supp (q5 (q10.run (q46.run i))), 0 ≤ q11 (q46.run i) i_1) =>
         have q48 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run (q10.run (q46.run i)))) (@Transfer.Prog.models_empty q46.stage) (Rep.reidx (Rep.reidx
         (Rep.reidx q3 q4) q10) q46) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure I) _ μ _ (fun i => q5 (q10.run (q46.run i))) q48 (Rep.reidx (Rep.reidx q6 q10) q46) :);
         have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr I (fixed ℝ)) _ w _ (fun i => q11 (q46.run i)) q49 (Rep.reidx q12 q46) :); have q51 := (@Transfer.Prog.models_assumeProof q46.stage
         ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × FMeasure ρ.2) × (ρ.1.2 → ℝ)) (fun ρ => ∀ i ∈ FMeasure.supp ρ.1.2, 0 ≤ ρ.2 i) (∀ i ∈ supp μ, 0 ≤ ieval w i) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u) × FMeasure ρ.2) (fun ρ =>
         ρ.1.2 → ℝ) (Arr I (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => FMeasure ρ.2) (HMeasure I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) μ) w) h (fun i =>
         ⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run (q46.run i)))⟩, q5 (q10.run (q46.run i))⟩, q11 (q46.run i)⟩) q47 q50 :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => FMeasure ρ.2) _ _ q48 :); have q53 := (@Transfer.Prog.fits q46.stage
         ({ ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type u) × FMeasure ρ.2) × (ρ.1.2 → ℝ) // ∀ i ∈ FMeasure.supp ρ.1.2, OfNat.ofNat (nat_lit 0) ≤ ρ.2 i }) (fun ρ => FMeasure ρ.1.1.1.2) (fun ρ => FMeasure.density ρ.1.1.2 ρ.1.2 ρ.2)
         (Transfer.Prog.assumeProof ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × FMeasure ρ.2) × (ρ.1.2 → ℝ)) (fun ρ => ∀ i ∈ FMeasure.supp ρ.1.2, 0 ≤ ρ.2 i) (∀ i ∈ supp μ, 0 ≤ ieval w i) (Transfer.Prog.push
         ((ρ : (_ : PUnit.{1}) × Type u) × FMeasure ρ.2) (fun ρ => ρ.1.2 → ℝ) (Arr I (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => FMeasure ρ.2) (HMeasure I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u)
         (GermKit.U.standard (Type u)) Transfer.Prog.empty I) μ) w) h) (HMeasure I) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run (q46.run i)))⟩, q5 (q10.run (q46.run i))⟩, q11 (q46.run i)⟩, q47 i⟩) q51 q52 :);
         (Transfer.doneBase q46.stage _ q53 :) :); (Transfer.dischargeProof _ _ _ h _ q45 q54 :) :); (Transfer.discharge _ _ (Arr I (fixed ℝ)) _ _ q9 q55 :) :); (Transfer.discharge _ _ (HMeasure I) _ _
         (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q57 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q59 :)
       exact Transfer.doneClose _ _ q61))

def normalize (μ : HMeasure I) (h : 0 < mass μ) : HDist I :=
  Transfer.Prog.read { ρ : (ρ : (_ : PUnit.{1}) × Type u) × FMeasure (delta% ρ.2) // OfNat.ofNat (nat_lit 0) < FMeasure.mass (delta% ρ.2) } (fun
    (ρ : { ρ : (ρ : (_ : PUnit.{1}) × Type u) × FMeasure (delta% ρ.2) // OfNat.ofNat (nat_lit 0) < FMeasure.mass (delta% ρ.2) }) => FProb (delta% (delta% (delta% ρ.1).1).2)) (fun
    (ρ : { ρ : (ρ : (_ : PUnit.{1}) × Type u) × FMeasure (delta% ρ.2) // OfNat.ofNat (nat_lit 0) < FMeasure.mass (delta% ρ.2) }) => FMeasure.normalize (delta% (delta% ρ.1).2) (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact @Subtype.property ((ρ : (_ : PUnit.{1}) × Type u) × FMeasure ρ.2) (fun ρ =>
         0 < FMeasure.mass ρ.2) hpb0))) : ∀ (ρ : { ρ : (ρ : (_ : PUnit.{1}) × Type u) × FMeasure (delta% ρ.2) // OfNat.ofNat (nat_lit 0) < FMeasure.mass (delta% ρ.2) }), OfNat.ofNat (nat_lit 0) < FMeasure.mass (delta% (delta% ρ.1).2)) ρ)) (Transfer.Prog.assumeProof ((ρ : (_ : PUnit.{1}) × Type u) × FMeasure (delta% ρ.2)) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type u) × FMeasure (delta% ρ.2)) => OfNat.ofNat (nat_lit 0) < FMeasure.mass (delta% ρ.2)) (OfNat.ofNat (nat_lit 0) < mass μ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun (ρ : (_ : PUnit.{1}) × Type u) => FMeasure (delta% ρ.2)) (HMeasure I) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) μ) h) (HDist I) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q21 := fun (q8 : ShelfModel.Stage) => have q19 := (fun (q9 : ShelfModel.Sample → Type u) (q10 : Rep q8 I q9) => have q17 := (fun (q11 : Reidx q8) (q12 : (i : ShelfModel.Sample) → FMeasure (q9 (q11.run i)))
         (q13 : Rep q11.stage μ q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q9 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q10 q11) :);
         have q15 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure I) _ μ _ q12 q14 q13 :); have q16 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => FMeasure.mass ρ.2) _ (fixed ℝ) _ q15
         (@Transfer.tr_std q11.stage Type ℝ) :); (Transfer.doneBase q11.stage _ q16 :) :); (Transfer.discharge _ _ (HMeasure I) _ _ (@Transfer.Prog.rep_readType q8 _ _ _ _ (@Transfer.Prog.models_push q8 (PUnit.{1}) _ _ _ I _ q9
         (@Transfer.Prog.models_empty q8) q10)) q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 (Type (u + 1)) (Type u)) q19 :)
       have q36 := fun (q1 : ShelfModel.Stage) => have q34 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q32 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → FMeasure (q2 (q4.run i)))
         (q6 : Rep q4.stage μ q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage ℝ 0) :); have q22 := (Transfer.Prog.models_push _
         (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2)
         (HMeasure I) _ μ _ q5 q22 q6 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q21) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (mass μ) _ (fun i => FMeasure.mass
         (q5 i)) q7 q24 :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q25 :); have q31 := (fun (q27 : Reidx q4.stage) (q28 : ∀ (i : ShelfModel.Sample), 0 < FMeasure.mass (q5 (q27.run i))) =>
         have q29 := (@Transfer.Prog.models_assumeProof q27.stage ((ρ : (_ : PUnit.{1}) × Type u) × FMeasure ρ.2) (fun ρ => 0 < FMeasure.mass ρ.2) _ (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => FMeasure ρ.2) (HMeasure I)
         (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) μ) h (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q27.run i))⟩, q5 (q27.run i)⟩) q28 (@Transfer.Prog.models_push _ _ _ _ _ μ _ _
         (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ I _ (Rep.reidx q3 q4) q27)) (@Rep.reidx _ _ _ μ q5 q6 q27)) :); have q30 := (Transfer.Prog.fits _ (fun ρ => FProb ρ.1.1.2)
         (fun ρ => FMeasure.normalize ρ.1.2 ρ.2) _ (HDist I) _ q29 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ I _
         (Rep.reidx q3 q4) q27))) :); (Transfer.doneBase q27.stage _ q30 :) :); (Transfer.dischargeProof _ _ _ h _ q26 q31 :) :); (Transfer.discharge _ _ (HMeasure I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
         (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q34 :)
       exact Transfer.doneClose _ _ q36))


theorem mass_nonneg (μ : HMeasure I) : 0 ≤ mass μ := by (suffices q0 : ∀ {I : Type u} (μ : FMeasure I), 0 ≤ FMeasure.mass μ from (by
                                                            set_option backward.isDefEq.respectTransparency false in
                                                            have q21 := fun (q8 : ShelfModel.Stage) => have q19 := (fun (q9 : ShelfModel.Sample → Type u) (q10 : Rep q8 I q9) => have q17 := (fun (q11 : Reidx q8)
                                                              (q12 : (i : ShelfModel.Sample) → FMeasure (q9 (q11.run i))) (q13 : Rep q11.stage μ q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
                                                              (Type u)) _ I _ (fun i => q9 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q10 q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2)
                                                              (HMeasure I) _ μ _ q12 q14 q13 :); have q16 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => FMeasure.mass ρ.2) _ (fixed ℝ) _ q15 (@Transfer.tr_std q11.stage Type ℝ) :);
                                                              (Transfer.doneBase q11.stage _ q16 :) :); (Transfer.discharge _ _ (HMeasure I) _ _ (@Transfer.Prog.rep_readType q8 _ _ _ _ (@Transfer.Prog.models_push q8 (PUnit.{1}) _ _ _ I _ q9
                                                              (@Transfer.Prog.models_empty q8) q10)) q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 (Type (u + 1)) (Type u)) q19 :)
                                                            have q34 := fun (q1 : ShelfModel.Stage) => have q32 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q30 := (fun (q4 : Reidx q1)
                                                              (q5 : (i : ShelfModel.Sample) → FMeasure (q2 (q4.run i))) (q6 : Rep q4.stage μ q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0)
                                                              (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage ℝ 0) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _
                                                              (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2)
                                                              (HMeasure I) _ μ _ q5 q22 q6 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q21) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                              (fixed ℝ) _ (mass μ) _ (fun i => FMeasure.mass (q5 i)) q7 q24 :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q25 :); have q28 := (fun
                                                              (q27 : ShelfModel.Sample) => @q0 (q2 (q4.run q27)) (q5 q27) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q26 q28) :) :); (Transfer.discharge _ _ (HMeasure I) _ _
                                                              (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q30 :) :);
                                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q32 :)
                                                            exact Transfer.doneClose _ _ q34); clear I mass_nonneg μ; intro I μ); exact μ.mass_nonneg

theorem weight_nonneg (μ : HMeasure I) (i : I) : 0 ≤ weight μ i := by
  (suffices q0 : ∀ {I : Type u} (μ : FMeasure I) (i : I), 0 ≤ FMeasure.weight μ i from (by
      set_option backward.isDefEq.respectTransparency false in
      have q30 := fun (q11 : ShelfModel.Stage) => have q28 := (fun (q12 : ShelfModel.Sample → Type u) (q13 : Rep q11 I q12) => have q26 := (fun (q14 : Reidx q11) (q15 : (i : ShelfModel.Sample) → FMeasure (q12 (q14.run i)))
        (q16 : Rep q14.stage μ q15) => have q24 := (fun (q17 : Reidx q14.stage) (q18 : (i : ShelfModel.Sample) → q12 (q14.run (q17.run i))) (q19 : Rep q17.stage i q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type u)
        (GermKit.U.standard (Type u)) _ I _ (fun i => q12 (q14.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q13 q14) q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2)
        (HMeasure I) _ μ _ (fun i => q15 (q17.run i)) q20 (Rep.reidx q16 q17) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q18 q21 q19 :); have q23 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
        FMeasure.weight ρ.1.2 ρ.2) _ (fixed ℝ) _ q22 (@Transfer.tr_std q17.stage Type ℝ) :); (Transfer.doneBase q17.stage _ q23 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q13 q14) q24 :) :); (Transfer.discharge _ _ (HMeasure I) _ _
        (@Transfer.Prog.rep_readType q11 _ _ _ _ (@Transfer.Prog.models_push q11 (PUnit.{1}) _ _ _ I _ q12 (@Transfer.Prog.models_empty q11) q13)) q26 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 (Type (u + 1)) (Type u)) q28 :)
      have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q43 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → FMeasure (q2 (q4.run i))) (q6 : Rep q4.stage μ q5) =>
        have q41 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run i))) (q9 : Rep q7.stage i q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0)
        (@Transfer.Prog.models_empty q7.stage) (@Transfer.tr_std q7.stage ℝ 0) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run (q7.run i)))
        (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure I) _ μ _ (fun i => q5 (q7.run i)) q31 (Rep.reidx q6 q7) :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q8 q32 q9 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q30) _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
        (weight μ i) _ (fun i => FMeasure.weight (q5 (q7.run i)) (q8 i)) q10 q34 :); have q36 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q35 :); have q39 := (fun (q37 : ShelfModel.Sample) => @q0 (q2 (q4.run (q7.run q37)))
        (q5 (q7.run q37)) (q8 q37) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q36 q39) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q4) q41 :) :); (Transfer.discharge _ _ (HMeasure I) _ _
        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q45 :)
      exact Transfer.doneClose _ _ q47); clear I weight_nonneg μ i; intro I μ i); exact μ.weight_nonneg i

theorem mem_supp {μ : HMeasure I} {i : I} : i ∈ supp μ ↔ 0 < weight μ i := by
  (suffices q0 : ∀ {I : Type u} {μ : FMeasure I} {i : I}, i ∈ FMeasure.supp μ ↔ 0 < FMeasure.weight μ i from (by
      set_option backward.isDefEq.respectTransparency false in
      let q7 := HMeasure I
      have q26 := fun (q12 : ShelfModel.Stage) => have q24 := (fun (q13 : ShelfModel.Sample → Type u) (q14 : Rep q12 I q13) => have q22 := (fun (q15 : Reidx q12) (q16 : (i : ShelfModel.Sample) → FMeasure (q13 (q15.run i)))
        (q17 : Rep q15.stage μ q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q13 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q14 q15) :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q7 _ μ _ q16 q18 q17 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q18 :); have q21 := (@Transfer.Prog.fits q15.stage
        ((ρ : (_ : PUnit.{1}) × Type u) × FMeasure ρ.2) (fun ρ => Finset ρ.1.2) (fun ρ => FMeasure.supp ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => FMeasure ρ.2) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u)
        (GermKit.U.standard (Type u)) Transfer.Prog.empty I) μ) (HFinset I) (fun i => ⟨⟨PUnit.unit, q13 (q15.run i)⟩, q16 i⟩) q19 q20 :); (Transfer.doneBase q15.stage _ q21 :) :); (Transfer.discharge _ _ q7 _ _
        (@Transfer.Prog.rep_readType q12 _ _ _ _ (@Transfer.Prog.models_push q12 (PUnit.{1}) _ _ _ I _ q13 (@Transfer.Prog.models_empty q12) q14)) q22 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 (Type (u + 1)) (Type u)) q24 :)
      have q51 := fun (q32 : ShelfModel.Stage) => have q49 := (fun (q33 : ShelfModel.Sample → Type u) (q34 : Rep q32 I q33) => have q47 := (fun (q35 : Reidx q32) (q36 : (i : ShelfModel.Sample) → FMeasure (q33 (q35.run i)))
        (q37 : Rep q35.stage μ q36) => have q45 := (fun (q38 : Reidx q35.stage) (q39 : (i : ShelfModel.Sample) → q33 (q35.run (q38.run i))) (q40 : Rep q38.stage i q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type u)
        (GermKit.U.standard (Type u)) _ I _ (fun i => q33 (q35.run (q38.run i))) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx (Rep.reidx q34 q35) q38) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q7 _ μ _
        (fun i => q36 (q38.run i)) q41 (Rep.reidx q37 q38) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q39 q42 q40 :); have q44 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => FMeasure.weight ρ.1.2 ρ.2) _
        (fixed ℝ) _ q43 (@Transfer.tr_std q38.stage Type ℝ) :); (Transfer.doneBase q38.stage _ q44 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q34 q35) q45 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q32 _ _ _ _
        (@Transfer.Prog.models_push q32 (PUnit.{1}) _ _ _ I _ q33 (@Transfer.Prog.models_empty q32) q34)) q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 (Type (u + 1)) (Type u)) q49 :)
      have q67 := fun (q1 : ShelfModel.Stage) => have q65 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q63 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → FMeasure (q2 (q4.run i))) (q6 : Rep q4.stage μ q5) =>
        have q61 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → q2 (q4.run (q8.run i))) (q10 : Rep q8.stage i q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2
        (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q26) _ (@Transfer.Prog.models_push _ _ _ q7 _ μ _ _ q11
        (@Rep.reidx _ q7 _ μ q5 q6 q8)) :); have q28 := (@Transfer.Prog.models_push q8.stage ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard
        (Type u)) Transfer.Prog.empty I) (supp μ) (fun i => ⟨PUnit.unit, q2 (q4.run (q8.run i))⟩) (fun i => FMeasure.supp (q5 (q8.run i))) q11 q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q9 q28 q10 :);
        have q30 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q8.stage)
        (@Transfer.tr_std q8.stage ℝ 0) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q7 _ μ _ (fun i => q5 (q8.run i)) q11 (Rep.reidx q6 q8) :); have q53 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2) I _ i _ q9 q52 q10 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q51) _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (weight μ i) _ (fun i => FMeasure.weight (q5
        (q8.run i)) (q9 i)) q31 q54 :); have q56 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q55 :); have q59 := (fun (q57 : ShelfModel.Sample) => @q0 (q2 (q4.run (q8.run q57))) (q5 (q8.run q57)) (q9 q57) :);
        have q60 := (Transfer.finish _ _ (Transfer.tr_iff _ _ _ _ q30 q56) q59 :); (Transfer.doneBase q8.stage _ q60 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q4) q61 :) :); (Transfer.discharge _ _ q7 _ _
        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q65 :)
      exact Transfer.doneClose _ _ q67); clear I mem_supp μ i; intro I μ i); exact μ.mem_supp_iff_pos

theorem exists_mem_supp {μ : HMeasure I} : (∃ i, i ∈ supp μ) ↔ 0 < mass μ := by
  (suffices q0 : ∀ {I : Type u} {μ : FMeasure I}, (∃ i, i ∈ FMeasure.supp μ) ↔ 0 < FMeasure.mass μ from (by
      set_option backward.isDefEq.respectTransparency false in
      let q7 := HMeasure I
      have q27 := fun (q13 : ShelfModel.Stage) => have q25 := (fun (q14 : ShelfModel.Sample → Type u) (q15 : Rep q13 I q14) => have q23 := (fun (q16 : Reidx q13) (q17 : (i : ShelfModel.Sample) → FMeasure (q14 (q16.run i)))
        (q18 : Rep q16.stage μ q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q14 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q15 q16) :);
        have q20 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q7 _ μ _ q17 q19 q18 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q19 :); have q22 := (@Transfer.Prog.fits q16.stage
        ((ρ : (_ : PUnit.{1}) × Type u) × FMeasure ρ.2) (fun ρ => Finset ρ.1.2) (fun ρ => FMeasure.supp ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => FMeasure ρ.2) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u)
        (GermKit.U.standard (Type u)) Transfer.Prog.empty I) μ) (HFinset I) (fun i => ⟨⟨PUnit.unit, q14 (q16.run i)⟩, q17 i⟩) q20 q21 :); (Transfer.doneBase q16.stage _ q22 :) :); (Transfer.discharge _ _ q7 _ _
        (@Transfer.Prog.rep_readType q13 _ _ _ _ (@Transfer.Prog.models_push q13 (PUnit.{1}) _ _ _ I _ q14 (@Transfer.Prog.models_empty q13) q15)) q23 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 (Type (u + 1)) (Type u)) q25 :)
      have q48 := fun (q35 : ShelfModel.Stage) => have q46 := (fun (q36 : ShelfModel.Sample → Type u) (q37 : Rep q35 I q36) => have q44 := (fun (q38 : Reidx q35) (q39 : (i : ShelfModel.Sample) → FMeasure (q36 (q38.run i)))
        (q40 : Rep q38.stage μ q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q36 (q38.run i)) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx q37 q38) :);
        have q42 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q7 _ μ _ q39 q41 q40 :); have q43 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => FMeasure.mass ρ.2) _ (fixed ℝ) _ q42 (@Transfer.tr_std q38.stage Type ℝ) :);
        (Transfer.doneBase q38.stage _ q43 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q35 _ _ _ _ (@Transfer.Prog.models_push q35 (PUnit.{1}) _ _ _ I _ q36 (@Transfer.Prog.models_empty q35) q37)) q44 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 (Type (u + 1)) (Type u)) q46 :)
      have q61 := fun (q1 : ShelfModel.Stage) => have q59 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q57 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → FMeasure (q2 (q4.run i))) (q6 : Rep q4.stage μ q5) =>
        have q32 := (fun (q8 : Obj.El I) (q9 : Reidx q4.stage) (q10 : (i : ShelfModel.Sample) → q2 (q4.run (q9.run i))) (q11 : Rep q9.stage q8 q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
        (Type u)) _ I _ (fun i => q2 (q4.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q4) q9) :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q27) _
        (@Transfer.Prog.models_push _ _ _ q7 _ μ _ _ q12 (@Rep.reidx _ q7 _ μ q5 q6 q9)) :); have q29 := (@Transfer.Prog.models_push q9.stage ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (HFinset I)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) (supp μ) (fun i => ⟨PUnit.unit, q2 (q4.run (q9.run i))⟩) (fun i => FMeasure.supp (q5 (q9.run i))) q12 q28 :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q8 _ q10 q29 q11 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q30 :) :); have q33 := (@Transfer.tr_ex q4.stage I (fun i => q2 (q4.run i)) (fun i =>
        i ∈ supp μ) (fun i i_1 => i_1 ∈ FMeasure.supp (q5 i)) (Rep.reidx q3 q4) q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q4.stage)
        (@Transfer.tr_std q4.stage ℝ 0) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
        have q50 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q7 _ μ _ q5 q49 q6 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q48) _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ (mass μ) _ (fun i => FMeasure.mass (q5 i)) q34 q51 :); have q53 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q52 :); have q55 := (fun (q54 : ShelfModel.Sample) => @q0 (q2 (q4.run q54)) (q5 q54) :);
        have q56 := (Transfer.finish _ _ (Transfer.tr_iff _ _ _ _ q33 q53) q55 :); (Transfer.doneBase q4.stage _ q56 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q57 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q59 :)
      exact Transfer.doneClose _ _ q61); clear I exists_mem_supp μ; intro I μ); exact μ.supp_nonempty_iff

@[simp] theorem mass_count (s : HFinset I) : mass (count s) = HFinset.card s := by
  (suffices q0 : ∀ {I : Type u} (s : Finset I), FMeasure.mass (FMeasure.count s) = Nat.cast (Finset.card s) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q20 := fun (q7 : ShelfModel.Stage) => have q18 := (fun (q8 : ShelfModel.Sample → Type u) (q9 : Rep q7 I q8) => have q16 := (fun (q10 : Reidx q7) (q11 : (i : ShelfModel.Sample) → FMeasure (q8 (q10.run i))) (q12 : Rep q10.stage
        (count s) q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q8 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q9 q10) :);
        have q14 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure I) _ (count s) _ q11 q13 q12 :); have q15 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => FMeasure.mass ρ.2) _ (fixed ℝ) _ q14
        (@Transfer.tr_std q10.stage Type ℝ) :); (Transfer.doneBase q10.stage _ q15 :) :); (Transfer.discharge _ _ (HMeasure I) _ _ (@Transfer.Prog.rep_readType q7 _ _ _ _ (@Transfer.Prog.models_push q7 (PUnit.{1}) _ _ _ I _ q8
        (@Transfer.Prog.models_empty q7) q9)) q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 (Type (u + 1)) (Type u)) q18 :)
      have q36 := fun (q22 : ShelfModel.Stage) => have q34 := (fun (q23 : ShelfModel.Sample → Type u) (q24 : Rep q22 I q23) => have q32 := (fun (q25 : Reidx q22) (q26 : (i : ShelfModel.Sample) → Finset (q23 (q25.run i)))
        (q27 : Rep q25.stage s q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q23 (q25.run i)) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx q24 q25) :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ q26 q28 q27 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => FMeasure ρ.2) _ _ q28 :); have q31 := (@Transfer.Prog.fits q25.stage
        ((ρ : (_ : PUnit.{1}) × Type u) × Finset ρ.2) (fun ρ => FMeasure ρ.1.2) (fun ρ => FMeasure.count ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u)
        (GermKit.U.standard (Type u)) Transfer.Prog.empty I) s) (HMeasure I) (fun i => ⟨⟨PUnit.unit, q23 (q25.run i)⟩, q26 i⟩) q29 q30 :); (Transfer.doneBase q25.stage _ q31 :) :); (Transfer.discharge _ _ (HFinset I) _ _
        (@Transfer.Prog.rep_readType q22 _ _ _ _ (@Transfer.Prog.models_push q22 (PUnit.{1}) _ _ _ I _ q23 (@Transfer.Prog.models_empty q22) q24)) q32 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 (Type (u + 1)) (Type u)) q34 :)
      have q41 := @hnatCast._proof_1 ℝ Real.instNatCast (HFinset.card s)
      have q55 := fun (q42 : ShelfModel.Stage) => have q53 := (fun (q43 : ShelfModel.Sample → Type u) (q44 : Rep q42 I q43) => have q51 := (fun (q45 : Reidx q42) (q46 : (i : ShelfModel.Sample) → Finset (q43 (q45.run i)))
        (q47 : Rep q45.stage s q46) => have q48 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q43 (q45.run i)) (@Transfer.Prog.models_empty q45.stage) (Rep.reidx q44 q45) :);
        have q49 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ q46 q48 q47 :); have q50 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Finset.card ρ.2) _ (fixed ℕ) _ q49 (@Transfer.tr_std q45.stage Type ℕ) :);
        (Transfer.doneBase q45.stage _ q50 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q42 _ _ _ _ (@Transfer.Prog.models_push q42 (PUnit.{1}) _ _ _ I _ q43 (@Transfer.Prog.models_empty q42) q44)) q51 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42 (Type (u + 1)) (Type u)) q53 :)
      have q66 := fun (q1 : ShelfModel.Stage) => have q64 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q62 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset (q2 (q4.run i))) (q6 : Rep q4.stage s q5) =>
        have q21 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q37 := (Transfer.Prog.models_push _ (fun ρ =>
        Finset ρ.2) (HFinset I) _ s _ q5 q21 q6 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q36) _ q37 :); have q39 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Type u) (fun ρ => FMeasure ρ.2)
        (HMeasure I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) (count s) (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i => FMeasure.count (q5 i)) q21 q38 :);
        have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q20) _ q39 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q55) _ q37 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ (HFinset.card s) _ (fun i => Finset.card (q5 i)) (@Transfer.Prog.models_empty q4.stage) q56 :); have q58 := (Transfer.tr_eq _ _ (mass (count s)) (hnatCast (HFinset.card s)) _ _ q40
        (Transfer.Prog.rep_read _ _ _ _ _ q41 _ q57) :); have q60 := (fun (q59 : ShelfModel.Sample) => @q0 (q2 (q4.run q59)) (q5 q59) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q58 q60) :) :); (Transfer.discharge _ _
        (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q62 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q64 :)
      exact Transfer.doneClose _ _ q66); clear I mass_count s; intro I s); simp

@[simp] theorem supp_count (s : HFinset I) : supp (count s) = s := by (suffices q0 : ∀ {I : Type u} (s : Finset I), FMeasure.supp (FMeasure.count s) = s from (by
                                                                          set_option backward.isDefEq.respectTransparency false in
                                                                          have q21 := fun (q7 : ShelfModel.Stage) => have q19 := (fun (q8 : ShelfModel.Sample → Type u) (q9 : Rep q7 I q8) => have q17 := (fun (q10 : Reidx q7)
                                                                            (q11 : (i : ShelfModel.Sample) → FMeasure (q8 (q10.run i))) (q12 : Rep q10.stage (count s) q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type u)
                                                                            (GermKit.U.standard (Type u)) _ I _ (fun i => q8 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q9 q10) :);
                                                                            have q14 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure I) _ (count s) _ q11 q13 q12 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                            Finset ρ.2) _ _ q13 :); have q16 := (@Transfer.Prog.fits q10.stage ((ρ : (_ : PUnit.{1}) × Type u) × FMeasure ρ.2) (fun ρ => Finset ρ.1.2) (fun ρ =>
                                                                            FMeasure.supp ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => FMeasure ρ.2) (HMeasure I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u)
                                                                            (GermKit.U.standard (Type u)) Transfer.Prog.empty I) (count s)) (HFinset I) (fun i => ⟨⟨PUnit.unit, q8 (q10.run i)⟩, q11 i⟩) q14 q15 :);
                                                                            (Transfer.doneBase q10.stage _ q16 :) :); (Transfer.discharge _ _ (HMeasure I) _ _ (@Transfer.Prog.rep_readType q7 _ _ _ _ (@Transfer.Prog.models_push q7
                                                                            (PUnit.{1}) _ _ _ I _ q8 (@Transfer.Prog.models_empty q7) q9)) q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 (Type (u + 1)) (Type u)) q19 :)
                                                                          have q37 := fun (q23 : ShelfModel.Stage) => have q35 := (fun (q24 : ShelfModel.Sample → Type u) (q25 : Rep q23 I q24) => have q33 := (fun (q26 : Reidx q23)
                                                                            (q27 : (i : ShelfModel.Sample) → Finset (q24 (q26.run i))) (q28 : Rep q26.stage s q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type u)
                                                                            (GermKit.U.standard (Type u)) _ I _ (fun i => q24 (q26.run i)) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx q25 q26) :);
                                                                            have q30 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ q27 q29 q28 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                            FMeasure ρ.2) _ _ q29 :); have q32 := (@Transfer.Prog.fits q26.stage ((ρ : (_ : PUnit.{1}) × Type u) × Finset ρ.2) (fun ρ => FMeasure ρ.1.2) (fun ρ =>
                                                                            FMeasure.count ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u)
                                                                            (GermKit.U.standard (Type u)) Transfer.Prog.empty I) s) (HMeasure I) (fun i => ⟨⟨PUnit.unit, q24 (q26.run i)⟩, q27 i⟩) q30 q31 :);
                                                                            (Transfer.doneBase q26.stage _ q32 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q23 _ _ _ _ (@Transfer.Prog.models_push q23
                                                                            (PUnit.{1}) _ _ _ I _ q24 (@Transfer.Prog.models_empty q23) q25)) q33 :) :);
                                                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 (Type (u + 1)) (Type u)) q35 :)
                                                                          have q49 := fun (q1 : ShelfModel.Stage) => have q47 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q45 := (fun (q4 : Reidx q1)
                                                                            (q5 : (i : ShelfModel.Sample) → Finset (q2 (q4.run i))) (q6 : Rep q4.stage s q5) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
                                                                            (Type u)) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2)
                                                                            (HFinset I) _ s _ q5 q22 q6 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q37) _ q38 :);
                                                                            have q40 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Type u) (fun ρ => FMeasure ρ.2) (HMeasure I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u)
                                                                            (GermKit.U.standard (Type u)) Transfer.Prog.empty I) (count s) (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i => FMeasure.count (q5 i)) q22 q39 :);
                                                                            have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q21) _ q40 :); have q43 := (fun (q42 : ShelfModel.Sample) => @q0 (q2 (q4.run q42))
                                                                            (q5 q42) :); have q44 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (supp (count s)) _ _ _ q41 q6) q43 :); (Transfer.doneBase q4.stage _ q44 :) :);
                                                                            (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2
                                                                            (@Transfer.Prog.models_empty q1) q3)) q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q47 :)
                                                                          exact Transfer.doneClose _ _ q49); clear I supp_count s; intro I s); simp

@[simp] theorem mass_dirac (i : I) : mass (dirac i) = 1 := by (suffices q0 : ∀ {I : Type u} (i : I), FMeasure.mass (FMeasure.dirac i) = 1 from (by
                                                                  set_option backward.isDefEq.respectTransparency false in
                                                                  have q20 := fun (q7 : ShelfModel.Stage) => have q18 := (fun (q8 : ShelfModel.Sample → Type u) (q9 : Rep q7 I q8) => have q16 := (fun (q10 : Reidx q7)
                                                                    (q11 : (i : ShelfModel.Sample) → FMeasure (q8 (q10.run i))) (q12 : Rep q10.stage (dirac i) q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type u)
                                                                    (GermKit.U.standard (Type u)) _ I _ (fun i => q8 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q9 q10) :); have q14 := (Transfer.Prog.models_push _
                                                                    (fun ρ => FMeasure ρ.2) (HMeasure I) _ (dirac i) _ q11 q13 q12 :); have q15 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => FMeasure.mass ρ.2) _ (fixed ℝ) _ q14
                                                                    (@Transfer.tr_std q10.stage Type ℝ) :); (Transfer.doneBase q10.stage _ q15 :) :); (Transfer.discharge _ _ (HMeasure I) _ _ (@Transfer.Prog.rep_readType q7 _ _ _ _
                                                                    (@Transfer.Prog.models_push q7 (PUnit.{1}) _ _ _ I _ q8 (@Transfer.Prog.models_empty q7) q9)) q16 :) :);
                                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 (Type (u + 1)) (Type u)) q18 :)
                                                                  have q35 := fun (q22 : ShelfModel.Stage) => have q33 := (fun (q23 : ShelfModel.Sample → Type u) (q24 : Rep q22 I q23) => have q32 := (fun (q25 : Reidx q22)
                                                                    (q26 : (i : ShelfModel.Sample) → q23 (q25.run i)) (q27 : Rep q25.stage i q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
                                                                    (Type u)) _ I _ (fun i => q23 (q25.run i)) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx q24 q25) :); have q29 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                    ρ.2) I _ i _ q26 q28 q27 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => FMeasure ρ.2) _ _ q28 :); have q31 := (@Transfer.Prog.fits q25.stage
                                                                    ((ρ : (_ : PUnit.{1}) × Type u) × ρ.2) (fun ρ => FMeasure ρ.1.2) (fun ρ => FMeasure.dirac ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2) I
                                                                    (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) i) (HMeasure I) (fun i => ⟨⟨PUnit.unit, q23
                                                                    (q25.run i)⟩, q26 i⟩) q29 q30 :); (Transfer.doneBase q25.stage _ q31 :) :); (Transfer.discharge _ _ _ _ _ q24 q32 :) :);
                                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 (Type (u + 1)) (Type u)) q33 :)
                                                                  have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q44 := (fun (q4 : Reidx q1)
                                                                    (q5 : (i : ShelfModel.Sample) → q2 (q4.run i)) (q6 : Rep q4.stage i q5) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _
                                                                    (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) I _ i _ q5 q21 q6 :);
                                                                    have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q35) _ q36 :); have q38 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Type u) (fun ρ =>
                                                                    FMeasure ρ.2) (HMeasure I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) (dirac i) (fun i => ⟨PUnit.unit, q2
                                                                    (q4.run i)⟩) (fun i => FMeasure.dirac (q5 i)) q21 q37 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q20) _ q38 :);
                                                                    have q40 := (Transfer.tr_eq _ _ (mass (dirac i)) _ _ _ q39 (@Transfer.tr_std q4.stage ℝ 1) :); have q42 := (fun (q41 : ShelfModel.Sample) => @q0 (q2 (q4.run q41))
                                                                    (q5 q41) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q40 q42) :) :); (Transfer.discharge _ _ _ _ _ q3 q44 :) :);
                                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q45 :)
                                                                  exact Transfer.doneClose _ _ q47); clear I mass_dirac i; intro I i); simp

@[simp] theorem mass_map (μ : HMeasure I) (g : I → J) : mass (map μ g) = mass μ := by
  (suffices q0 : ∀ {J : Type v} {I : Type u} (μ : FMeasure I) (capture : I → J), FMeasure.mass (FMeasure.map μ capture) = FMeasure.mass μ from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard (Type v)
      let q10 := HMeasure I
      have q30 := fun (q17 : ShelfModel.Stage) => have q28 := (fun (q18 : ShelfModel.Sample → Type v) (q19 : Rep q17 J q18) => have q26 := (fun (q20 : Reidx q17) (q21 : (i : ShelfModel.Sample) → FMeasure (q18 (q20.run i)))
        (q22 : Rep q20.stage (map μ g) q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type v) q4 _ J _ (fun i => q18 (q20.run i)) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx q19 q20) :);
        have q24 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure J) _ (map μ g) _ q21 q23 q22 :); have q25 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => FMeasure.mass ρ.2) _ (fixed ℝ) _ q24
        (@Transfer.tr_std q20.stage Type ℝ) :); (Transfer.doneBase q20.stage _ q25 :) :); (Transfer.discharge _ _ (HMeasure J) _ _ (@Transfer.Prog.rep_readType q17 _ _ _ _ (@Transfer.Prog.models_push q17 (PUnit.{1}) _ q4 _ J _ q18
        (@Transfer.Prog.models_empty q17) q19)) q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 (Type (v + 1)) (Type v)) q28 :)
      have q60 := fun (q32 : ShelfModel.Stage) => have q58 := (fun (q33 : ShelfModel.Sample → Type u) (q34 : Rep q32 I q33) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ q33
        (@Transfer.Prog.models_empty q32) q34 :); have q56 := (fun (q35 : ShelfModel.Sample → Type v) (q36 : Rep q32 J q35) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Type v) q4 _ J _ q35 q37 q36 :);
        have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q38 :); have q55 := (fun (q40 : Reidx q32) (q41 : (i : ShelfModel.Sample) → q33 (q40.run i) → q35 (q40.run i)) (q42 : Rep q40.stage (opack g) q41) =>
        have q53 := (fun (q43 : Reidx q40.stage) (q44 : (i : ShelfModel.Sample) → FMeasure (q33 (q40.run (q43.run i)))) (q45 : Rep q43.stage μ q44) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
        (Type u)) _ I _ (fun i => q33 (q40.run (q43.run i))) (@Transfer.Prog.models_empty q43.stage) (Rep.reidx (Rep.reidx q34 q40) q43) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type v) q4 _ J _ (fun i => q35 (q40.run
        (q43.run i))) q46 (Rep.reidx (Rep.reidx q36 q40) q43) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.1.2) q10 _ μ _ q44 q47 q45 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2) (Arr I J) _
        (opack g) _ (fun i => q41 (q43.run i)) q48 (Rep.reidx q42 q43) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type v) q4 _ J _ (fun i => q35 (q40.run (q43.run i))) (@Transfer.Prog.models_empty q43.stage) (Rep.reidx
        (Rep.reidx q36 q40) q43) :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => FMeasure ρ.2) _ _ q50 :); have q52 := (@Transfer.Prog.fits q43.stage
        ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × FMeasure ρ.1.2) × (ρ.1.1.2 → ρ.1.2)) (fun ρ => FMeasure ρ.1.1.2) (fun ρ => FMeasure.map ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × FMeasure ρ.1.2) (fun ρ => ρ.1.1.2 → ρ.1.2) (Arr I J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => FMeasure ρ.1.2) q10 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) J) μ) (opack g)) (HMeasure J) (fun i => ⟨⟨⟨⟨PUnit.unit, q33 (q40.run
        (q43.run i))⟩, q35 (q40.run (q43.run i))⟩, q44 i⟩, q41 (q43.run i)⟩) q49 q51 :); (Transfer.doneBase q43.stage _ q52 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q32 _ _ I q33 q34 q40))) q53 :) :); (Transfer.discharge _ _ (Arr I J) _ _ q39 q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 (Type (v + 1))
        (Type v)) q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 (Type (u + 1)) (Type u)) q58 :)
      have q81 := fun (q68 : ShelfModel.Stage) => have q79 := (fun (q69 : ShelfModel.Sample → Type u) (q70 : Rep q68 I q69) => have q77 := (fun (q71 : Reidx q68) (q72 : (i : ShelfModel.Sample) → FMeasure (q69 (q71.run i)))
        (q73 : Rep q71.stage μ q72) => have q74 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q69 (q71.run i)) (@Transfer.Prog.models_empty q71.stage) (Rep.reidx q70 q71) :);
        have q75 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q10 _ μ _ q72 q74 q73 :); have q76 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => FMeasure.mass ρ.2) _ (fixed ℝ) _ q75 (@Transfer.tr_std q71.stage Type ℝ) :);
        (Transfer.doneBase q71.stage _ q76 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType q68 _ _ _ _ (@Transfer.Prog.models_push q68 (PUnit.{1}) _ _ _ I _ q69 (@Transfer.Prog.models_empty q68) q70)) q77 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q68 (Type (u + 1)) (Type u)) q79 :)
      have q95 := fun (q1 : ShelfModel.Stage) => have q93 := (fun (q2 : ShelfModel.Sample → Type v) (q3 : Rep q1 J q2) => have q91 := (fun (q5 : ShelfModel.Sample → Type u) (q6 : Rep q1 I q5) => have q89 := (fun (q7 : Reidx q1)
        (q8 : (i : ShelfModel.Sample) → FMeasure (q5 (q7.run i))) (q9 : Rep q7.stage μ q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q5 (q7.run i))
        (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q6 q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type v) q4 _ J _ (fun i => q2 (q7.run i)) q11 (Rep.reidx q3 q7) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q12 :); have q88 := (fun (q14 : Reidx q7.stage) (q15 : (i : ShelfModel.Sample) → q5 (q7.run (q14.run i)) → q2 (q7.run (q14.run i))) (q16 : Rep q14.stage (opack g) q15) => have q31 := (Transfer.Prog.models_push _
        (fun ρ => Type v) q4 _ J _ (fun i => q2 (q7.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q3 q7) q14) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
        (Type u)) _ I _ (fun i => q5 (q7.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q6 q7) q14) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type v) q4 _ J _ (fun i => q2 (q7.run
        (q14.run i))) q61 (Rep.reidx (Rep.reidx q3 q7) q14) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.1.2) q10 _ μ _ (fun i => q8 (q14.run i)) q62 (Rep.reidx q9 q14) :); have q64 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2 → ρ.1.2) (Arr I J) _ (opack g) _ q15 q63 q16 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q60) _ q64 :); have q66 := (@Transfer.Prog.models_push q14.stage ((_ : PUnit.{1}) × Type v)
        (fun ρ => FMeasure ρ.2) (HMeasure J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) q4 Transfer.Prog.empty J) (map μ g) (fun i => ⟨PUnit.unit, q2 (q7.run (q14.run i))⟩) (fun i => FMeasure.map (q8 (q14.run i)) (q15 i)) q31 q65 :);
        have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q30) _ q66 :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q81) _ (@Transfer.Prog.models_push _ _ _ q10 _ μ _ _ q61
        (Rep.reidx q9 q14)) :); have q83 := (Transfer.tr_eq _ _ (mass (map μ g)) (mass μ) _ _ q67 q82 :); have q86 := (fun (q84 : ShelfModel.Sample) => @q0 (q2 (q7.run (q14.run q84))) (q5 (q7.run (q14.run q84))) (q8 (q14.run q84))
        (q15 q84) :); (Transfer.doneBase q14.stage _ (Transfer.finish _ _ q83 q86) :) :); (Transfer.discharge _ _ (Arr I J) _ _ q13 q88 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q5 (@Transfer.Prog.models_empty q1) q6)) q89 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q91 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) q93 :)
      exact Transfer.doneClose _ _ q95); clear I J mass_map μ g; intro J I μ capture); simp

@[simp] theorem mass_prod (μ : HMeasure I) (ν : HMeasure J) :
    mass (prod μ ν) = mass μ * mass ν := by (suffices q0 : ∀ {I : Type u} {J : Type v} (μ : FMeasure I) (ν : FMeasure J), FMeasure.mass (FMeasure.prod μ ν) = FMeasure.mass μ * FMeasure.mass ν from (by
                                                set_option backward.isDefEq.respectTransparency false in
                                                let q12 := HMeasure J
                                                let q20 := HMeasure (ProdObj I J)
                                                have q27 := fun (q13 : ShelfModel.Stage) => have q14 := (@Transfer.tr_std q13 (Type ((max v u) + 1)) (Type (max v u)) :); have q26 := (fun (q15 : ShelfModel.Sample → Type (max v u))
                                                  (q16 : Rep q13 (ProdObj I J) q15) => have q24 := (fun (q17 : Reidx q13) (q18 : (i : ShelfModel.Sample) → FMeasure (q15 (q17.run i))) (q19 : Rep q17.stage (prod μ ν) q18) =>
                                                  have q21 := (Transfer.Prog.models_push _ (fun ρ => Type (max v u)) (GermKit.U.standard (Type (max v u))) _ (ProdObj I J) _ (fun i => q15 (q17.run i)) (@Transfer.Prog.models_empty q17.stage)
                                                  (Rep.reidx q16 q17) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q20 _ (prod μ ν) _ q18 q21 q19 :); have q23 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
                                                  FMeasure.mass ρ.2) _ (fixed ℝ) _ q22 (@Transfer.tr_std q17.stage Type ℝ) :); (Transfer.doneBase q17.stage _ q23 :) :); (Transfer.discharge _ _ q20 _ _
                                                  (@Transfer.Prog.rep_readType q13 _ _ _ _ (@Transfer.Prog.models_push q13 (PUnit.{1}) _ _ _ _ _ q15 (@Transfer.Prog.models_empty q13) q16)) q24 :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ q14 q26 :)
                                                have q56 := fun (q32 : ShelfModel.Stage) => have q54 := (fun (q33 : ShelfModel.Sample → Type u) (q34 : Rep q32 I q33) => have q52 := (fun (q35 : Reidx q32)
                                                  (q36 : (i : ShelfModel.Sample) → FMeasure (q33 (q35.run i))) (q37 : Rep q35.stage μ q36) => have q38 := (@Transfer.tr_std q35.stage (Type (v + 1)) (Type v) :); have q51 := (fun
                                                  (q39 : ShelfModel.Sample → Type v) (q40 : Rep q35.stage J q39) => have q49 := (fun (q41 : Reidx q35.stage) (q42 : (i : ShelfModel.Sample) → FMeasure (q39 (q41.run i)))
                                                  (q43 : Rep q41.stage ν q42) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q33 (q35.run (q41.run i)))
                                                  (@Transfer.Prog.models_empty q41.stage) (Rep.reidx (Rep.reidx q34 q35) q41) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q39
                                                  (q41.run i)) q44 (Rep.reidx q40 q41) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.1.2) (HMeasure I) _ μ _ (fun i => q36 (q41.run i)) q45 (Rep.reidx q37 q41) :);
                                                  have q47 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.1.2) q12 _ ν _ q42 q46 q43 :); have q48 := (Transfer.Prog.fits _ (fun ρ => FMeasure (ρ.1.1.1.2 × ρ.1.1.2)) (fun ρ =>
                                                  FMeasure.prod ρ.1.2 ρ.2) _ q20 _ q47 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q41.stage)
                                                  (@Transfer.Prog.rep_readType _ _ _ _ _ q45))) :); (Transfer.doneBase q41.stage _ q48 :) :); (Transfer.discharge _ _ q12 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
                                                  (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ q39 (@Transfer.Prog.models_empty _) q40)) q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ q38 q51 :) :); (Transfer.discharge _ _
                                                  (HMeasure I) _ _ (@Transfer.Prog.rep_readType q32 _ _ _ _ (@Transfer.Prog.models_push q32 (PUnit.{1}) _ _ _ I _ q33 (@Transfer.Prog.models_empty q32) q34)) q52 :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 (Type (u + 1)) (Type u)) q54 :)
                                                have q62 := @instMulHy._proof_1 ℝ Real.instMul (mass μ) (mass ν)
                                                have q76 := fun (q63 : ShelfModel.Stage) => have q74 := (fun (q64 : ShelfModel.Sample → Type u) (q65 : Rep q63 I q64) => have q72 := (fun (q66 : Reidx q63)
                                                  (q67 : (i : ShelfModel.Sample) → FMeasure (q64 (q66.run i))) (q68 : Rep q66.stage μ q67) => have q69 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _
                                                  (fun i => q64 (q66.run i)) (@Transfer.Prog.models_empty q66.stage) (Rep.reidx q65 q66) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure I) _ μ _ q67 q69 q68 :);
                                                  have q71 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => FMeasure.mass ρ.2) _ (fixed ℝ) _ q70 (@Transfer.tr_std q66.stage Type ℝ) :); (Transfer.doneBase q66.stage _ q71 :) :);
                                                  (Transfer.discharge _ _ (HMeasure I) _ _ (@Transfer.Prog.rep_readType q63 _ _ _ _ (@Transfer.Prog.models_push q63 (PUnit.{1}) _ _ _ I _ q64 (@Transfer.Prog.models_empty q63) q65)) q72 :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q63 (Type (u + 1)) (Type u)) q74 :)
                                                have q92 := fun (q79 : ShelfModel.Stage) => have q90 := (fun (q80 : ShelfModel.Sample → Type v) (q81 : Rep q79 J q80) => have q88 := (fun (q82 : Reidx q79)
                                                  (q83 : (i : ShelfModel.Sample) → FMeasure (q80 (q82.run i))) (q84 : Rep q82.stage ν q83) => have q85 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _
                                                  (fun i => q80 (q82.run i)) (@Transfer.Prog.models_empty q82.stage) (Rep.reidx q81 q82) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q12 _ ν _ q83 q85 q84 :);
                                                  have q87 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => FMeasure.mass ρ.2) _ (fixed ℝ) _ q86 (@Transfer.tr_std q82.stage Type ℝ) :); (Transfer.doneBase q82.stage _ q87 :) :);
                                                  (Transfer.discharge _ _ q12 _ _ (@Transfer.Prog.rep_readType q79 _ _ _ _ (@Transfer.Prog.models_push q79 (PUnit.{1}) _ _ _ J _ q80 (@Transfer.Prog.models_empty q79) q81)) q88 :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q79 (Type (v + 1)) (Type v)) q90 :)
                                                have q110 := fun (q1 : ShelfModel.Stage) => have q108 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q106 := (fun (q4 : ShelfModel.Sample → Type v) (q5 : Rep q1 J q4) =>
                                                  have q104 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → FMeasure (q2 (q6.run i))) (q8 : Rep q6.stage μ q7) => have q102 := (fun (q9 : Reidx q6.stage)
                                                  (q10 : (i : ShelfModel.Sample) → FMeasure (q4 (q6.run (q9.run i)))) (q11 : Rep q9.stage ν q10) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
                                                  (Type u)) _ I _ (fun i => q2 (q6.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q6) q9) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type v)
                                                  (GermKit.U.standard (Type v)) _ J _ (fun i => q4 (q6.run (q9.run i))) q28 (Rep.reidx (Rep.reidx q5 q6) q9) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q29 :);
                                                  have q31 := (Transfer.Prog.models_push _ (fun ρ => Type (max v u)) (GermKit.U.standard (Type (max v u))) _ (ProdObj I J) _ (fun i => q2 (q6.run (q9.run i)) × q4 (q6.run (q9.run i)))
                                                  (@Transfer.Prog.models_empty q9.stage) q30 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.1.2) (HMeasure I) _ μ _ (fun i => q7 (q9.run i)) q29 (Rep.reidx q8 q9) :);
                                                  have q58 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.1.2) q12 _ ν _ q10 q57 q11 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q56) _ q58 :);
                                                  have q60 := (@Transfer.Prog.models_push q9.stage ((_ : PUnit.{1}) × Type (max v u)) (fun ρ => FMeasure ρ.2) q20 (Transfer.Prog.push PUnit.{1} (fun ρ => Type (max v u)) (GermKit.U.standard
                                                  (Type (max v u))) Transfer.Prog.empty (ProdObj I J)) (prod μ ν) (fun i => ⟨PUnit.unit, q2 (q6.run (q9.run i)) × q4 (q6.run (q9.run i))⟩) (fun i => FMeasure.prod (q7 (q9.run i))
                                                  (q10 i)) q31 q59 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q27) _ q60 :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q76) _
                                                  (@Transfer.Prog.models_push _ _ _ _ _ μ _ _ q28 (Rep.reidx q8 q9)) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (mass μ) _ (fun i => FMeasure.mass (q7 (q9.run i)))
                                                  (@Transfer.Prog.models_empty q9.stage) q77 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q4 (q6.run (q9.run i)))
                                                  (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q5 q6) q9) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q12 _ ν _ q10 q93 q11 :);
                                                  have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q92) _ q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (mass ν) _ (fun i => FMeasure.mass
                                                  (q10 i)) q78 q95 :); have q97 := (Transfer.tr_eq _ _ (mass (prod μ ν)) _ _ _ q61 (Transfer.Prog.rep_read _ _ _ _ _ q62 _ q96) :); have q100 := (fun (q98 : ShelfModel.Sample) => @q0 (q2
                                                  (q6.run (q9.run q98))) (q4 (q6.run (q9.run q98))) (q7 (q9.run q98)) (q10 q98) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q97 q100) :) :); (Transfer.discharge _ _ q12 _ _
                                                  (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ J q4 q5 q6))) q102 :) :);
                                                  (Transfer.discharge _ _ (HMeasure I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q104 :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) q106 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q108 :)
                                                exact Transfer.doneClose _ _ q110); clear I J mass_prod μ ν; intro I J μ ν); simp

end HMeasure

open HMeasure


namespace HDist

def measure (P : HDist I) : HMeasure I := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type u) × FProb (delta% ρ.2)) (fun ρ => FMeasure (delta% (delta% ρ.1).2)) (fun ρ => (delta% ρ.2).toFMeasure) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u)
  (fun ρ => FProb (delta% ρ.2)) (HDist I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) P) (HMeasure I) (by
                                              (set_option backward.isDefEq.respectTransparency false in
                                               have q15 := fun (q1 : ShelfModel.Stage) => have q13 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q11 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → FProb (q2
                                                 (q4.run i))) (q6 : Rep q4.stage P q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run i))
                                                 (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => FProb ρ.2) (HDist I) _ P _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _
                                                 (fun ρ => FMeasure ρ.2) _ _ q7 :); have q10 := (@Transfer.Prog.fits q4.stage ((ρ : (_ : PUnit.{1}) × Type u) × FProb ρ.2) (fun ρ => FMeasure ρ.1.2) (fun ρ => ρ.2.toFMeasure)
                                                 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => FProb ρ.2) (HDist I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) P)
                                                 (HMeasure I) (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) q8 q9 :); (Transfer.doneBase q4.stage _ q10 :) :); (Transfer.discharge _ _ (HDist I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                                 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q11 :) :);
                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q13 :)
                                               exact Transfer.doneClose _ _ q15))

@[simp] theorem mass_eq (P : HDist I) : mass (measure P) = 1 := by (suffices q0 : ∀ {I : Type u} (P : FProb I), FMeasure.mass P.toFMeasure = 1 from (by
                                                                       set_option backward.isDefEq.respectTransparency false in
                                                                       have q20 := fun (q7 : ShelfModel.Stage) => have q18 := (fun (q8 : ShelfModel.Sample → Type u) (q9 : Rep q7 I q8) => have q16 := (fun (q10 : Reidx q7)
                                                                         (q11 : (i : ShelfModel.Sample) → FMeasure (q8 (q10.run i))) (q12 : Rep q10.stage (measure P) q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type u)
                                                                         (GermKit.U.standard (Type u)) _ I _ (fun i => q8 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q9 q10) :); have q14 := (Transfer.Prog.models_push _
                                                                         (fun ρ => FMeasure ρ.2) (HMeasure I) _ (measure P) _ q11 q13 q12 :); have q15 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => FMeasure.mass ρ.2) _ (fixed ℝ) _ q14
                                                                         (@Transfer.tr_std q10.stage Type ℝ) :); (Transfer.doneBase q10.stage _ q15 :) :); (Transfer.discharge _ _ (HMeasure I) _ _ (@Transfer.Prog.rep_readType q7 _ _ _ _
                                                                         (@Transfer.Prog.models_push q7 (PUnit.{1}) _ _ _ I _ q8 (@Transfer.Prog.models_empty q7) q9)) q16 :) :);
                                                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 (Type (u + 1)) (Type u)) q18 :)
                                                                       have q36 := fun (q22 : ShelfModel.Stage) => have q34 := (fun (q23 : ShelfModel.Sample → Type u) (q24 : Rep q22 I q23) => have q32 := (fun (q25 : Reidx q22)
                                                                         (q26 : (i : ShelfModel.Sample) → FProb (q23 (q25.run i))) (q27 : Rep q25.stage P q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
                                                                         (Type u)) _ I _ (fun i => q23 (q25.run i)) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx q24 q25) :); have q29 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                         FProb ρ.2) (HDist I) _ P _ q26 q28 q27 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => FMeasure ρ.2) _ _ q28 :); have q31 := (@Transfer.Prog.fits q25.stage
                                                                         ((ρ : (_ : PUnit.{1}) × Type u) × FProb ρ.2) (fun ρ => FMeasure ρ.1.2) (fun ρ => ρ.2.toFMeasure) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => FProb ρ.2)
                                                                         (HDist I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) P) (HMeasure I) (fun i => ⟨⟨PUnit.unit, q23
                                                                         (q25.run i)⟩, q26 i⟩) q29 q30 :); (Transfer.doneBase q25.stage _ q31 :) :); (Transfer.discharge _ _ (HDist I) _ _ (@Transfer.Prog.rep_readType q22 _ _ _ _
                                                                         (@Transfer.Prog.models_push q22 (PUnit.{1}) _ _ _ I _ q23 (@Transfer.Prog.models_empty q22) q24)) q32 :) :);
                                                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 (Type (u + 1)) (Type u)) q34 :)
                                                                       have q49 := fun (q1 : ShelfModel.Stage) => have q47 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q45 := (fun (q4 : Reidx q1)
                                                                         (q5 : (i : ShelfModel.Sample) → FProb (q2 (q4.run i))) (q6 : Rep q4.stage P q5) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
                                                                         (Type u)) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => FProb ρ.2)
                                                                         (HDist I) _ P _ q5 q21 q6 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q36) _ q37 :); have q39 := (@Transfer.Prog.models_push q4.stage
                                                                         ((_ : PUnit.{1}) × Type u) (fun ρ => FMeasure ρ.2) (HMeasure I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I)
                                                                         (measure P) (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i => (q5 i).toFMeasure) q21 q38 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                         (Transfer.doneClose _ _ q20) _ q39 :); have q41 := (Transfer.tr_eq _ _ (mass (measure P)) _ _ _ q40 (@Transfer.tr_std q4.stage ℝ 1) :); have q43 := (fun
                                                                         (q42 : ShelfModel.Sample) => @q0 (q2 (q4.run q42)) (q5 q42) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q41 q43) :) :); (Transfer.discharge _ _
                                                                         (HDist I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q45 :) :);
                                                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q47 :)
                                                                       exact Transfer.doneClose _ _ q49); clear I mass_eq P; intro I P); simp

theorem exists_mem (P : HDist I) : ∃ i, i ∈ supp (measure P) := by simp [exists_mem_supp]

theorem nonempty (P : HDist I) : Nonempty I :=
  ⟨(exists_mem P).choose⟩

theorem measure_inj {P Q : HDist I} : measure P = measure Q → P = Q := by
  (suffices q0 : ∀ {I : Type u} {P Q : FProb I}, P.toFMeasure = Q.toFMeasure → P = Q from (by
      set_option backward.isDefEq.respectTransparency false in
      have q24 := fun (q10 : ShelfModel.Stage) => have q22 := (fun (q11 : ShelfModel.Sample → Type u) (q12 : Rep q10 I q11) => have q20 := (fun (q13 : Reidx q10) (q14 : (i : ShelfModel.Sample) → FProb (q11 (q13.run i)))
        (q15 : Rep q13.stage P q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q11 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q12 q13) :);
        have q17 := (Transfer.Prog.models_push _ (fun ρ => FProb ρ.2) (HDist I) _ P _ q14 q16 q15 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => FMeasure ρ.2) _ _ q16 :); have q19 := (@Transfer.Prog.fits q13.stage
        ((ρ : (_ : PUnit.{1}) × Type u) × FProb ρ.2) (fun ρ => FMeasure ρ.1.2) (fun ρ => ρ.2.toFMeasure) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => FProb ρ.2) (HDist I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u)
        (GermKit.U.standard (Type u)) Transfer.Prog.empty I) P) (HMeasure I) (fun i => ⟨⟨PUnit.unit, q11 (q13.run i)⟩, q14 i⟩) q17 q18 :); (Transfer.doneBase q13.stage _ q19 :) :); (Transfer.discharge _ _ (HDist I) _ _
        (@Transfer.Prog.rep_readType q10 _ _ _ _ (@Transfer.Prog.models_push q10 (PUnit.{1}) _ _ _ I _ q11 (@Transfer.Prog.models_empty q10) q12)) q20 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type (u + 1)) (Type u)) q22 :)
      have q42 := fun (q28 : ShelfModel.Stage) => have q40 := (fun (q29 : ShelfModel.Sample → Type u) (q30 : Rep q28 I q29) => have q38 := (fun (q31 : Reidx q28) (q32 : (i : ShelfModel.Sample) → FProb (q29 (q31.run i)))
        (q33 : Rep q31.stage Q q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q29 (q31.run i)) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx q30 q31) :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => FProb ρ.2) (HDist I) _ Q _ q32 q34 q33 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => FMeasure ρ.2) _ _ q34 :); have q37 := (@Transfer.Prog.fits q31.stage
        ((ρ : (_ : PUnit.{1}) × Type u) × FProb ρ.2) (fun ρ => FMeasure ρ.1.2) (fun ρ => ρ.2.toFMeasure) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => FProb ρ.2) (HDist I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u)
        (GermKit.U.standard (Type u)) Transfer.Prog.empty I) Q) (HMeasure I) (fun i => ⟨⟨PUnit.unit, q29 (q31.run i)⟩, q32 i⟩) q35 q36 :); (Transfer.doneBase q31.stage _ q37 :) :); (Transfer.discharge _ _ (HDist I) _ _
        (@Transfer.Prog.rep_readType q28 _ _ _ _ (@Transfer.Prog.models_push q28 (PUnit.{1}) _ _ _ I _ q29 (@Transfer.Prog.models_empty q28) q30)) q38 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 (Type (u + 1)) (Type u)) q40 :)
      have q57 := fun (q1 : ShelfModel.Stage) => have q55 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q53 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → FProb (q2 (q4.run i))) (q6 : Rep q4.stage P q5) =>
        have q51 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → FProb (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage Q q8) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _
        (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => FProb ρ.2) (HDist I) _ P _ (fun i => q5 (q7.run i)) q25
        (Rep.reidx q6 q7) :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q24) _ q26 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => FProb ρ.2) (HDist I) _ Q _ q8 q25 q9 :);
        have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q42) _ q43 :); have q45 := (Transfer.tr_eq _ _ (measure P) (measure Q) _ _ q27 q44 :); have q46 := (Transfer.tr_arrow _ _ _ _ q45 (Transfer.tr_eq _ _ _ _ _ _
        (Rep.reidx q6 q7) q9) :); have q49 := (fun (q47 : ShelfModel.Sample) => @q0 (q2 (q4.run (q7.run q47))) (q5 (q7.run q47)) (q8 q47) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q46 q49) :) :); (Transfer.discharge _ _
        (HDist I) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ I q2 q3 q4))) q51 :) :); (Transfer.discharge _ _ (HDist I) _ _
        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q55 :)
      exact Transfer.doneClose _ _ q57); clear I measure_inj P Q; intro I P Q); cases P; cases Q; exact fun e => FProb.mk.injEq .. |>.mpr e

def mk (μ : HMeasure I) (h : mass μ = 1) : HDist I := @Transfer.Prog.read ({ ρ : (ρ : (_ : PUnit.{1}) × Type u) × FMeasure (delta% ρ.2) // FMeasure.mass (delta% ρ.2) = OfNat.ofNat (nat_lit 1) }) (fun ρ => FProb
  (delta% (delta% (delta% ρ.1).1).2)) (fun (ρ : { ρ : (ρ : (_ : PUnit.{1}) × Type u) × FMeasure (delta% ρ.2) // FMeasure.mass (delta% ρ.2) = OfNat.ofNat (nat_lit 1) }) => @FProb.mk (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)
  (((fun hpb0 => (by
                                                          (set_option backward.isDefEq.respectTransparency false in
                                                           exact @Subtype.property ((ρ : (_ : PUnit.{1}) × Type u) × FMeasure ρ.2) (fun ρ =>
                                                             FMeasure.mass ρ.2 = 1) hpb0))) : ∀ (ρ : { ρ : (ρ : (_ : PUnit.{1}) × Type u) × FMeasure (delta% ρ.2) // FMeasure.mass (delta% ρ.2) = OfNat.ofNat (nat_lit 1) }), FMeasure.mass (delta% (delta% ρ.1).2) = OfNat.ofNat (nat_lit 1)) ρ)) (Transfer.Prog.assumeProof ((ρ : (_ : PUnit.{1}) × Type u) × FMeasure (delta% ρ.2)) (fun ρ => FMeasure.mass (delta% ρ.2) = 1) (mass μ = 1) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => FMeasure (delta% ρ.2)) (HMeasure I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) μ) h) (HDist I) (by
                                                          (set_option backward.isDefEq.respectTransparency false in
                                                           have q20 := fun (q7 : ShelfModel.Stage) => have q18 := (fun (q8 : ShelfModel.Sample → Type u) (q9 : Rep q7 I q8) => have q16 := (fun (q10 : Reidx q7)
                                                             (q11 : (i : ShelfModel.Sample) → FMeasure (q8 (q10.run i))) (q12 : Rep q10.stage μ q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
                                                             (Type u)) _ I _ (fun i => q8 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q9 q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2)
                                                             (HMeasure I) _ μ _ q11 q13 q12 :); have q15 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => FMeasure.mass ρ.2) _ (fixed ℝ) _ q14 (@Transfer.tr_std q10.stage Type ℝ) :);
                                                             (Transfer.doneBase q10.stage _ q15 :) :); (Transfer.discharge _ _ (HMeasure I) _ _ (@Transfer.Prog.rep_readType q7 _ _ _ _ (@Transfer.Prog.models_push q7 (PUnit.{1}) _ _ _ I _ q8
                                                             (@Transfer.Prog.models_empty q7) q9)) q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 (Type (u + 1)) (Type u)) q18 :)
                                                           have q34 := fun (q1 : ShelfModel.Stage) => have q32 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q30 := (fun (q4 : Reidx q1)
                                                             (q5 : (i : ShelfModel.Sample) → FMeasure (q2 (q4.run i))) (q6 : Rep q4.stage μ q5) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
                                                             (Type u)) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2)
                                                             (HMeasure I) _ μ _ q5 q21 q6 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q20) _ q22 :); have q24 := (Transfer.tr_eq _ _ (mass μ) _ _ _ q23
                                                             (@Transfer.tr_std q4.stage ℝ 1) :); have q29 := (fun (q25 : Reidx q4.stage) (q26 : ∀ (i : ShelfModel.Sample), FMeasure.mass (q5 (q25.run i)) = 1) =>
                                                             have q27 := (@Transfer.Prog.models_assumeProof q25.stage ((ρ : (_ : PUnit.{1}) × Type u) × FMeasure ρ.2) (fun ρ => FMeasure.mass ρ.2 = 1) (mass μ = 1) (Transfer.Prog.push
                                                             ((_ : PUnit.{1}) × Type u) (fun ρ => FMeasure ρ.2) (HMeasure I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) μ) h (fun i =>
                                                             ⟨⟨PUnit.unit, q2 (q4.run (q25.run i))⟩, q5 (q25.run i)⟩) q26 (@Transfer.Prog.models_push _ _ _ _ _ μ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _
                                                             (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ I _ (Rep.reidx q3 q4) q25)) (@Rep.reidx _ _ _ μ q5 q6 q25)) :); have q28 := (Transfer.Prog.fits _ (fun ρ => FProb ρ.1.1.2)
                                                             (fun ρ => { toFMeasure := ρ.1.2, mass_eq_one := ρ.2 }) _ (HDist I) _ q27 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _
                                                             (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ I _ (Rep.reidx q3 q4) q25))) :); (Transfer.doneBase q25.stage _ q28 :) :); (Transfer.dischargeProof _ _ _ h _ q24 q29 :) :);
                                                             (Transfer.discharge _ _ (HMeasure I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2
                                                             (@Transfer.Prog.models_empty q1) q3)) q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q32 :)
                                                           exact Transfer.doneClose _ _ q34))

def uniform (s : HFinset I) (h : ∃ i, i ∈ s) : HDist I :=
  Transfer.Prog.read { ρ : (ρ : (_ : PUnit.{1}) × Type u) × Finset (delta% ρ.2) // ∃ (i : (delta% (delta% ρ.1).2)), i ∈ (delta% ρ.2) } (fun
    (ρ : { ρ : (ρ : (_ : PUnit.{1}) × Type u) × Finset (delta% ρ.2) // ∃ (i : (delta% (delta% ρ.1).2)), i ∈ (delta% ρ.2) }) => FProb (delta% (delta% (delta% ρ.1).1).2)) (fun
    (ρ : { ρ : (ρ : (_ : PUnit.{1}) × Type u) × Finset (delta% ρ.2) // ∃ (i : (delta% (delta% ρ.1).2)), i ∈ (delta% ρ.2) }) => FProb.uniform (delta% (delta% ρ.1).2) (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact @Subtype.property ((ρ : (_ : PUnit.{1}) × Type u) × Finset ρ.2) (fun ρ =>
         ∃ i, i ∈ ρ.2) hpb0))) : ∀ (ρ : { ρ : (ρ : (_ : PUnit.{1}) × Type u) × Finset (delta% ρ.2) // ∃ (i : (delta% (delta% ρ.1).2)), i ∈ (delta% ρ.2) }), ∃ (i : (delta% (delta% (delta% ρ.1).1).2)), i ∈ (delta% (delta% ρ.1).2)) ρ)) (Transfer.Prog.assumeProof ((ρ : (_ : PUnit.{1}) × Type u) × Finset (delta% ρ.2)) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type u) × Finset (delta% ρ.2)) => ∃ (i : (delta% (delta% ρ.1).2)), i ∈ (delta% ρ.2)) (∃ (i : Obj.El I), i ∈ s) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun (ρ : (_ : PUnit.{1}) × Type u) => Finset (delta% ρ.2)) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) s) h) (HDist I) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q22 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset (q2 (q4.run i))) (q6 : Rep q4.stage s q5) =>
         have q15 := (fun (q7 : Obj.El I) (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → q2 (q4.run (q8.run i))) (q10 : Rep q8.stage q7 q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
         (Type u)) _ I _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ (fun i => q5
         (q8.run i)) q11 (Rep.reidx q6 q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q7 _ q9 q12 q10 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q13 :) :); have q16 := (@Transfer.tr_ex q4.stage I
         (fun i => q2 (q4.run i)) (fun i => i ∈ s) (fun i i_1 => i_1 ∈ q5 i) (Rep.reidx q3 q4) q15 :); have q21 := (fun (q17 : Reidx q4.stage) (q18 : ∀ (i : ShelfModel.Sample), ∃ i_1, i_1 ∈ q5 (q17.run i)) =>
         have q19 := (@Transfer.Prog.models_assumeProof q17.stage ((ρ : (_ : PUnit.{1}) × Type u) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (∃ i, i ∈ s) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (HFinset I)
         (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) s) h (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q17.run i))⟩, q5 (q17.run i)⟩) q18 (@Transfer.Prog.models_push _ _ _ _ _ s _ _
         (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ I _ (Rep.reidx q3 q4) q17)) (@Rep.reidx _ _ _ s q5 q6 q17)) :); have q20 := (Transfer.Prog.fits _ (fun ρ => FProb ρ.1.1.2)
         (fun ρ => FProb.uniform ρ.1.2 ρ.2) _ (HDist I) _ q19 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ I _ (Rep.reidx q3 q4) q17))) :);
         (Transfer.doneBase q17.stage _ q20 :) :); (Transfer.dischargeProof _ _ _ h _ q16 q21 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2
         (@Transfer.Prog.models_empty q1) q3)) q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q24 :)
       exact Transfer.doneClose _ _ q26))

def unif (I : Obj) [HFinite I] [Nonempty I] : HDist I :=
  uniform (HFinset.univ I) ⟨Classical.ofNonempty,HFinset.mem_univ _⟩

def dirac (i : I) : HDist I := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type u) × (delta% ρ.2)) (fun ρ => FProb (delta% (delta% ρ.1).2)) (fun ρ => FProb.dirac (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ =>
  (delta% ρ.2)) I (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) i) (HDist I) (by
                                   (set_option backward.isDefEq.respectTransparency false in
                                    have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q11 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2 (q4.run i))
                                      (q6 : Rep q4.stage i q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                      (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) I _ i _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => FProb ρ.2) _ _ q7 :);
                                      have q10 := (@Transfer.Prog.fits q4.stage ((ρ : (_ : PUnit.{1}) × Type u) × ρ.2) (fun ρ => FProb ρ.1.2) (fun ρ => FProb.dirac ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2) I
                                      (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) i) (HDist I) (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) q8 q9 :);
                                      (Transfer.doneBase q4.stage _ q10 :) :); (Transfer.discharge _ _ _ _ _ q3 q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q12 :)
                                    exact Transfer.doneClose _ _ q14))

def map (P : HDist I) (g : I → J) : HDist J :=
  Transfer.Prog.read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × FProb (delta% (delta% ρ.1).2)) × ((delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2))) (fun ρ => FProb (delta% (delta% (delta% ρ.1).1).2)) (fun ρ =>
    FProb.map (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × FProb (delta% (delta% ρ.1).2)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2)) (Arr I J)
    (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => FProb (delta% (delta% ρ.1).2)) (HDist I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v))
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) J) P) (opack g)) (HDist J) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q25 := (fun (q4 : ShelfModel.Sample → Type v) (q5 : Rep q1 J q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ q4 q6 q5 :);
         have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q24 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → q4 (q9.run i)) (q11 : Rep q9.stage (opack g) q10) => have q22 := (fun
         (q12 : Reidx q9.stage) (q13 : (i : ShelfModel.Sample) → FProb (q2 (q9.run (q12.run i)))) (q14 : Rep q12.stage P q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2
         (q9.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q9) q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q4 (q9.run
         (q12.run i))) q15 (Rep.reidx (Rep.reidx q5 q9) q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => FProb ρ.1.2) (HDist I) _ P _ q13 q16 q14 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2) (Arr I J) _
         (opack g) _ (fun i => q10 (q12.run i)) q17 (Rep.reidx q11 q12) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q4 (q9.run (q12.run i)))
         (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q5 q9) q12) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => FProb ρ.2) _ _ q19 :); have q21 := (@Transfer.Prog.fits q12.stage
         ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × FProb ρ.1.2) × (ρ.1.1.2 → ρ.1.2)) (fun ρ => FProb ρ.1.1.2) (fun ρ => FProb.map ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × FProb ρ.1.2)
         (fun ρ => ρ.1.1.2 → ρ.1.2) (Arr I J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => FProb ρ.1.2) (HDist I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v))
         (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) J) P) (opack g)) (HDist J) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q9.run (q12.run i))⟩, q4 (q9.run (q12.run i))⟩, q13 i⟩, q10
         (q12.run i)⟩) q18 q20 :); (Transfer.doneBase q12.stage _ q21 :) :); (Transfer.discharge _ _ (HDist I) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _)
         (@Rep.reidx q1 _ _ I q2 q3 q9))) q22 :) :); (Transfer.discharge _ _ (Arr I J) _ _ q8 q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) q25 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q27 :)
       exact Transfer.doneClose _ _ q29))

def bind (P : HDist I) (Q : I → HDist J) : HDist J :=
  Transfer.Prog.read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × FProb (delta% (delta% ρ.1).2)) × ((delta% (delta% (delta% ρ.1).1).2) → FProb (delta% (delta% ρ.1).2))) (fun ρ => FProb (delta% (delta% (delta% ρ.1).1).2)) (fun ρ =>
    FProb.bind (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × FProb (delta% (delta% ρ.1).2)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → FProb (delta% (delta% ρ.1).2)) (Arr I
    (HDist J)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => FProb (delta% (delta% ρ.1).2)) (HDist I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v))
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) J) P) (opack Q)) (HDist J) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q28 := (fun (q4 : ShelfModel.Sample → Type v) (q5 : Rep q1 J q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ q4
         (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => FProb ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ (HDist J) _ (fun i => FProb
         (q4 i)) q6 q8 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q26 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → q2 (q11.run i) → FProb (q4 (q11.run i))) (q13 : Rep q11.stage
         (opack Q) q12) => have q24 := (fun (q14 : Reidx q11.stage) (q15 : (i : ShelfModel.Sample) → FProb (q2 (q11.run (q14.run i)))) (q16 : Rep q14.stage P q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type u)
         (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q11.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q3 q11) q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard
         (Type v)) _ J _ (fun i => q4 (q11.run (q14.run i))) q17 (Rep.reidx (Rep.reidx q5 q11) q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => FProb ρ.1.2) (HDist I) _ P _ q15 q18 q16 :); have q20 := (Transfer.Prog.models_push _
         (fun ρ => ρ.1.1.2 → FProb ρ.1.2) (Arr I (HDist J)) _ (opack Q) _ (fun i => q12 (q14.run i)) q19 (@Rep.reidx _ _ _ _ q12 q13 q14) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _
         (fun i => q4 (q11.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q5 q11) q14) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => FProb ρ.2) _ _ q21 :);
         have q23 := (@Transfer.Prog.fits q14.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × FProb ρ.1.2) × (ρ.1.1.2 → FProb ρ.1.2)) (fun ρ => FProb ρ.1.1.2) (fun ρ => FProb.bind ρ.1.2 ρ.2) (Transfer.Prog.push
         ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × FProb ρ.1.2) (fun ρ => ρ.1.1.2 → FProb ρ.1.2) (Arr I (HDist J)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => FProb ρ.1.2) (HDist I) (Transfer.Prog.push
         ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) J) P) (opack Q)) (HDist J) (fun i => ⟨⟨⟨⟨PUnit.unit, q2
         (q11.run (q14.run i))⟩, q4 (q11.run (q14.run i))⟩, q15 i⟩, q12 (q14.run i)⟩) q20 q22 :); (Transfer.doneBase q14.stage _ q23 :) :); (Transfer.discharge _ _ (HDist I) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
         (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ I q2 q3 q11))) q24 :) :); (Transfer.discharge _ _ (Arr I (HDist J)) _ _ q10 q26 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q30 :)
       exact Transfer.doneClose _ _ q32))


def prod (P : HDist I) (Q : HDist J) : HDist (I ×ᵢ J) := Transfer.Prog.read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × FProb (delta% (delta% ρ.1).2)) × FProb (delta% (delta% ρ.1).2)) (fun ρ => FProb
  ((delta% (delta% (delta% (delta% ρ.1).1).1).2) × (delta% (delta% (delta% ρ.1).1).2))) (fun ρ => FProb.prod (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × FProb
  (delta% (delta% ρ.1).2)) (fun ρ => FProb (delta% (delta% ρ.1).2)) (HDist J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => FProb (delta% (delta% ρ.1).2)) (HDist I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u)
  (fun ρ => Type v) (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) J) P) Q) (HDist (ProdObj I J)) (by
                                                             (set_option backward.isDefEq.respectTransparency false in
                                                              have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q21 := (fun (q4 : Reidx q1)
                                                                (q5 : (i : ShelfModel.Sample) → FProb (q2 (q4.run i))) (q6 : Rep q4.stage P q5) => have q7 := (@Transfer.tr_std q4.stage (Type (v + 1)) (Type v) :); have q20 := (fun
                                                                (q8 : ShelfModel.Sample → Type v) (q9 : Rep q4.stage J q8) => have q18 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → FProb (q8 (q10.run i)))
                                                                (q12 : Rep q10.stage Q q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run (q10.run i)))
                                                                (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _
                                                                (fun i => q8 (q10.run i)) q13 (Rep.reidx q9 q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => FProb ρ.1.2) (HDist I) _ P _ (fun i => q5 (q10.run i)) q14
                                                                (Rep.reidx q6 q10) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => FProb ρ.1.2) (HDist J) _ Q _ q11 q15 q12 :); have q17 := (Transfer.Prog.fits _ (fun ρ => FProb
                                                                (ρ.1.1.1.2 × ρ.1.1.2)) (fun ρ => FProb.prod ρ.1.2 ρ.2) _ (HDist (ProdObj I J)) _ q16 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                                (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q10.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q14))) :); (Transfer.doneBase q10.stage _ q17 :) :);
                                                                (Transfer.discharge _ _ (HDist J) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ q8
                                                                (@Transfer.Prog.models_empty _) q9)) q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ q7 q20 :) :); (Transfer.discharge _ _ (HDist I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                                                (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q21 :) :);
                                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q23 :)
                                                              exact Transfer.doneClose _ _ q25))

@[simp] theorem measure_mk (μ : HMeasure I) (h) : measure (mk μ h) = μ := by
  (suffices q0 : ∀ {x4 : Type u}, ∀ (x5 : FMeasure x4), ∀ (x6 : FMeasure.mass x5 = 1), @Eq (FMeasure x4) (@FProb.toFMeasure x4 ({ toFMeasure := x5, mass_eq_one := mk._proof_1 ⟨⟨⟨PUnit.unit, x4⟩, x5⟩, x6⟩ })) x5 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q20 := fun (q7 : ShelfModel.Stage) => have q18 := (fun (q8 : ShelfModel.Sample → Type u) (q9 : Rep q7 I q8) => have q16 := (fun (q10 : Reidx q7) (q11 : (i : ShelfModel.Sample) → FMeasure (q8 (q10.run i)))
        (q12 : Rep q10.stage μ q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q8 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q9 q10) :);
        have q14 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure I) _ μ _ q11 q13 q12 :); have q15 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => FMeasure.mass ρ.2) _ (fixed ℝ) _ q14
        (@Transfer.tr_std q10.stage Type ℝ) :); (Transfer.doneBase q10.stage _ q15 :) :); (Transfer.discharge _ _ (HMeasure I) _ _ (@Transfer.Prog.rep_readType q7 _ _ _ _ (@Transfer.Prog.models_push q7 (PUnit.{1}) _ _ _ I _ q8
        (@Transfer.Prog.models_empty q7) q9)) q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 (Type (u + 1)) (Type u)) q18 :)
      have q41 := fun (q27 : ShelfModel.Stage) => have q39 := (fun (q28 : ShelfModel.Sample → Type u) (q29 : Rep q27 I q28) => have q37 := (fun (q30 : Reidx q27) (q31 : (i : ShelfModel.Sample) → FProb (q28 (q30.run i))) (q32 : Rep q30.stage
        (mk μ h) q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q28 (q30.run i)) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx q29 q30) :);
        have q34 := (Transfer.Prog.models_push _ (fun ρ => FProb ρ.2) (HDist I) _ (mk μ h) _ q31 q33 q32 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => FMeasure ρ.2) _ _ q33 :); have q36 := (@Transfer.Prog.fits q30.stage
        ((ρ : (_ : PUnit.{1}) × Type u) × FProb ρ.2) (fun ρ => FMeasure ρ.1.2) (fun ρ => ρ.2.toFMeasure) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => FProb ρ.2) (HDist I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u)
        (GermKit.U.standard (Type u)) Transfer.Prog.empty I) (mk μ h)) (HMeasure I) (fun i => ⟨⟨PUnit.unit, q28 (q30.run i)⟩, q31 i⟩) q34 q35 :); (Transfer.doneBase q30.stage _ q36 :) :); (Transfer.discharge _ _ (HDist I) _ _
        (@Transfer.Prog.rep_readType q27 _ _ _ _ (@Transfer.Prog.models_push q27 (PUnit.{1}) _ _ _ I _ q28 (@Transfer.Prog.models_empty q27) q29)) q37 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27 (Type (u + 1)) (Type u)) q39 :)
      have q62 := fun (q43 : ShelfModel.Stage) => have q60 := (fun (q44 : ShelfModel.Sample → Type u) (q45 : Rep q43 I q44) => have q58 := (fun (q46 : Reidx q43) (q47 : (i : ShelfModel.Sample) → FMeasure (q44 (q46.run i)))
        (q48 : Rep q46.stage μ q47) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q44 (q46.run i)) (@Transfer.Prog.models_empty q46.stage) (Rep.reidx q45 q46) :);
        have q50 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure I) _ μ _ q47 q49 q48 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q20) _ q50 :); have q52 := (Transfer.tr_eq _ _
        (mass μ) _ _ _ q51 (@Transfer.tr_std q46.stage ℝ 1) :); have q57 := (fun (q53 : Reidx q46.stage) (q54 : ∀ (i : ShelfModel.Sample), FMeasure.mass (q47 (q53.run i)) = 1) => have q55 := (@Transfer.Prog.models_assumeProof q53.stage
        ((ρ : (_ : PUnit.{1}) × Type u) × FMeasure ρ.2) (fun ρ => FMeasure.mass ρ.2 = 1) (mass μ = 1) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => FMeasure ρ.2) (HMeasure I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u)
        (GermKit.U.standard (Type u)) Transfer.Prog.empty I) μ) h (fun i => ⟨⟨PUnit.unit, q44 (q46.run (q53.run i))⟩, q47 (q53.run i)⟩) q54 (@Transfer.Prog.models_push _ _ _ _ _ μ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ I _ (Rep.reidx q45 q46) q53)) (@Rep.reidx _ _ _ μ q47 q48 q53)) :); have q56 := (Transfer.Prog.fits _ (fun ρ => FProb ρ.1.1.2) (fun ρ =>
        { toFMeasure := ρ.1.2, mass_eq_one := ρ.2 }) _ (HDist I) _ q55 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ I _
        (Rep.reidx q45 q46) q53))) :); (Transfer.doneBase q53.stage _ q56 :) :); (Transfer.dischargeProof _ _ _ h _ q52 q57 :) :); (Transfer.discharge _ _ (HMeasure I) _ _ (@Transfer.Prog.rep_readType q43 _ _ _ _
        (@Transfer.Prog.models_push q43 (PUnit.{1}) _ _ _ I _ q44 (@Transfer.Prog.models_empty q43) q45)) q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q43 (Type (u + 1)) (Type u)) q60 :)
      have q74 := fun (q1 : ShelfModel.Stage) => have q72 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q70 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → FMeasure (q2 (q4.run i))) (q6 : Rep q4.stage μ q5) =>
        have q21 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q22 := (Transfer.Prog.models_push _ (fun ρ =>
        FMeasure ρ.2) (HMeasure I) _ μ _ q5 q21 q6 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q20) _ q22 :); have q24 := (Transfer.tr_eq _ _ (mass μ) _ _ _ q23 (@Transfer.tr_std q4.stage ℝ 1) :);
        have q69 := (fun (q25 : Reidx q4.stage) (q26 : ∀ (i : ShelfModel.Sample), FMeasure.mass (q5 (q25.run i)) = 1) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run
        (q25.run i))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx q3 q4) q25) :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q62) _ (@Transfer.Prog.models_assumeProof _ _ _ _ _ h _ q26
        (@Transfer.Prog.models_push _ _ _ _ _ μ _ _ q42 (@Rep.reidx _ _ _ μ q5 q6 q25))) :); have q64 := (@Transfer.Prog.models_push q25.stage ((_ : PUnit.{1}) × Type u) (fun ρ => FProb ρ.2) (HDist I) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) (mk μ h) (fun i => ⟨PUnit.unit, q2 (q4.run (q25.run i))⟩) (fun (i : ShelfModel.Sample) => @FProb.mk (q2 (q4.run (q25.run i))) (q5 (q25.run i)) ((@Subtype.mk (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u) => FMeasure ρ.2) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Type u) => FMeasure ρ.2) => @Eq Real (@FMeasure.mass ρ.1.2 ρ.2) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u) => FMeasure ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type u) PUnit.unit (q2 (@Reidx.run q1 q4 (@Reidx.run (@Reidx.stage q1 q4) q25 i)))) (q5 (@Reidx.run
        (@Reidx.stage q1 q4) q25 i))) (q26 i)).2)) q42 q63 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q41) _ q64 :); have q66 := (Transfer.tr_eq _ _ (measure (mk μ h)) _ _ _ q65 (Rep.reidx q6 q25) :);
        have q68 := (Transfer.finish _ _ q66 (fun (q67 : ShelfModel.Sample) => q0 _ (q26 q67)) :); (Transfer.doneBase q25.stage _ q68 :) :); (Transfer.dischargeProof _ _ _ h _ q24 q69 :) :); (Transfer.discharge _ _ (HMeasure I) _ _
        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q70 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q72 :)
      exact Transfer.doneClose _ _ q74); clear I measure_mk μ h; intro I μ h); rfl

end HDist

/-- Hyperreal integral against a finite-support measure.
Junk unless integrand internalizable on the support (in particular, if the measure
is slim, `Legal` suffices). -/
def heval (μ : HMeasure I) (f : I → ℝˢ) : ℝˢ :=
  eval μ (opackOn (HFinset.pred (supp μ)) f)

abbrev hsumOn (s : HFinset I) (f : I → ℝˢ) : ℝˢ := heval (count s) f

abbrev hsum [HFinite I] (f : I → ℝˢ) : ℝˢ := hsumOn (HFinset.univ I) f

abbrev hexpect (P : HDist I) (f : I → ℝˢ) : ℝˢ := heval (HDist.measure P) f

namespace HMeasure

abbrev SupportObj (μ : HMeasure I) := ISub (HFinset.pred (supp μ))

class SlimSupport (μ : HMeasure I) : Prop where
  test : Testable (SupportObj μ)

instance (priority := low) slim_of_testable (μ : HMeasure I) [Testable I] : SlimSupport μ :=
  ⟨inferInstance⟩

open Classical

def pad (μ : HMeasure I) (g : SupportObj μ ⟶ᵢ ℝˢ) : I ⟶ᵢ ℝˢ :=
  Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × FMeasure (delta% ρ.2)) × (↥(FMeasure.supp (delta% ρ.2)) → ℝ)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → ℝ) (fun ρ i => if h : i ∈ FMeasure.supp (delta% (delta% ρ.1).2) then
    (delta% ρ.2) ⟨i, h⟩ else 0) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u) × FMeasure (delta% ρ.2)) (fun ρ => ↥(FMeasure.supp (delta% ρ.2)) → ℝ) (Arr (SupportObj μ) (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u)
    (fun ρ => FMeasure (delta% ρ.2)) (HMeasure I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) μ) g) (Arr I (fixed ℝ)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q23 := fun (q8 : ShelfModel.Stage) => have q21 := (fun (q9 : ShelfModel.Sample → Type u) (q10 : Rep q8 I q9) => have q19 := (fun (q11 : Reidx q8) (q12 : (i : ShelfModel.Sample) → Finset (q9 (q11.run i))) (q13 : Rep q11.stage
         (supp μ) q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q9 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q10 q11) :);
         have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q14 (@Transfer.tr_std q11.stage Type Prop) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ =>
         ρ.1.2 → ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ (supp μ) _ q12 q14 q13 :); have q18 := (@Transfer.Prog.fits q11.stage ((ρ : (_ : PUnit.{1}) × Type u) × Finset ρ.2) (fun ρ =>
         ρ.1.2 → Prop) (fun ρ i => i ∈ ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) (supp μ))
         (IPred I) (fun i => ⟨⟨PUnit.unit, q9 (q11.run i)⟩, q12 i⟩) q17 q16 :); (Transfer.doneBase q11.stage _ q18 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q8 _ _ _ _ (@Transfer.Prog.models_push q8
         (PUnit.{1}) _ _ _ I _ q9 (@Transfer.Prog.models_empty q8) q10)) q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 (Type (u + 1)) (Type u)) q21 :)
       have q38 := fun (q24 : ShelfModel.Stage) => have q36 := (fun (q25 : ShelfModel.Sample → Type u) (q26 : Rep q24 I q25) => have q34 := (fun (q27 : Reidx q24) (q28 : (i : ShelfModel.Sample) → FMeasure (q25 (q27.run i)))
         (q29 : Rep q27.stage μ q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q25 (q27.run i)) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx q26 q27) :);
         have q31 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure I) _ μ _ q28 q30 q29 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q30 :); have q33 := (@Transfer.Prog.fits q27.stage
         ((ρ : (_ : PUnit.{1}) × Type u) × FMeasure ρ.2) (fun ρ => Finset ρ.1.2) (fun ρ => FMeasure.supp ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => FMeasure ρ.2) (HMeasure I) (Transfer.Prog.push PUnit.{1} (fun ρ =>
         Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) μ) (HFinset I) (fun i => ⟨⟨PUnit.unit, q25 (q27.run i)⟩, q28 i⟩) q31 q32 :); (Transfer.doneBase q27.stage _ q33 :) :); (Transfer.discharge _ _ (HMeasure I) _ _
         (@Transfer.Prog.rep_readType q24 _ _ _ _ (@Transfer.Prog.models_push q24 (PUnit.{1}) _ _ _ I _ q25 (@Transfer.Prog.models_empty q24) q26)) q34 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 (Type (u + 1)) (Type u)) q36 :)
       have q63 := fun (q1 : ShelfModel.Stage) => have q61 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q59 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → FMeasure (q2 (q4.run i)))
         (q6 : Rep q4.stage μ q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
         have q39 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure I) _ μ _ q5 q7 q6 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ q39 :); have q41 := (@Transfer.Prog.models_push q4.stage
         ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) (supp μ) (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i =>
         FMeasure.supp (q5 i)) q7 q40 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q23) _ q41 :); have q43 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Prop) (IPred I)
         (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) (HFinset.pred (supp μ)) (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i i_1 => i_1 ∈ FMeasure.supp (q5 i)) q7 q42 :);
         have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ (SupportObj μ) _ (fun i => ↥(FMeasure.supp (q5 i)))
         (@Transfer.Prog.models_empty q4.stage) q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q45 (@Transfer.tr_std q4.stage Type ℝ) :);
         have q47 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q46 :); have q57 := (fun (q48 : Reidx q4.stage) (q49 : (i : ShelfModel.Sample) → ↥(FMeasure.supp (q5 (q48.run i))) → ℝ) (q50 : Rep q48.stage g q49) =>
         have q51 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run (q48.run i))) (@Transfer.Prog.models_empty q48.stage) (Rep.reidx (Rep.reidx q3 q4) q48) :);
         have q52 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure I) _ μ _ (fun i => q5 (q48.run i)) q51 (Rep.reidx q6 q48) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ↥(FMeasure.supp ρ.2) → ℝ) (Arr
         (SupportObj μ) (fixed ℝ)) _ g _ q49 q52 q50 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q51 (@Transfer.tr_std q48.stage Type ℝ) :);
         have q55 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q54 :); have q56 := (@Transfer.Prog.fits q48.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × FMeasure ρ.2) × (↥(FMeasure.supp ρ.2) → ℝ)) (fun ρ => ρ.1.1.2 → ℝ)
         (fun ρ i => if h : i ∈ FMeasure.supp ρ.1.2 then ρ.2 ⟨i, h⟩ else 0) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u) × FMeasure ρ.2) (fun ρ => ↥(FMeasure.supp ρ.2) → ℝ) (Arr (SupportObj μ) (fixed ℝ)) (Transfer.Prog.push
         ((_ : PUnit.{1}) × Type u) (fun ρ => FMeasure ρ.2) (HMeasure I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) μ) g) (Arr I (fixed ℝ)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run
         (q48.run i))⟩, q5 (q48.run i)⟩, q49 i⟩) q53 q55 :); (Transfer.doneBase q48.stage _ q56 :) :); (Transfer.discharge _ _ (Arr (SupportObj μ) (fixed ℝ)) _ _ q47 q57 :) :); (Transfer.discharge _ _ (HMeasure I) _ _
         (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q59 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q61 :)
       exact Transfer.doneClose _ _ q63))

set_option maxHeartbeats 4000000 in
theorem pad_apply (μ : HMeasure I) (g : SupportObj μ ⟶ᵢ ℝˢ) (i : I)
    (hi : i ∈ HFinset.pred (supp μ)) :
    pad μ g i = g (isub i hi) := by (suffices q0 : ∀ {I : Type u} (μ : FMeasure I) (g : ↥(FMeasure.supp μ) → ℝ) (i : I) (hi : i ∈ FMeasure.supp μ), (fun (i : I) => if h : i ∈ FMeasure.supp μ then g ⟨i, h⟩ else OfNat.ofNat (nat_lit 0)) i = g
                                       ⟨i, isub._proof_1 ⟨⟨⟨⟨PUnit.unit, I⟩, fun (i : I) => i ∈ FMeasure.supp μ⟩, i⟩, hi⟩⟩ from (by
                                        set_option backward.isDefEq.respectTransparency false in
                                        let q4 := GermKit.U.standard (Type u)
                                        let q8 := HMeasure I
                                        let q16 := supp μ
                                        let q18 := GermKit.U.standard Type
                                        let q22 := Transfer.Prog.push PUnit.{1} (fun ρ => Type u) q4 Transfer.Prog.empty I
                                        have q28 := fun (q10 : ShelfModel.Stage) => have q26 := (fun (q11 : ShelfModel.Sample → Type u) (q12 : Rep q10 I q11) => have q24 := (fun (q13 : Reidx q10) (q14 : (i : ShelfModel.Sample) → Finset (q11
                                          (q13.run i))) (q15 : Rep q13.stage q16 q14) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q11 (q13.run i)) (@Transfer.Prog.models_empty q13.stage)
                                          (Rep.reidx q12 q13) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q18 _ (fixed Prop) _ (fun i => Prop) q17 (@Transfer.tr_std q13.stage Type Prop) :);
                                          have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ q16 _ q14 q17 q15 :);
                                          have q23 := (@Transfer.Prog.fits q13.stage ((ρ : (_ : PUnit.{1}) × Type u) × Finset ρ.2) (fun ρ => ρ.1.2 → Prop) (fun ρ i => i ∈ ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ =>
                                          Finset ρ.2) (HFinset I) q22 q16) (IPred I) (fun i => ⟨⟨PUnit.unit, q11 (q13.run i)⟩, q14 i⟩) q21 q20 :); (Transfer.doneBase q13.stage _ q23 :) :); (Transfer.discharge _ _ (HFinset I) _ _
                                          (@Transfer.Prog.rep_readType q10 _ _ _ _ (@Transfer.Prog.models_push q10 (PUnit.{1}) _ q4 _ I _ q11 (@Transfer.Prog.models_empty q10) q12)) q24 :) :);
                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type (u + 1)) (Type u)) q26 :)
                                        let q40 := Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => FMeasure ρ.2) q8 q22 μ
                                        have q45 := fun (q29 : ShelfModel.Stage) => have q43 := (fun (q30 : ShelfModel.Sample → Type u) (q31 : Rep q29 I q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ q30
                                          (@Transfer.Prog.models_empty q29) q31 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => FMeasure ρ.2) _ _ q32 :); have q42 := (fun (q34 : Reidx q29) (q35 : (i : ShelfModel.Sample) → FMeasure
                                          (q30 (q34.run i))) (q36 : Rep q34.stage μ q35) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q30 (q34.run i)) (@Transfer.Prog.models_empty q34.stage)
                                          (Rep.reidx q31 q34) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q8 _ μ _ q35 q37 q36 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q37 :);
                                          have q41 := (@Transfer.Prog.fits.{u + 1, u} q34.stage ((ρ : (_ : PUnit.{1}) × Type u) × FMeasure ρ.2) (fun ρ => Finset ρ.1.2) (fun ρ => FMeasure.supp ρ.2) q40 (HFinset I) (fun i => ⟨⟨PUnit.unit, q30
                                          (q34.run i)⟩, q35 i⟩) q38 q39 :); (Transfer.doneBase q34.stage _ q41 :) :); (Transfer.discharge _ _ q8 _ _ q33 q42 :) :);
                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 (Type (u + 1)) (Type u)) q43 :)
                                        let q50 := HFinset.pred q16
                                        let q53 := SupportObj μ
                                        let q55 := fixed ℝ
                                        let q61 := Arr q53 q55
                                        have q108 := fun (q77 : ShelfModel.Stage) => have q106 := (fun (q78 : ShelfModel.Sample → Type u) (q79 : Rep q77 I q78) => have q80 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ q78
                                          (@Transfer.Prog.models_empty q77) q79 :); have q81 := (Transfer.Prog.rep_readType _ (fun ρ => FMeasure ρ.2) _ _ q80 :); have q105 := (fun (q82 : Reidx q77) (q83 : (i : ShelfModel.Sample) → FMeasure
                                          (q78 (q82.run i))) (q84 : Rep q82.stage μ q83) => have q85 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q78 (q82.run i)) (@Transfer.Prog.models_empty q82.stage)
                                          (Rep.reidx q79 q82) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q8 _ μ _ q83 q85 q84 :); have q87 := (@Transfer.Prog.rep_read q82.stage
                                          ((ρ : (_ : PUnit.{1}) × Type u) × FMeasure ρ.2) (fun ρ => Finset ρ.1.2) (fun ρ => FMeasure.supp ρ.2) q40 (HFinset I) (Transfer.doneClose _ _ q45) (fun i => ⟨⟨PUnit.unit, q78
                                          (q82.run i)⟩, q83 i⟩) q86 :); have q88 := (@Transfer.Prog.models_push q82.stage ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (HFinset I) q22 q16 (fun i => ⟨PUnit.unit, q78 (q82.run i)⟩)
                                          (fun i => FMeasure.supp (q83 i)) q85 q87 :); have q89 := (@Transfer.Prog.rep_read q82.stage ((ρ : (_ : PUnit.{1}) × Type u) × Finset ρ.2) (fun ρ => ρ.1.2 → Prop) (fun ρ i => i ∈ ρ.2)
                                          (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (HFinset I) q22 q16) (IPred I) (Transfer.doneClose _ _ q28) (fun i => ⟨⟨PUnit.unit, q78 (q82.run i)⟩, FMeasure.supp
                                          (q83 i)⟩) q88 :); have q90 := (@Transfer.Prog.models_push q82.stage ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Prop) (IPred I) q22 q50 (fun i => ⟨PUnit.unit, q78 (q82.run i)⟩) (fun i i_1 =>
                                          i_1 ∈ FMeasure.supp (q83 i)) q85 q89 :); have q91 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ q53 _ (fun i =>
                                          ↥(FMeasure.supp (q83 i))) (@Transfer.Prog.models_empty q82.stage) q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q18 _ q55 _ (fun i => ℝ) q92
                                          (@Transfer.tr_std q82.stage Type ℝ) :); have q94 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q93 :); have q104 := (fun (q95 : Reidx q82.stage)
                                          (q96 : (i : ShelfModel.Sample) → ↥(FMeasure.supp (q83 (q95.run i))) → ℝ) (q97 : Rep q95.stage g q96) => have q98 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q78 (q82.run
                                          (q95.run i))) (@Transfer.Prog.models_empty q95.stage) (Rep.reidx (Rep.reidx q79 q82) q95) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q8 _ μ _ (fun i => q83 (q95.run i)) q98
                                          (Rep.reidx q84 q95) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => ↥(FMeasure.supp ρ.2) → ℝ) q61 _ g _ q96 q99 q97 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) q18 _ q55 _
                                          (fun i => ℝ) q98 (@Transfer.tr_std q95.stage Type ℝ) :); have q102 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q101 :); have q103 := (@Transfer.Prog.fits q95.stage
                                          ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × FMeasure ρ.2) × (↥(FMeasure.supp ρ.2) → ℝ)) (fun ρ => ρ.1.1.2 → ℝ) (fun ρ i => if h : i ∈ FMeasure.supp ρ.1.2 then ρ.2 ⟨i, h⟩ else 0) (Transfer.Prog.push
                                          ((ρ : (_ : PUnit.{1}) × Type u) × FMeasure ρ.2) (fun ρ => ↥(FMeasure.supp ρ.2) → ℝ) q61 q40 g) (Arr I q55) (fun i => ⟨⟨⟨PUnit.unit, q78 (q82.run (q95.run i))⟩, q83
                                          (q95.run i)⟩, q96 i⟩) q100 q102 :); (Transfer.doneBase q95.stage _ q103 :) :); (Transfer.discharge _ _ q61 _ _ q94 q104 :) :); (Transfer.discharge _ _ q8 _ _ q81 q105 :) :);
                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q77 (Type (u + 1)) (Type u)) q106 :)
                                        have q139 := fun (q1 : ShelfModel.Stage) => have q137 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q135 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → FMeasure (q2
                                          (q5.run i))) (q7 : Rep q5.stage μ q6) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :);
                                          have q46 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q8 _ μ _ q6 q9 q7 :); have q47 := (@Transfer.Prog.rep_read q5.stage ((ρ : (_ : PUnit.{1}) × Type u) × FMeasure ρ.2) (fun ρ =>
                                          Finset ρ.1.2) (fun ρ => FMeasure.supp ρ.2) q40 (HFinset I) (Transfer.doneClose _ _ q45) (fun i => ⟨⟨PUnit.unit, q2 (q5.run i)⟩, q6 i⟩) q46 :); have q48 := (@Transfer.Prog.models_push q5.stage
                                          ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (HFinset I) q22 q16 (fun i => ⟨PUnit.unit, q2 (q5.run i)⟩) (fun i => FMeasure.supp (q6 i)) q9 q47 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _
                                          (Transfer.doneClose _ _ q28) _ q48 :); have q51 := (@Transfer.Prog.models_push q5.stage ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Prop) (IPred I) q22 q50 (fun i => ⟨PUnit.unit, q2 (q5.run i)⟩)
                                          (fun i i_1 => i_1 ∈ FMeasure.supp (q6 i)) q9 q49 :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q51 :); have q54 := (Transfer.Prog.models_push _ (fun ρ =>
                                          Type u) q4 _ q53 _ (fun i => ↥(FMeasure.supp (q6 i))) (@Transfer.Prog.models_empty q5.stage) q52 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q18 _ q55 _ (fun i => ℝ) q54
                                          (@Transfer.tr_std q5.stage Type ℝ) :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q56 :); have q134 := (fun (q58 : Reidx q5.stage)
                                          (q59 : (i : ShelfModel.Sample) → ↥(FMeasure.supp (q6 (q58.run i))) → ℝ) (q60 : Rep q58.stage g q59) => have q132 := (fun (q62 : Reidx q58.stage) (q63 : (i : ShelfModel.Sample) → q2 (q5.run (q58.run
                                          (q62.run i)))) (q64 : Rep q62.stage i q63) => have q65 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q5.run (q58.run (q62.run i)))) (@Transfer.Prog.models_empty q62.stage)
                                          (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q58) q62) :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q45) _ (@Transfer.Prog.models_push _ _ _ q8 q22 μ _ _ q65
                                          (@Rep.reidx _ q8 _ μ _ (@Rep.reidx _ q8 _ μ q6 q7 q58) q62)) :); have q67 := (@Transfer.Prog.models_push q62.stage ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (HFinset I) q22 q16 (fun i =>
                                          ⟨PUnit.unit, q2 (q5.run (q58.run (q62.run i)))⟩) (fun i => FMeasure.supp (q6 (q58.run (q62.run i)))) q65 q66 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q28) _ q67 :);
                                          have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q18 _ (fixed Prop) _ (fun i => Prop) q65 (@Transfer.tr_std q62.stage Type Prop) :); have q70 := (@Transfer.Prog.models_push q62.stage
                                          ((_ : (_ : PUnit.{1}) × Type u) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed Prop)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type) q18 q22 (fixed Prop)) q50 (fun i =>
                                          ⟨⟨PUnit.unit, q2 (q5.run (q58.run (q62.run i)))⟩, Prop⟩) (fun i i_1 => i_1 ∈ FMeasure.supp (q6 (q58.run (q62.run i)))) q69 q68 :); have q71 := (Transfer.Prog.models_push _ (fun ρ =>
                                          ρ.1.1.2) I _ i _ q63 q70 q64 :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed Prop) q50 i) _ q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Prop)
                                          (fixed Prop) _ (ieval q50 i) _ (fun i => q63 i ∈ FMeasure.supp (q6 (q58.run (q62.run i)))) (@Transfer.Prog.models_empty q62.stage) q72 :); have q74 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                          ρ.2) _ _ q73 :); have q131 := (fun (q75 : Reidx q62.stage) (q76 : ∀ (i : ShelfModel.Sample), q63 (q75.run i) ∈ FMeasure.supp (q6 (q58.run (q62.run (q75.run i))))) => have q109 := (Rep.reidx
                                          (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q58) q62) q75 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q5.run (q58.run (q62.run (q75.run i)))))
                                          (@Transfer.Prog.models_empty q75.stage) q109 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q8 _ μ _ (fun i => q6 (q58.run (q62.run (q75.run i)))) q110 (Rep.reidx (Rep.reidx
                                          (Rep.reidx q7 q58) q62) q75) :); have q112 := (Transfer.Prog.models_push _ (fun ρ => ↥(FMeasure.supp ρ.2) → ℝ) q61 _ g _ (fun i => q59 (q62.run (q75.run i))) q111 (@Rep.reidx _ q61 _ g _
                                          (@Rep.reidx _ q61 _ g q59 q60 q62) q75) :); have q113 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q108) _ q112 :); have q114 := (Transfer.Prog.models_push _ (fun ρ =>
                                          Type) q18 _ q55 _ (fun i => ℝ) q110 (@Transfer.tr_std q75.stage Type ℝ) :); have q115 := (@Transfer.Prog.models_push q75.stage ((_ : (_ : PUnit.{1}) × Type u) × Type) (fun ρ => ρ.1.2 → ρ.2)
                                          (Arr I q55) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type) q18 q22 q55) (pad μ g) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q58.run (q62.run (q75.run i))))⟩, ℝ⟩) (fun i i_1 =>
                                          if h : i_1 ∈ FMeasure.supp (q6 (q58.run (q62.run (q75.run i)))) then q59 (q62.run (q75.run i)) ⟨i_1, h⟩ else 0) q114 q113 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _
                                          (fun i => q63 (q75.run i)) q115 (Rep.reidx q64 q75) :); have q117 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q55 (pad μ g) i) _ q116 :); have q118 := (Transfer.Prog.rep_read _ _ _ _ _
                                          (Transfer.doneClose _ _ q28) _ (@Transfer.Prog.models_push _ _ _ _ q22 q16 _ _ q110 (@Transfer.Prog.rep_read _ _ _ _ q40 _ (Transfer.doneClose _ _ q45) _ q111)) :);
                                          have q119 := (@Transfer.Prog.models_push q75.stage ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Prop) (IPred I) q22 q50 (fun i => ⟨PUnit.unit, q2 (q5.run (q58.run (q62.run (q75.run i))))⟩)
                                          (fun i i_1 => i_1 ∈ FMeasure.supp (q6 (q58.run (q62.run (q75.run i))))) q110 q118 :); have q120 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q119 :);
                                          have q121 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ q53 _ (fun i => ↥(FMeasure.supp (q6 (q58.run (q62.run (q75.run i)))))) (@Transfer.Prog.models_empty q75.stage) q120 :);
                                          have q122 := (Transfer.Prog.models_push _ (fun ρ => Type) q18 _ q55 _ (fun i => ℝ) q121 (@Transfer.tr_std q75.stage Type ℝ) :); have q123 := (Transfer.Prog.models_push _ (fun ρ =>
                                          ρ.1.2 → ρ.2) q61 _ g _ (fun i => q59 (q62.run (q75.run i))) q122 (@Rep.reidx _ q61 _ g _ (@Rep.reidx _ q61 _ g q59 q60 q62) q75) :); have q124 := (Transfer.Prog.rep_read _ _ _ _ _
                                          (isub._proof_2 _ hi) _ (@Transfer.Prog.models_assumeProof _ _ _ _ _ hi _ q76 (@Transfer.Prog.models_push _ _ _ I _ i _ _ q119 (Rep.reidx q64 q75))) :);
                                          have q125 := (@Transfer.Prog.models_push q75.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q53 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type)
                                          (fun ρ => ρ.1.2 → ρ.2) q61 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type) q18 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) q4 Transfer.Prog.empty q53) q55) g) (isub i hi)
                                          (fun i => ⟨⟨⟨PUnit.unit, ↥(FMeasure.supp (q6 (q58.run (q62.run (q75.run i)))))⟩, ℝ⟩, q59 (q62.run (q75.run i))⟩) (fun i => ⟨q63 (q75.run i), isub._proof_1 ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q58.run
                                          (q62.run (q75.run i))))⟩, fun i_1 => i_1 ∈ FMeasure.supp (q6 (q58.run (q62.run (q75.run i))))⟩, q63 (q75.run i)⟩, q76 i⟩⟩) q123 q124 :); have q126 := (Transfer.Prog.rep_read _ _ _ _ _
                                          (@ieval._proof_1 q53 q55 g (isub i hi)) _ q125 :); have q127 := (Transfer.tr_eq _ _ (ieval (pad μ g) i) (ieval g (isub i hi)) _ _ q117 q126 :); have q129 := (fun (q128 : ShelfModel.Sample) => q0 _
                                          (q59 (q62.run (q75.run q128))) _ (q76 q128) :); (Transfer.doneBase q75.stage _ (Transfer.finish _ _ q127 q129) :) :); (Transfer.dischargeProof _ _ _ hi _ q74 q131 :) :);
                                          (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q5) q58) q132 :) :); (Transfer.discharge _ _ q61 _ _ q57 q134 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                          (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q135 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q137 :)
                                        exact Transfer.doneClose _ _ q139); clear I pad_apply μ g i hi; intro I μ g i hi); exact dif_pos hi

def padPack (μ : HMeasure I) (f : I → ℝˢ) : I ⟶ᵢ ℝˢ :=
  pad μ (ipack (fun j => f (ival j)))

theorem padPack_spec (μ : HMeasure I) [SlimSupport μ] {f : I → ℝˢ} (hf : Legal f)
    (i : I) (hi : i ∈ supp μ) : padPack μ f i = f i := by
  have := SlimSupport.test (μ := μ)
  rw [padPack,pad_apply _ _ _ (HFinset.mem_pred.mpr hi),
    ipack_apply (by exact fun I_1 => plot_fun fun J r x a => Plot.app (hf J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Prop)) × Subtype ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push
      ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard
      (Type u)) Transfer.Prog.empty I) (HFinset.pred (supp μ))) J) a))), ival_isub]

end HMeasure

theorem Legal.on_supp (μ : HMeasure I) [SlimSupport μ] {f : I → ℝˢ} (hf : Legal f) :
    ∃ a : I ⟶ᵢ ℝˢ, ∀ i ∈ supp μ, a i = f i :=
  ⟨_,padPack_spec μ hf⟩

theorem heval_eq_eval (μ : HMeasure I) {f : I → ℝˢ} (a : I ⟶ᵢ ℝˢ)
    (ha : ∀ i ∈ supp μ, a i = f i) : heval μ f = eval μ a := by
  have t : ∀ b : I ⟶ᵢ ℝˢ, (∀ i ∈ supp μ, b i = a i) → eval μ b = eval μ a := by
    (suffices q0 : ∀ {I : Type u} (μ : FMeasure I) (a b : I → ℝ), (∀ i ∈ FMeasure.supp μ, b i = a i) → μ.eval b = μ.eval a from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := GermKit.U.standard (Type u)
        let q8 := HMeasure I
        let q10 := fixed ℝ
        let q16 := Arr I q10
        have q42 := fun (q28 : ShelfModel.Stage) => have q40 := (fun (q29 : ShelfModel.Sample → Type u) (q30 : Rep q28 I q29) => have q38 := (fun (q31 : Reidx q28) (q32 : (i : ShelfModel.Sample) → FMeasure (q29 (q31.run i)))
          (q33 : Rep q31.stage μ q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q29 (q31.run i)) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx q30 q31) :); have q35 := (Transfer.Prog.models_push _
          (fun ρ => FMeasure ρ.2) q8 _ μ _ q32 q34 q33 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q34 :); have q37 := (@Transfer.Prog.fits q31.stage ((ρ : (_ : PUnit.{1}) × Type u) × FMeasure ρ.2) (fun ρ =>
          Finset ρ.1.2) (fun ρ => FMeasure.supp ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => FMeasure ρ.2) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) q4 Transfer.Prog.empty I) μ) (HFinset I) (fun i =>
          ⟨⟨PUnit.unit, q29 (q31.run i)⟩, q32 i⟩) q35 q36 :); (Transfer.doneBase q31.stage _ q37 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q28 _ _ _ _ (@Transfer.Prog.models_push q28 (PUnit.{1}) _ q4 _ I _ q29
          (@Transfer.Prog.models_empty q28) q30)) q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 (Type (u + 1)) (Type u)) q40 :)
        have q107 := fun (q86 : ShelfModel.Stage) => have q105 := (fun (q87 : ShelfModel.Sample → Type u) (q88 : Rep q86 I q87) => have q103 := (fun (q89 : Reidx q86) (q90 : (i : ShelfModel.Sample) → FMeasure (q87 (q89.run i)))
          (q91 : Rep q89.stage μ q90) => have q92 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q87 (q89.run i)) (@Transfer.Prog.models_empty q89.stage) (Rep.reidx q88 q89) :); have q93 := (Transfer.Prog.models_push _
          (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ (fun i => ℝ) q92 (@Transfer.tr_std q89.stage Type ℝ) :); have q94 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q93 :); have q102 := (fun (q95 : Reidx q89.stage)
          (q96 : (i : ShelfModel.Sample) → q87 (q89.run (q95.run i)) → ℝ) (q97 : Rep q95.stage a q96) => have q98 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q87 (q89.run (q95.run i)))
          (@Transfer.Prog.models_empty q95.stage) (Rep.reidx (Rep.reidx q88 q89) q95) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q8 _ μ _ (fun i => q90 (q95.run i)) q98 (Rep.reidx q91 q95) :);
          have q100 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q16 _ a _ q96 q99 q97 :); have q101 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.1.2.eval ρ.2) _ q10 _ q100 (@Transfer.tr_std q95.stage Type ℝ) :);
          (Transfer.doneBase q95.stage _ q101 :) :); (Transfer.discharge _ _ q16 _ _ q94 q102 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q86 _ _ _ _ (@Transfer.Prog.models_push q86 (PUnit.{1}) _ q4 _ I _ q87
          (@Transfer.Prog.models_empty q86) q88)) q103 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q86 (Type (u + 1)) (Type u)) q105 :)
        have q121 := fun (q1 : ShelfModel.Stage) => have q119 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q117 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → FMeasure (q2 (q5.run i)))
          (q7 : Rep q5.stage μ q6) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q11 := (Transfer.Prog.models_push _
          (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ (fun i => ℝ) q9 (@Transfer.tr_std q5.stage Type ℝ) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q116 := (fun (q13 : Reidx q5.stage)
          (q14 : (i : ShelfModel.Sample) → q2 (q5.run (q13.run i)) → ℝ) (q15 : Rep q13.stage a q14) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q5.run (q13.run i)))
          (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q5) q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ (fun i => ℝ) q17 (@Transfer.tr_std q13.stage Type ℝ) :);
          have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :); have q110 := (fun (q20 : Obj.El q16) (q21 : Reidx q13.stage) (q22 : (i : ShelfModel.Sample) → q2 (q5.run (q13.run (q21.run i))) → ℝ)
          (q23 : Rep q21.stage q20 q22) => have q58 := (fun (q24 : Obj.El I) (q25 : Reidx q21.stage) (q26 : (i : ShelfModel.Sample) → q2 (q5.run (q13.run (q21.run (q25.run i))))) (q27 : Rep q25.stage q24 q26) => have q43 := (Rep.reidx
          (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q13) q21) q25 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q5.run (q13.run (q21.run (q25.run i))))) (@Transfer.Prog.models_empty q25.stage) q43 :);
          have q45 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q8 _ μ _ (fun i => q6 (q13.run (q21.run (q25.run i)))) q44 (Rep.reidx (Rep.reidx (Rep.reidx q7 q13) q21) q25) :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q42) _ q45 :); have q47 := (@Transfer.Prog.models_push q25.stage ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) q4 Transfer.Prog.empty I)
          (supp μ) (fun i => ⟨PUnit.unit, q2 (q5.run (q13.run (q21.run (q25.run i))))⟩) (fun i => FMeasure.supp (q6 (q13.run (q21.run (q25.run i))))) q44 q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2) I _ q24 _ q26 q47 q27 :); have q49 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ (fun i => ℝ) q44
          (@Transfer.tr_std q25.stage Type ℝ) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q16 _ q20 _ (fun i => q22 (q25.run i)) q50 (Rep.reidx q23 q25) :); have q52 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) I _ q24 _ q26 q51 q27 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q10 q20 q24) _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q16 _ a _ (fun i => q14 (q21.run
          (q25.run i))) q50 (@Rep.reidx _ q16 _ a _ (@Rep.reidx _ q16 _ a q14 q15 q21) q25) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q24 _ q26 q54 q27 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 I q10 a q24) _ q55 :); have q57 := (Transfer.tr_eq _ _ (ieval q20 q24) (ieval a q24) _ _ q53 q56 :); (Transfer.tr_arrow _ _ _ _ q49 q57 :) :); have q59 := (Transfer.tr_all _ _ (fun i =>
          i ∈ supp μ → ieval q20 i = ieval a i) (fun i i_1 => i_1 ∈ FMeasure.supp (q6 (q13.run (q21.run i))) → q22 i i_1 = q14 (q21.run i) i_1) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q13) q21) q58 :); have q81 := (fun
          (q60 : ShelfModel.Stage) => have q79 := (fun (q61 : ShelfModel.Sample → Type u) (q62 : Rep q60 I q61) => have q77 := (fun (q63 : Reidx q60) (q64 : (i : ShelfModel.Sample) → FMeasure (q61 (q63.run i)))
          (q65 : Rep q63.stage μ q64) => have q66 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q61 (q63.run i)) (@Transfer.Prog.models_empty q63.stage) (Rep.reidx q62 q63) :); have q67 := (Transfer.Prog.models_push _
          (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ (fun i => ℝ) q66 (@Transfer.tr_std q63.stage Type ℝ) :); have q68 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q67 :); have q76 := (fun (q69 : Reidx q63.stage)
          (q70 : (i : ShelfModel.Sample) → q61 (q63.run (q69.run i)) → ℝ) (q71 : Rep q69.stage q20 q70) => have q72 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q61 (q63.run (q69.run i)))
          (@Transfer.Prog.models_empty q69.stage) (Rep.reidx (Rep.reidx q62 q63) q69) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q8 _ μ _ (fun i => q64 (q69.run i)) q72 (Rep.reidx q65 q69) :);
          have q74 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q16 _ q20 _ q70 q73 q71 :); have q75 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.1.2.eval ρ.2) _ q10 _ q74 (@Transfer.tr_std q69.stage Type ℝ) :);
          (Transfer.doneBase q69.stage _ q75 :) :); (Transfer.discharge _ _ q16 _ _ q68 q76 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q60 _ _ _ _ (@Transfer.Prog.models_push q60 (PUnit.{1}) _ q4 _ I _ q61
          (@Transfer.Prog.models_empty q60) q62)) q77 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q60 (Type (u + 1)) (Type u)) q79 :) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2
          (q5.run (q13.run (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q13) q21) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q8 _ μ _ (fun i => q6 (q13.run
          (q21.run i))) q82 (Rep.reidx (Rep.reidx q7 q13) q21) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q16 _ q20 _ q22 q83 q23 :); have q85 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q81) _ q84 :); have q108 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q107) _ (@Transfer.Prog.models_push _ _ _ q16 _ a _ _ q83 (@Rep.reidx _ q16 _ a q14 q15 q21)) :);
          have q109 := (Transfer.tr_eq _ _ (eval μ q20) (eval μ a) _ _ q85 q108 :); (Transfer.tr_arrow _ _ _ _ q59 q109 :) :); have q111 := (@Transfer.tr_all q13.stage q16 (fun i => q2 (q5.run (q13.run i)) → ℝ) (fun b =>
          (∀ i ∈ supp μ, ieval b i = ieval a i) → eval μ b = eval μ a) (fun i b => (∀ i_1 ∈ FMeasure.supp (q6 (q13.run i)), b i_1 = q14 i i_1) → (q6 (q13.run i)).eval b = (q6 (q13.run i)).eval (q14 i)) q19 q110 :); have q114 := (fun
          (q112 : ShelfModel.Sample) => @q0 (q2 (q5.run (q13.run q112))) (q6 (q13.run q112)) (q14 q112) :); (Transfer.doneBase q13.stage _ (Transfer.finish _ _ q111 q114) :) :); (Transfer.discharge _ _ q16 _ _ q12 q116 :) :);
          (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q117 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q119 :)
        exact Transfer.doneClose _ _ q121); clear I heval_eq_eval μ f a ha; intro I μ a)
    exact fun _ => μ.congr
  apply t
  intro i hi
  rw [opackOn_spec ⟨a,fun _ h => ha _ (HFinset.mem_pred.mp h)⟩ i (HFinset.mem_pred.mpr hi),ha i hi]

set_option maxRecDepth 100000 in
theorem plot_heval {P : Probe} {K : P → Obj} {μ : ∀ i, HMeasure (K i)}
    [∀ i, SlimSupport (μ i)] {f : ∀ i, K i → ℝˢ}
    (lK : Plot K) (lμ : Plot μ) (lf : Plot f) :
    Plot (fun i => heval (μ i) (f i)) := by
  rw [funext fun i => heval_eq_eval _ _ (padPack_spec (μ i) (lf.legal i))]
  have : ∀ i, Testable (SupportObj (μ i)) := fun _ => SlimSupport.test
  unfold padPack
  (set_option backward.isDefEq.respectTransparency false in
   let q8 := fun (ρ : (_ : (_ : PUnit.{1}) × Type _) × Type) => ρ.1.2 → ρ.2
   let q13 := fixed ℝ
   let q15 := fun (ρ : (_ : PUnit.{1}) × Type _) => FMeasure ρ.2
   have q26 := fun (q1 : Obj.El P.obj) => have q25 := (fun (q2 : ShelfModel.Stage) => have q23 := (fun (q3 : ShelfModel.Sample → Type _) (q4 : Rep q2 (K q1) q3) => have q21 := (fun (q5 : Reidx q2) (q6 : (i : ShelfModel.Sample) → FMeasure
     (q3 (q5.run i))) (q7 : Rep q5.stage (μ q1) q6) => have q9 := (Transfer.Prog.rep_readType _ q8 _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
     (@Rep.reidx q2 _ _ _ q3 q4 q5)) (@Transfer.tr_std _ Type ℝ)) :); have q19 := (fun (q10 : Reidx q5.stage) (q11 : (i : ShelfModel.Sample) → (fun i => q3 (q5.run i)) (q10.run i) → ℝ) (q12 : Rep q10.stage (pad (μ q1) (ipack fun j => f q1
     (ival j))) q11) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ (K q1) _ (fun i => (fun i => q3 (q5.run i)) (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx
     (Rep.reidx q4 q5) q10) :); have q16 := (Transfer.Prog.models_push _ q15 (HMeasure (K q1)) _ (μ q1) _ (fun i => q6 (q10.run i)) q14 (Rep.reidx q7 q10) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr (K q1) q13) _
     (pad (μ q1) (ipack fun j => f q1 (ival j))) _ q11 q16 q12 :); have q18 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.1.2.eval ρ.2) _ q13 _ q17 (@Transfer.tr_std q10.stage Type ℝ) :); (Transfer.doneBase q10.stage _ q18 :) :);
     (Transfer.discharge _ _ (Arr (K q1) q13) _ _ q9 q19 :) :); (Transfer.discharge _ _ (HMeasure (K q1)) _ _ (@Transfer.Prog.rep_readType q2 _ _ _ _ (@Transfer.Prog.models_push q2 (PUnit.{1}) _ _ _ _ _ q3
     (@Transfer.Prog.models_empty q2) q4)) q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q2 (Type _) (Type _)) q23 :) :); (Transfer.doneClose _ _ q25 :)
   have q27 := @legal_auto _ _ _ (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty P
   have q28 := Transfer.Prog.plot_push _ (fun ρ => Type _) q27 lK
   let q45 := fun (ρ : (_ : PUnit.{1}) × Type _) => Finset ρ.2
   let q46 := fun (ρ : Sigma q45) (i : ρ.1.2) => i ∈ ρ.2
   let q72 := fun (ρ : (_ : PUnit.{1}) × Type _) => ρ.2 → Prop
   let q81 := fun (ρ : Sigma q15) => ↥(FMeasure.supp ρ.2) → ℝ
   have q92 : (∀ (q29 : Obj.El P.obj), @Transfer.Prog.Fits (Sigma q81) (fun ρ => ρ.fst.fst.snd → ℝ) (fun (ρ : Sigma q81) => fun (i : ρ.fst.fst.snd) => @dite ℝ (i ∈ FMeasure.supp ρ.fst.snd) (@Finset.decidableMem ρ.fst.fst.snd (fun a b =>
     Classical.propDecidable (a = b)) i (FMeasure.supp ρ.fst.snd)) (fun h => ρ.snd ⟨i, h⟩) (fun h => 0)) (Transfer.Prog.push (Sigma q15) q81 (Arr (SupportObj (μ q29)) q13) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) q15 (HMeasure
     (K q29)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty (K q29)) (μ q29)) (ipack fun j => f q29 (ival j))) (Arr (K q29) q13)) := fun (q29 : Obj.El P.obj) => have q54 := (fun
     (q38 : ShelfModel.Stage) => have q52 := (fun (q39 : ShelfModel.Sample → Type _) (q40 : Rep q38 (K q29) q39) => have q50 := (fun (q41 : Reidx q38) (q42 : (i : ShelfModel.Sample) → Finset (q39 (q41.run i))) (q43 : Rep q41.stage (supp
     (μ q29)) q42) => have q44 := (Transfer.Prog.rep_readType _ q8 _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q38 _ _ _ q39 q40 q41))
     (@Transfer.tr_std _ Type Prop)) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ (K q29) _ (fun i => q39 (q41.run i)) (@Transfer.Prog.models_empty q41.stage) (Rep.reidx q40 q41) :);
     have q48 := (Transfer.Prog.models_push _ q45 (HFinset (K q29)) _ (supp (μ q29)) _ q42 q47 q43 :); have q49 := (@Transfer.Prog.fits q41.stage (Sigma q45) (fun ρ => ρ.1.2 → Prop) q46 (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) q45
     (HFinset (K q29)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty (K q29)) (supp (μ q29))) (IPred (K q29)) (fun i => ⟨⟨PUnit.unit, (fun i => q39 (q41.run i)) i⟩, q42 i⟩) q48 q44 :);
     (Transfer.doneBase q41.stage _ q49 :) :); (Transfer.discharge _ _ (HFinset (K q29)) _ _ (@Transfer.Prog.rep_readType q38 _ _ _ _ (@Transfer.Prog.models_push q38 (PUnit.{1}) _ _ _ _ _ q39
     (@Transfer.Prog.models_empty q38) q40)) q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q38 (Type _) (Type _)) q52 :) :); have q68 := (fun (q55 : ShelfModel.Stage) => have q66 := (fun (q56 : ShelfModel.Sample → Type _)
     (q57 : Rep q55 (K q29) q56) => have q64 := (fun (q58 : Reidx q55) (q59 : (i : ShelfModel.Sample) → FMeasure (q56 (q58.run i))) (q60 : Rep q58.stage (μ q29) q59) => have q61 := (Transfer.Prog.models_push _ (fun ρ => Type _)
     (GermKit.U.standard (Type _)) _ (K q29) _ (fun i => q56 (q58.run i)) (@Transfer.Prog.models_empty q58.stage) (Rep.reidx q57 q58) :); have q62 := (Transfer.Prog.models_push _ q15 (HMeasure (K q29)) _ (μ q29) _ q59 q61 q60 :);
     have q63 := (@Transfer.Prog.fits q58.stage (Sigma q15) (fun ρ => Finset ρ.1.2) (fun ρ => FMeasure.supp ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) q15 (HMeasure (K q29)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _)
     (GermKit.U.standard (Type _)) Transfer.Prog.empty (K q29)) (μ q29)) (HFinset (K q29)) (fun i => ⟨⟨PUnit.unit, (fun i => q56 (q58.run i)) i⟩, q59 i⟩) q62 (Transfer.Prog.rep_readType _ q45 _ _ q61) :);
     (Transfer.doneBase q58.stage _ q63 :) :); (Transfer.discharge _ _ (HMeasure (K q29)) _ _ (@Transfer.Prog.rep_readType q55 _ q15 _ _ (@Transfer.Prog.models_push q55 (PUnit.{1}) _ _ _ _ _ q56
     (@Transfer.Prog.models_empty q55) q57)) q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q55 (Type _) (Type _)) q66 :) :); let q75 := (SupportObj (μ q29) :); have q91 := (fun (q30 : ShelfModel.Stage) => have q89 := (fun
     (q31 : ShelfModel.Sample → Type _) (q32 : Rep q30 (K q29) q31) => have q87 : (∀ (q33 : Reidx q30), ∀ (q34 : (i : ShelfModel.Sample) → FMeasure (q31 (q33.run i))), (Rep q33.stage
                                                                         (μ q29) q34) → @Transfer.Need q33.stage ShelfModel.Stage.first (@Transfer.Prog.Fits (Sigma q81) (fun ρ => ρ.fst.fst.snd → ℝ) (fun (ρ : Sigma q81) => fun
                                                                         (i : ρ.fst.fst.snd) => @dite ℝ (i ∈ FMeasure.supp ρ.fst.snd) (@Finset.decidableMem ρ.fst.fst.snd (fun a b => Classical.propDecidable (a = b)) i
                                                                         (FMeasure.supp ρ.fst.snd)) (fun h => ρ.snd ⟨i, h⟩) (fun h => 0)) (Transfer.Prog.push (Sigma q15) q81 (Arr q75 q13) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) q15
                                                                         (HMeasure (K q29)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty (K q29)) (μ q29)) (ipack fun j => f q29 (ival j)))
                                                                         (Arr (K q29) q13))) := (fun (q33 : Reidx q30) (q34 : (i : ShelfModel.Sample) → FMeasure (q31 (q33.run i))) (q35 : Rep q33.stage (μ q29) q34) => let q36 := (fun i =>
     q31 (q33.run i) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ (K q29) _ q36 (@Transfer.Prog.models_empty q33.stage) (Rep.reidx q32 q33) :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _
     (Transfer.doneClose _ _ q68) _ (@Transfer.Prog.models_push _ _ q15 _ _ _ _ q34 q37 q35) :); have q70 := (@Transfer.Prog.models_push q33.stage ((_ : PUnit.{1}) × Type _) q45 (HFinset (K q29)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
     Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty (K q29)) (supp (μ q29)) (fun i => ⟨PUnit.unit, (fun i => q31 (q33.run i)) i⟩) (fun i => FMeasure.supp (q34 i)) q37 q69 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _
     (Transfer.doneClose _ _ q54) _ q70 :); have q73 := (@Transfer.Prog.models_push q33.stage ((_ : PUnit.{1}) × Type _) q72 (IPred (K q29)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty
     (K q29)) (HFinset.pred (supp (μ q29))) (fun i => ⟨PUnit.unit, (fun i => q31 (q33.run i)) i⟩) (fun i i_1 => i_1 ∈ FMeasure.supp (q34 i)) q37 q71 :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q73 :);
     have q76 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ q75 _ (fun i => ↥(FMeasure.supp (q34 i))) (@Transfer.Prog.models_empty q33.stage) q74 :); have q77 := (Transfer.Prog.models_push _ (fun ρ =>
     Type) (GermKit.U.standard Type) _ q13 _ (fun i => ℝ) q76 (@Transfer.tr_std q33.stage Type ℝ) :); have q85 := (fun (q78 : Reidx q33.stage) (q79 : (i : ShelfModel.Sample) → ↥(FMeasure.supp (q34 (q78.run i))) → ℝ) (q80 : Rep q78.stage
     (ipack fun (j : Obj.El q75) => f q29 (ival j)) q79) => have q82 := (Transfer.Prog.models_push _ q81 (Arr q75 q13) _ (ipack fun j => f q29 (ival j)) _ q79 (@Transfer.Prog.models_push _ _ q15 _ _ _ _ _ (@Transfer.Prog.models_push _
     (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ _ q36 (Rep.reidx q32 q33) q78)) (@Rep.reidx _ _ _ _ q34 q35 q78)) q80 :); have q83 := (Transfer.Prog.rep_readType _ q8 _ _
     (@Transfer.Prog.models_push _ _ _ _ _ q13 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ _ q36 (Rep.reidx q32 q33) q78)) (@Transfer.tr_std _ Type ℝ)) :);
     have q84 := (@Transfer.Prog.fits q78.stage (Sigma q81) (fun ρ => ρ.1.1.2 → ℝ) (fun (ρ : Sigma q81) => fun (i : ρ.1.1.2) => @dite ℝ (i ∈ FMeasure.supp ρ.1.2) (@Finset.decidableMem ρ.1.1.2 (fun a b => Classical.propDecidable (a = b)) i
     (FMeasure.supp ρ.1.2)) (fun h => ρ.2 ⟨i, h⟩) (fun h => 0)) (Transfer.Prog.push (Sigma q15) q81 (Arr q75 q13) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) q15 (HMeasure (K q29)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _)
     (GermKit.U.standard (Type _)) Transfer.Prog.empty (K q29)) (μ q29)) (ipack fun j => f q29 (ival j))) (Arr (K q29) q13) (fun i => ⟨⟨⟨PUnit.unit, (fun i => (fun i => q31 (q33.run i)) (q78.run i)) i⟩, (fun i => q34
     (q78.run i)) i⟩, q79 i⟩) q82 q83 :); (Transfer.doneBase q78.stage _ q84 :) :); (Transfer.discharge _ _ (Arr q75 q13) _ _ (Transfer.Prog.rep_readType _ q8 _ _ q77) q85 :) :); (Transfer.discharge _ _ (HMeasure (K q29)) _ _
     (@Transfer.Prog.rep_readType q30 _ q15 _ _ (@Transfer.Prog.models_push q30 (PUnit.{1}) _ _ _ _ _ q31 (@Transfer.Prog.models_empty q30) q32)) q87 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 (Type _)
     (Type _)) q89 :) :); (Transfer.doneClose _ _ q91 :)
   have q109 := fun (q93 : Obj.El P.obj) => have q108 := (fun (q94 : ShelfModel.Stage) => have q106 := (fun (q95 : ShelfModel.Sample → Type _) (q96 : Rep q94 (K q93) q95) => have q104 := (fun (q97 : Reidx q94)
     (q98 : (i : ShelfModel.Sample) → Finset (q95 (q97.run i))) (q99 : Rep q97.stage (supp (μ q93)) q98) => have q100 := (Transfer.Prog.rep_readType _ q8 _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _
     (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q94 _ _ _ q95 q96 q97)) (@Transfer.tr_std _ Type Prop)) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ (K q93) _
     (fun i => q95 (q97.run i)) (@Transfer.Prog.models_empty q97.stage) (Rep.reidx q96 q97) :); have q102 := (Transfer.Prog.models_push _ q45 (HFinset (K q93)) _ (supp (μ q93)) _ q98 q101 q99 :); have q103 := (@Transfer.Prog.fits q97.stage
     (Sigma q45) (fun ρ => ρ.1.2 → Prop) q46 (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) q45 (HFinset (K q93)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty (K q93)) (supp (μ q93)))
     (IPred (K q93)) (fun i => ⟨⟨PUnit.unit, (fun i => q95 (q97.run i)) i⟩, q98 i⟩) q102 q100 :); (Transfer.doneBase q97.stage _ q103 :) :); (Transfer.discharge _ _ (HFinset (K q93)) _ _ (@Transfer.Prog.rep_readType q94 _ q45 _ _
     (@Transfer.Prog.models_push q94 (PUnit.{1}) _ _ _ _ _ q95 (@Transfer.Prog.models_empty q94) q96)) q104 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q94 (Type _) (Type _)) q106 :) :); (Transfer.doneClose _ _ q108 :)
   have q125 := fun (q110 : Obj.El P.obj) => have q124 := (fun (q111 : ShelfModel.Stage) => have q112 := (@Transfer.tr_std q111 (Type _) (Type _) :); have q123 := (fun (q113 : ShelfModel.Sample → Type _) (q114 : Rep q111 (K q110) q113) =>
     have q121 := (fun (q115 : Reidx q111) (q116 : (i : ShelfModel.Sample) → FMeasure (q113 (q115.run i))) (q117 : Rep q115.stage (μ q110) q116) => have q118 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _
     (K q110) _ (fun i => q113 (q115.run i)) (@Transfer.Prog.models_empty q115.stage) (Rep.reidx q114 q115) :); have q119 := (Transfer.Prog.models_push _ q15 (HMeasure (K q110)) _ (μ q110) _ q116 q118 q117 :);
     have q120 := (@Transfer.Prog.fits q115.stage (Sigma q15) (fun ρ => Finset ρ.1.2) (fun ρ => FMeasure.supp ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) q15 (HMeasure (K q110)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _)
     (GermKit.U.standard (Type _)) Transfer.Prog.empty (K q110)) (μ q110)) (HFinset (K q110)) (fun i => ⟨⟨PUnit.unit, (fun i => q113 (q115.run i)) i⟩, q116 i⟩) q119 (Transfer.Prog.rep_readType _ q45 _ _ q118) :);
     (Transfer.doneBase q115.stage _ q120 :) :); (Transfer.discharge _ _ (HMeasure (K q110)) _ _ (@Transfer.Prog.rep_readType q111 _ q15 _ _ (@Transfer.Prog.models_push q111 (PUnit.{1}) _ _ _ _ _ q113
     (@Transfer.Prog.models_empty q111) q114)) q121 :) :); (Transfer.dischargeFixed _ _ _ _ _ q112 q123 :) :); (Transfer.doneClose _ _ q124 :)
   have q126 := @Transfer.Prog.plot_read _ _ _ _ _ _ q125 (Transfer.Prog.plot_push _ q15 q28 lμ)
   have q127 := @Transfer.Prog.plot_push _ _ q45 _ _ (fun i => supp (μ i)) q28 q126
   have q128 := @Transfer.Prog.plot_push _ _ q72 _ _ (fun i => HFinset.pred (supp (μ i))) q28 (@Transfer.Prog.plot_read _ _ _ _ _ _ q109 q127)
   have q129 := Transfer.Prog.plot_readType _ (fun ρ => Subtype ρ.2) q128
   have q130 := @legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard Type)) q13 P
   have q179 := fun (q131 : Probe) (q132 : Obj.El (Arr q131.obj P.obj)) (q133 : (j : Obj.El q131.obj) → Obj.El (SupportObj (μ (ieval q132 j)))) (q134 : Plot q133) => have q135 := (Plot.app (@legal_ieval_const q131.obj P.obj q132 q131)
     (plot_id q131) :); have q138 := (fun (q136 : Obj.El q131.obj) => @ival._proof_1 (K (ieval q132 q136)) (HFinset.pred (supp (μ (ieval q132 q136)))) (q133 q136) :); have q139 := (@legal_auto _ _ _ (instAllLegalEl (fixed
     (Option Unit))) Transfer.Prog.empty q131 :); have q140 := (Transfer.Prog.plot_push _ (fun ρ => Type _) q139 (Plot.app (Plot.asLegal lK q131) q135) :); have q157 := (fun (q141 : Obj.El q131.obj) => have q156 := (fun
     (q142 : ShelfModel.Stage) => have q143 := (@Transfer.tr_std q142 (Type _) (Type _) :); have q155 := (fun (q144 : ShelfModel.Sample → Type _) (q145 : Rep q142 (K (ieval q132 q141)) q144) => have q153 := (fun (q146 : Reidx q142)
     (q147 : (i : ShelfModel.Sample) → Finset (q144 (q146.run i))) (q148 : Rep q146.stage (supp (μ (ieval q132 q141))) q147) => have q149 := (Transfer.Prog.rep_readType _ q8 _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
     (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q142 _ _ _ q144 q145 q146)) (@Transfer.tr_std _ Type Prop)) :); have q150 := (Transfer.Prog.models_push _ (fun ρ => Type _)
     (GermKit.U.standard (Type _)) _ (K (ieval q132 q141)) _ (fun i => q144 (q146.run i)) (@Transfer.Prog.models_empty q146.stage) (Rep.reidx q145 q146) :); have q151 := (Transfer.Prog.models_push _ q45 (HFinset (K (ieval q132 q141))) _
     (supp (μ (ieval q132 q141))) _ q147 q150 q148 :); have q152 := (@Transfer.Prog.fits q146.stage (Sigma q45) (fun ρ => ρ.1.2 → Prop) q46 (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) q45 (HFinset (K (ieval q132 q141)))
     (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty (K (ieval q132 q141))) (supp (μ (ieval q132 q141)))) (IPred (K (ieval q132 q141))) (fun i => ⟨⟨PUnit.unit, (fun i => q144
     (q146.run i)) i⟩, q147 i⟩) q151 q149 :); (Transfer.doneBase q146.stage _ q152 :) :); (Transfer.discharge _ _ (HFinset (K (ieval q132 q141))) _ _ (@Transfer.Prog.rep_readType q142 _ q45 _ _ (@Transfer.Prog.models_push q142
     (PUnit.{1}) _ _ _ _ _ q144 (@Transfer.Prog.models_empty q142) q145)) q153 :) :); (Transfer.dischargeFixed _ _ _ _ _ q143 q155 :) :); (Transfer.doneClose _ _ q156 :) :); have q173 := (fun (q158 : Obj.El q131.obj) => have q172 := (fun
     (q159 : ShelfModel.Stage) => have q160 := (@Transfer.tr_std q159 (Type _) (Type _) :); have q171 := (fun (q161 : ShelfModel.Sample → Type _) (q162 : Rep q159 (K (ieval q132 q158)) q161) => have q169 := (fun (q163 : Reidx q159)
     (q164 : (i : ShelfModel.Sample) → FMeasure (q161 (q163.run i))) (q165 : Rep q163.stage (μ (ieval q132 q158)) q164) => have q166 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ (K (ieval q132 q158)) _
     (fun i => q161 (q163.run i)) (@Transfer.Prog.models_empty q163.stage) (Rep.reidx q162 q163) :); have q167 := (Transfer.Prog.models_push _ q15 (HMeasure (K (ieval q132 q158))) _ (μ (ieval q132 q158)) _ q164 q166 q165 :);
     have q168 := (@Transfer.Prog.fits q163.stage (Sigma q15) (fun ρ => Finset ρ.1.2) (fun ρ => FMeasure.supp ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) q15 (HMeasure (K (ieval q132 q158))) (Transfer.Prog.push PUnit.{1} (fun ρ =>
     Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty (K (ieval q132 q158))) (μ (ieval q132 q158))) (HFinset (K (ieval q132 q158))) (fun i => ⟨⟨PUnit.unit, (fun i => q161 (q163.run i)) i⟩, q164 i⟩) q167
     (Transfer.Prog.rep_readType _ q45 _ _ q166) :); (Transfer.doneBase q163.stage _ q168 :) :); (Transfer.discharge _ _ (HMeasure (K (ieval q132 q158))) _ _ (@Transfer.Prog.rep_readType q159 _ q15 _ _ (@Transfer.Prog.models_push q159
     (PUnit.{1}) _ _ _ _ _ q161 (@Transfer.Prog.models_empty q159) q162)) q169 :) :); (Transfer.dischargeFixed _ _ _ _ _ q160 q171 :) :); (Transfer.doneClose _ _ q172 :) :); have q174 := (Transfer.Prog.plot_push _ q15 q140 (Plot.app
     (Plot.asLegal lμ q131) q135) :); have q175 := (@Transfer.Prog.plot_push _ _ q45 _ _ (fun i => supp (μ (ieval q132 i))) q140 (@Transfer.Prog.plot_read _ _ _ _ _ _ q173 q174) :); have q176 := (@Transfer.Prog.plot_push _ _ q72 _ _
     (fun i => HFinset.pred (supp (μ (ieval q132 i)))) q140 (@Transfer.Prog.plot_read _ _ _ _ _ _ q157 q175) :); have q177 := (Transfer.Prog.plot_push _ (fun ρ => Subtype ρ.2) q176 q134 :);
     (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.asLegal lf q131) q135) (fun i => ival (q133 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q138 q177) :)
   have q180 := @plot_fun P (fun i => Obj.El (SupportObj (μ i))) (fun i x => Obj.El q13) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn (SupportObj (μ i))) (fun i x => instLawElInternalSpaceDyn q13) (fun i j =>
     f i (ival j)) q179
   have q181 := Transfer.Prog.plot_push _ q81 (Transfer.Prog.plot_push _ q15 q28 lμ) (@plot_ipack _ _ _ this _ q129 q130 q180)
   have q182 := @Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 → ℝ) _ _ (fun i => pad (μ i) (ipack fun j => f i (ival j))) (Transfer.Prog.plot_push _ q15 q28 lμ) (@Transfer.Prog.plot_read _ _ _ _ _ _ q92 q181)
   exact @Transfer.Prog.plot_read _ _ _ _ _ _ q26 q182)



section

variable (μ : HMeasure I)

theorem heval_const (c : ℝˢ) : heval μ (fun _ => c) = mass μ * c := by
  (suffices q0 : ∀ {I : Type u} (μ : FMeasure I) (c : ℝ), (μ.eval fun x => c) = FMeasure.mass μ * c from (by
      set_option backward.isDefEq.respectTransparency false in
      let q9 := fixed ℝ
      let q22 := opackOn (HFinset.pred (supp μ)) fun x => c
      have q32 := fun (q10 : ShelfModel.Stage) => have q30 := (fun (q11 : ShelfModel.Sample → Type u) (q12 : Rep q10 I q11) => have q28 := (fun (q13 : Reidx q10) (q14 : (i : ShelfModel.Sample) → FMeasure (q11 (q13.run i)))
        (q15 : Rep q13.stage μ q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q11 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q12 q13) :);
        have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q9 _ (fun i => ℝ) q16 (@Transfer.tr_std q13.stage Type ℝ) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q17 :);
        have q27 := (fun (q19 : Reidx q13.stage) (q20 : (i : ShelfModel.Sample) → q11 (q13.run (q19.run i)) → ℝ) (q21 : Rep q19.stage q22 q20) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _
        (fun i => q11 (q13.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q12 q13) q19) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure I) _ μ _ (fun i => q14 (q19.run i)) q23
        (Rep.reidx q15 q19) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr I q9) _ q22 _ q20 q24 q21 :); have q26 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.1.2.eval ρ.2) _ q9 _ q25
        (@Transfer.tr_std q19.stage Type ℝ) :); (Transfer.doneBase q19.stage _ q26 :) :); (Transfer.discharge _ _ (Arr I q9) _ _ q18 q27 :) :); (Transfer.discharge _ _ (HMeasure I) _ _ (@Transfer.Prog.rep_readType q10 _ _ _ _
        (@Transfer.Prog.models_push q10 (PUnit.{1}) _ _ _ I _ q11 (@Transfer.Prog.models_empty q10) q12)) q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type (u + 1)) (Type u)) q30 :)
      have q56 := fun (q43 : ShelfModel.Stage) => have q54 := (fun (q44 : ShelfModel.Sample → Type u) (q45 : Rep q43 I q44) => have q52 := (fun (q46 : Reidx q43) (q47 : (i : ShelfModel.Sample) → FMeasure (q44 (q46.run i)))
        (q48 : Rep q46.stage μ q47) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q44 (q46.run i)) (@Transfer.Prog.models_empty q46.stage) (Rep.reidx q45 q46) :);
        have q50 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure I) _ μ _ q47 q49 q48 :); have q51 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => FMeasure.mass ρ.2) _ q9 _ q50 (@Transfer.tr_std q46.stage Type ℝ) :);
        (Transfer.doneBase q46.stage _ q51 :) :); (Transfer.discharge _ _ (HMeasure I) _ _ (@Transfer.Prog.rep_readType q43 _ _ _ _ (@Transfer.Prog.models_push q43 (PUnit.{1}) _ _ _ I _ q44 (@Transfer.Prog.models_empty q43) q45)) q52 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q43 (Type (u + 1)) (Type u)) q54 :)
      have q71 := fun (q1 : ShelfModel.Stage) => have q69 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q67 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → FMeasure (q2 (q4.run i))) (q6 : Rep q4.stage μ q5) =>
        have q39 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q40 := (Transfer.Prog.models_push _ (fun ρ =>
        FMeasure ρ.2) (HMeasure I) _ μ _ q5 q39 q6 :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q56) _ q40 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (mass μ) _ (fun i => FMeasure.mass
        (q5 i)) (@Transfer.Prog.models_empty q4.stage) q57 :); have q65 := (fun (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q4.stage c q7) => have q37 := (fun (q33 : Obj.El I) (q34 : Reidx q4.stage) (q35 : (i : ShelfModel.Sample) → q2 (q4.run
        (q34.run i))) (q36 : Rep q34.stage q33 q35) => Rep.reidx q8 q34 :); have q38 := (opackOn_rep _ _ (fun x => c) _ _ (fun i x => q7 i) (Rep.reidx q3 q4) (@Transfer.tr_std q4.stage Type ℝ) q37 (HFinset.pred (supp μ)) :);
        have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr I q9) _ q22 _ (fun i x => q7 i) q40 q38 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q32) _ q41 :);
        have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ c _ q7 q58 q8 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul (mass μ) c) _ q59 :); have q61 := (Transfer.tr_eq _ _ (heval μ fun x =>
        c) _ _ _ q42 q60 :); have q63 := (fun (q62 : ShelfModel.Sample) => @q0 (q2 (q4.run q62)) (q5 q62) (q7 q62) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q61 q63) :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q4.stage Type ℝ) q65 :) :); (Transfer.discharge _ _ (HMeasure I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q67 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q69 :)
      exact Transfer.doneClose _ _ q71); clear I μ heval_const c; intro I μ c); exact μ.eval_const _

@[simp] theorem heval_one : heval μ (fun _ => 1) = mass μ := by rw [heval_const,mul_one]

@[simp] theorem heval_zero : heval μ (fun _ => 0) = 0 := by rw [heval_const,mul_zero]

theorem hexpect_const (P : HDist I) (c : ℝˢ) : hexpect P (fun _ => c) = c := by
  (suffices q0 : ∀ {I : Type u} (P : FProb I) (c : ℝ), (P.eval fun x => c) = c from (by
      set_option backward.isDefEq.respectTransparency false in
      let q21 := opackOn (HFinset.pred (supp (HDist.measure P))) fun x => c
      have q32 := fun (q9 : ShelfModel.Stage) => have q30 := (fun (q10 : ShelfModel.Sample → Type u) (q11 : Rep q9 I q10) => have q28 := (fun (q12 : Reidx q9) (q13 : (i : ShelfModel.Sample) → FMeasure (q10 (q12.run i))) (q14 : Rep q12.stage
        (HDist.measure P) q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q10 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q11 q12) :);
        have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q15 (@Transfer.tr_std q12.stage Type ℝ) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :);
        have q26 := (fun (q18 : Reidx q12.stage) (q19 : (i : ShelfModel.Sample) → q10 (q12.run (q18.run i)) → ℝ) (q20 : Rep q18.stage q21 q19) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _
        (fun i => q10 (q12.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q11 q12) q18) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure I) _ (HDist.measure P) _ (fun i => q13
        (q18.run i)) q22 (Rep.reidx q14 q18) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr I (fixed ℝ)) _ q21 _ q19 q23 q20 :); have q25 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.1.2.eval ρ.2) _
        (fixed ℝ) _ q24 (@Transfer.tr_std q18.stage Type ℝ) :); (Transfer.doneBase q18.stage _ q25 :) :); (Transfer.discharge _ _ (Arr I (fixed ℝ)) _ _ q17 q26 :) :); (Transfer.discharge _ _ (HMeasure I) _ _
        (@Transfer.Prog.rep_readType q9 _ _ _ _ (@Transfer.Prog.models_push q9 (PUnit.{1}) _ _ _ I _ q10 (@Transfer.Prog.models_empty q9) q11)) q28 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 (Type (u + 1)) (Type u)) q30 :)
      have q48 := fun (q34 : ShelfModel.Stage) => have q46 := (fun (q35 : ShelfModel.Sample → Type u) (q36 : Rep q34 I q35) => have q44 := (fun (q37 : Reidx q34) (q38 : (i : ShelfModel.Sample) → FProb (q35 (q37.run i)))
        (q39 : Rep q37.stage P q38) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q35 (q37.run i)) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx q36 q37) :);
        have q41 := (Transfer.Prog.models_push _ (fun ρ => FProb ρ.2) (HDist I) _ P _ q38 q40 q39 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => FMeasure ρ.2) _ _ q40 :); have q43 := (@Transfer.Prog.fits q37.stage
        ((ρ : (_ : PUnit.{1}) × Type u) × FProb ρ.2) (fun ρ => FMeasure ρ.1.2) (fun ρ => ρ.2.toFMeasure) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => FProb ρ.2) (HDist I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u)
        (GermKit.U.standard (Type u)) Transfer.Prog.empty I) P) (HMeasure I) (fun i => ⟨⟨PUnit.unit, q35 (q37.run i)⟩, q38 i⟩) q41 q42 :); (Transfer.doneBase q37.stage _ q43 :) :); (Transfer.discharge _ _ (HDist I) _ _
        (@Transfer.Prog.rep_readType q34 _ _ _ _ (@Transfer.Prog.models_push q34 (PUnit.{1}) _ _ _ I _ q35 (@Transfer.Prog.models_empty q34) q36)) q44 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q34 (Type (u + 1)) (Type u)) q46 :)
      have q70 := fun (q1 : ShelfModel.Stage) => have q68 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q66 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → FProb (q2 (q4.run i))) (q6 : Rep q4.stage P q5) =>
        have q33 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q49 := (Transfer.Prog.models_push _ (fun ρ =>
        FProb ρ.2) (HDist I) _ P _ q5 q33 q6 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q48) _ q49 :); have q51 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Type u) (fun ρ => FMeasure ρ.2)
        (HMeasure I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) (HDist.measure P) (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i => (q5 i).toFMeasure) q33 q50 :); have q64 := (fun
        (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q4.stage c q7) => have q56 := (fun (q52 : Obj.El I) (q53 : Reidx q4.stage) (q54 : (i : ShelfModel.Sample) → q2 (q4.run (q53.run i))) (q55 : Rep q53.stage q52 q54) => Rep.reidx q8 q53 :);
        have q57 := (opackOn_rep _ _ (fun x => c) _ _ (fun i x => q7 i) (Rep.reidx q3 q4) (@Transfer.tr_std q4.stage Type ℝ) q56 (HFinset.pred (supp (HDist.measure P))) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ)
        (Arr I (fixed ℝ)) _ q21 _ (fun i x => q7 i) q51 q57 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q32) _ q58 :); have q60 := (Transfer.tr_eq _ _ (hexpect P fun x => c) _ _ _ q59 q8 :); have q62 := (fun
        (q61 : ShelfModel.Sample) => @q0 (q2 (q4.run q61)) (q5 q61) (q7 q61) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q60 q62) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℝ) q64 :) :);
        (Transfer.discharge _ _ (HDist I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q66 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q68 :)
      exact Transfer.doneClose _ _ q70); clear I hexpect_const P c; intro I P c); exact P.eval_const _

section
variable [SlimSupport μ] {f g : I → ℝˢ}

theorem heval_mono_on (hf : Legal f) (hg : Legal g) :
    (∀ i ∈ supp μ, f i ≤ g i) → heval μ f ≤ heval μ g := by
  obtain ⟨a,ha⟩ := hf.on_supp μ
  obtain ⟨b,hb⟩ := hg.on_supp μ
  rw [heval_eq_eval _ a ha,heval_eq_eval _ b hb]
  intro h
  have t : ∀ i ∈ supp μ, a i ≤ b i := by
    intro i hi
    rw [ha i hi, hb i hi]
    exact h i hi
  (suffices q0 : ∀ {I : Type u} (μ : FMeasure I) (a b : I → ℝ), (∀ i ∈ FMeasure.supp μ, a i ≤ b i) → μ.eval a ≤ μ.eval b from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard (Type u)
      let q8 := HMeasure I
      let q10 := fixed ℝ
      let q16 := Arr I q10
      have q41 := fun (q27 : ShelfModel.Stage) => have q39 := (fun (q28 : ShelfModel.Sample → Type u) (q29 : Rep q27 I q28) => have q37 := (fun (q30 : Reidx q27) (q31 : (i : ShelfModel.Sample) → FMeasure (q28 (q30.run i)))
        (q32 : Rep q30.stage μ q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q28 (q30.run i)) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx q29 q30) :); have q34 := (Transfer.Prog.models_push _
        (fun ρ => FMeasure ρ.2) q8 _ μ _ q31 q33 q32 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q33 :); have q36 := (@Transfer.Prog.fits q30.stage ((ρ : (_ : PUnit.{1}) × Type u) × FMeasure ρ.2) (fun ρ =>
        Finset ρ.1.2) (fun ρ => FMeasure.supp ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => FMeasure ρ.2) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) q4 Transfer.Prog.empty I) μ) (HFinset I) (fun i =>
        ⟨⟨PUnit.unit, q28 (q30.run i)⟩, q31 i⟩) q34 q35 :); (Transfer.doneBase q30.stage _ q36 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q27 _ _ _ _ (@Transfer.Prog.models_push q27 (PUnit.{1}) _ q4 _ I _ q28
        (@Transfer.Prog.models_empty q27) q29)) q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27 (Type (u + 1)) (Type u)) q39 :)
      have q84 := fun (q63 : ShelfModel.Stage) => have q82 := (fun (q64 : ShelfModel.Sample → Type u) (q65 : Rep q63 I q64) => have q80 := (fun (q66 : Reidx q63) (q67 : (i : ShelfModel.Sample) → FMeasure (q64 (q66.run i)))
        (q68 : Rep q66.stage μ q67) => have q69 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q64 (q66.run i)) (@Transfer.Prog.models_empty q66.stage) (Rep.reidx q65 q66) :); have q70 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ (fun i => ℝ) q69 (@Transfer.tr_std q66.stage Type ℝ) :); have q71 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q70 :); have q79 := (fun (q72 : Reidx q66.stage)
        (q73 : (i : ShelfModel.Sample) → q64 (q66.run (q72.run i)) → ℝ) (q74 : Rep q72.stage a q73) => have q75 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q64 (q66.run (q72.run i)))
        (@Transfer.Prog.models_empty q72.stage) (Rep.reidx (Rep.reidx q65 q66) q72) :); have q76 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q8 _ μ _ (fun i => q67 (q72.run i)) q75 (Rep.reidx q68 q72) :);
        have q77 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q16 _ a _ q73 q76 q74 :); have q78 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.1.2.eval ρ.2) _ q10 _ q77 (@Transfer.tr_std q72.stage Type ℝ) :);
        (Transfer.doneBase q72.stage _ q78 :) :); (Transfer.discharge _ _ q16 _ _ q71 q79 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q63 _ _ _ _ (@Transfer.Prog.models_push q63 (PUnit.{1}) _ q4 _ I _ q64
        (@Transfer.Prog.models_empty q63) q65)) q80 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q63 (Type (u + 1)) (Type u)) q82 :)
      have q112 := fun (q91 : ShelfModel.Stage) => have q110 := (fun (q92 : ShelfModel.Sample → Type u) (q93 : Rep q91 I q92) => have q108 := (fun (q94 : Reidx q91) (q95 : (i : ShelfModel.Sample) → FMeasure (q92 (q94.run i)))
        (q96 : Rep q94.stage μ q95) => have q97 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q92 (q94.run i)) (@Transfer.Prog.models_empty q94.stage) (Rep.reidx q93 q94) :); have q98 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ (fun i => ℝ) q97 (@Transfer.tr_std q94.stage Type ℝ) :); have q99 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q98 :); have q107 := (fun (q100 : Reidx q94.stage)
        (q101 : (i : ShelfModel.Sample) → q92 (q94.run (q100.run i)) → ℝ) (q102 : Rep q100.stage b q101) => have q103 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q92 (q94.run (q100.run i)))
        (@Transfer.Prog.models_empty q100.stage) (Rep.reidx (Rep.reidx q93 q94) q100) :); have q104 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q8 _ μ _ (fun i => q95 (q100.run i)) q103 (Rep.reidx q96 q100) :);
        have q105 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q16 _ b _ q101 q104 q102 :); have q106 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.1.2.eval ρ.2) _ q10 _ q105 (@Transfer.tr_std q100.stage Type ℝ) :);
        (Transfer.doneBase q100.stage _ q106 :) :); (Transfer.discharge _ _ q16 _ _ q99 q107 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q91 _ _ _ _ (@Transfer.Prog.models_push q91 (PUnit.{1}) _ q4 _ I _ q92
        (@Transfer.Prog.models_empty q91) q93)) q108 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q91 (Type (u + 1)) (Type u)) q110 :)
      have q126 := fun (q1 : ShelfModel.Stage) => have q124 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q122 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → FMeasure (q2 (q5.run i)))
        (q7 : Rep q5.stage μ q6) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q11 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ q10 _ (fun i => ℝ) q9 (@Transfer.tr_std q5.stage Type ℝ) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q121 := (fun (q13 : Reidx q5.stage)
        (q14 : (i : ShelfModel.Sample) → q2 (q5.run (q13.run i)) → ℝ) (q15 : Rep q13.stage a q14) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q5.run (q13.run i)))
        (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q5) q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ (fun i => ℝ) q17 (@Transfer.tr_std q13.stage Type ℝ) :);
        have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :); have q120 := (fun (q20 : Reidx q13.stage) (q21 : (i : ShelfModel.Sample) → q2 (q5.run (q13.run (q20.run i))) → ℝ) (q22 : Rep q20.stage b q21) =>
        have q59 := (fun (q23 : Obj.El I) (q24 : Reidx q20.stage) (q25 : (i : ShelfModel.Sample) → q2 (q5.run (q13.run (q20.run (q24.run i))))) (q26 : Rep q24.stage q23 q25) => have q42 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q5) q13) q20) q24 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q5.run (q13.run (q20.run (q24.run i))))) (@Transfer.Prog.models_empty q24.stage) q42 :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q8 _ μ _ (fun i => q6 (q13.run (q20.run (q24.run i)))) q43 (Rep.reidx (Rep.reidx (Rep.reidx q7 q13) q20) q24) :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q41) _ q44 :); have q46 := (@Transfer.Prog.models_push q24.stage ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) q4 Transfer.Prog.empty I) (supp μ)
        (fun i => ⟨PUnit.unit, q2 (q5.run (q13.run (q20.run (q24.run i))))⟩) (fun i => FMeasure.supp (q6 (q13.run (q20.run (q24.run i))))) q43 q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q23 _ q25 q46 q26 :);
        have q48 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ (fun i => ℝ) q43 (@Transfer.tr_std q24.stage Type ℝ) :);
        have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q16 _ a _ (fun i => q14 (q20.run (q24.run i))) q49 (Rep.reidx (Rep.reidx q15 q20) q24) :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) I _ q23 _ q25 q50 q26 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q10 a q23) _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (ieval a q23) _ (fun i => q14 (q20.run (q24.run i))
        (q25 i)) (@Transfer.Prog.models_empty q24.stage) q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q16 _ b _ (fun i => q21 (q24.run i)) q49 (@Rep.reidx _ q16 _ b q21 q22 q24) :);
        have q55 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q23 _ q25 q54 q26 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q10 b q23) _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _
        (ieval b q23) _ (fun i => q21 (q24.run i) (q25 i)) q53 q56 :); have q58 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q57 :); (Transfer.tr_arrow _ _ _ _ q48 q58 :) :); have q60 := (Transfer.tr_all _ _ (fun i =>
        i ∈ supp μ → ieval a i ≤ ieval b i) (fun i i_1 => i_1 ∈ FMeasure.supp (q6 (q13.run (q20.run i))) → q14 (q20.run i) i_1 ≤ q21 i i_1) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q13) q20) q59 :); have q119 := (fun (q61 : Reidx q20.stage)
        (q62 : ∀ (i : ShelfModel.Sample), ∀ i_1 ∈ FMeasure.supp (q6 (q13.run (q20.run (q61.run i)))), q14 (q20.run (q61.run i)) i_1 ≤ q21 (q61.run i) i_1) => have q85 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q13) q20) q61 :);
        have q86 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q5.run (q13.run (q20.run (q61.run i))))) (@Transfer.Prog.models_empty q61.stage) q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ =>
        FMeasure ρ.2) q8 _ μ _ (fun i => q6 (q13.run (q20.run (q61.run i)))) q86 (Rep.reidx (Rep.reidx (Rep.reidx q7 q13) q20) q61) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q16 _ a _ (fun i => q14 (q20.run
        (q61.run i))) q87 (Rep.reidx (Rep.reidx q15 q20) q61) :); have q89 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q84) _ q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (eval μ a) _ (fun i => (q6
        (q13.run (q20.run (q61.run i)))).eval (q14 (q20.run (q61.run i)))) (@Transfer.Prog.models_empty q61.stage) q89 :); have q113 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q112) _
        (@Transfer.Prog.models_push _ _ _ q16 _ b _ _ q87 (@Rep.reidx _ q16 _ b q21 q22 q61)) :); have q114 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (eval μ b) _ (fun i => (q6 (q13.run (q20.run (q61.run i)))).eval (q21
        (q61.run i))) q90 q113 :); have q115 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q114 :); have q117 := (fun (q116 : ShelfModel.Sample) => q0 _ _ _ (q62 q116) :); (Transfer.doneBase q61.stage _
        (Transfer.finish _ _ q115 q117) :) :); (Transfer.dischargeProof _ _ _ t _ q60 q119 :) :); (Transfer.discharge _ _ q16 _ _ q19 q120 :) :); (Transfer.discharge _ _ q16 _ _ q12 q121 :) :); (Transfer.discharge _ _ q8 _ _
        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q122 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q124 :)
      exact Transfer.doneClose _ _ q126); rename_i qc0; clear I μ qc0 f g heval_mono_on hf hg a ha b hb h t; intro I μ a b t)
  exact μ.mono_on t

theorem heval_mono (hf : Legal f) (hg : Legal g) (h : ∀ i, f i ≤ g i) :
    heval μ f ≤ heval μ g := heval_mono_on μ hf hg fun i _ => h i

theorem heval_congr (hf : Legal f) (hg : Legal g) (h : ∀ i ∈ supp μ, f i = g i) :
    heval μ f = heval μ g :=
  (heval_mono_on μ hf hg fun i hi => (h i hi).le).antisymm
    (heval_mono_on μ hg hf fun i hi => (h i hi).ge)

theorem heval_add (hf : Legal f) (hg : Legal g) :
    heval μ (fun i => f i + g i) = heval μ f + heval μ g := by
  obtain ⟨a,ha⟩ := hf.on_supp μ
  obtain ⟨b,hb⟩ := hg.on_supp μ
  rw [← heval_congr μ (f := fun i => a i + b i) (g := fun i => f i + g i)
      (by exact fun I_1 => plot_fun fun J r x a_1 => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
        (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Plot.app (legal_ieval_const a J) a_1)) (Plot.app (legal_ieval_const b J) a_1)))
        (by exact fun I_1 => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
        (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Plot.app (hf J) a)) (Plot.app (hg J) a))) (fun i hi => by rw [ha i hi,hb i hi]),
    ← heval_congr μ (by exact fun I_1 => legal_ieval_const a I_1) (by exact fun I => hf I) ha,
    ← heval_congr μ (by exact fun I_1 => legal_ieval_const b I_1) (by exact fun I => hg I) hb]
  (suffices q0 : ∀ {I : Type u} (μ : FMeasure I) (a b : I → ℝ), (μ.eval fun i => a i + b i) = (μ.eval fun x => a x) + μ.eval fun x => b x from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard (Type u)
      let q8 := HMeasure I
      let q10 := GermKit.U.standard Type
      let q11 := fixed ℝ
      let q17 := Arr I q11
      let q36 := HFinset.pred (supp μ)
      let q37 := opackOn q36 fun i => ieval a i + ieval b i
      have q47 := fun (q24 : ShelfModel.Stage) => have q45 := (fun (q25 : ShelfModel.Sample → Type u) (q26 : Rep q24 I q25) => have q43 := (fun (q27 : Reidx q24) (q28 : (i : ShelfModel.Sample) → FMeasure (q25 (q27.run i)))
        (q29 : Rep q27.stage μ q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q25 (q27.run i)) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx q26 q27) :); have q31 := (Transfer.Prog.models_push _
        (fun ρ => Type) q10 _ q11 _ (fun i => ℝ) q30 (@Transfer.tr_std q27.stage Type ℝ) :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :); have q42 := (fun (q33 : Reidx q27.stage)
        (q34 : (i : ShelfModel.Sample) → q25 (q27.run (q33.run i)) → ℝ) (q35 : Rep q33.stage q37 q34) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q25 (q27.run (q33.run i)))
        (@Transfer.Prog.models_empty q33.stage) (Rep.reidx (Rep.reidx q26 q27) q33) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q8 _ μ _ (fun i => q28 (q33.run i)) q38 (Rep.reidx q29 q33) :);
        have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q17 _ q37 _ q34 q39 q35 :); have q41 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.1.2.eval ρ.2) _ q11 _ q40 (@Transfer.tr_std q33.stage Type ℝ) :);
        (Transfer.doneBase q33.stage _ q41 :) :); (Transfer.discharge _ _ q17 _ _ q32 q42 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q24 _ _ _ _ (@Transfer.Prog.models_push q24 (PUnit.{1}) _ q4 _ I _ q25
        (@Transfer.Prog.models_empty q24) q26)) q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 (Type (u + 1)) (Type u)) q45 :)
      have q70 := @instAddHy._proof_1 ℝ Real.instAdd (heval μ (ieval a)) (heval μ (ieval b))
      let q83 := opackOn q36 (ieval a)
      have q93 := fun (q71 : ShelfModel.Stage) => have q91 := (fun (q72 : ShelfModel.Sample → Type u) (q73 : Rep q71 I q72) => have q89 := (fun (q74 : Reidx q71) (q75 : (i : ShelfModel.Sample) → FMeasure (q72 (q74.run i)))
        (q76 : Rep q74.stage μ q75) => have q77 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q72 (q74.run i)) (@Transfer.Prog.models_empty q74.stage) (Rep.reidx q73 q74) :); have q78 := (Transfer.Prog.models_push _
        (fun ρ => Type) q10 _ q11 _ (fun i => ℝ) q77 (@Transfer.tr_std q74.stage Type ℝ) :); have q79 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q78 :); have q88 := (fun (q80 : Reidx q74.stage)
        (q81 : (i : ShelfModel.Sample) → q72 (q74.run (q80.run i)) → ℝ) (q82 : Rep q80.stage q83 q81) => have q84 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q72 (q74.run (q80.run i)))
        (@Transfer.Prog.models_empty q80.stage) (Rep.reidx (Rep.reidx q73 q74) q80) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q8 _ μ _ (fun i => q75 (q80.run i)) q84 (Rep.reidx q76 q80) :);
        have q86 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q17 _ q83 _ q81 q85 q82 :); have q87 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.1.2.eval ρ.2) _ q11 _ q86 (@Transfer.tr_std q80.stage Type ℝ) :);
        (Transfer.doneBase q80.stage _ q87 :) :); (Transfer.discharge _ _ q17 _ _ q79 q88 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q71 _ _ _ _ (@Transfer.Prog.models_push q71 (PUnit.{1}) _ q4 _ I _ q72
        (@Transfer.Prog.models_empty q71) q73)) q89 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q71 (Type (u + 1)) (Type u)) q91 :)
      let q121 := opackOn q36 (ieval b)
      have q131 := fun (q109 : ShelfModel.Stage) => have q129 := (fun (q110 : ShelfModel.Sample → Type u) (q111 : Rep q109 I q110) => have q127 := (fun (q112 : Reidx q109) (q113 : (i : ShelfModel.Sample) → FMeasure (q110 (q112.run i)))
        (q114 : Rep q112.stage μ q113) => have q115 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q110 (q112.run i)) (@Transfer.Prog.models_empty q112.stage) (Rep.reidx q111 q112) :);
        have q116 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ (fun i => ℝ) q115 (@Transfer.tr_std q112.stage Type ℝ) :); have q117 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q116 :); have q126 := (fun
        (q118 : Reidx q112.stage) (q119 : (i : ShelfModel.Sample) → q110 (q112.run (q118.run i)) → ℝ) (q120 : Rep q118.stage q121 q119) => have q122 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q110 (q112.run
        (q118.run i))) (@Transfer.Prog.models_empty q118.stage) (Rep.reidx (Rep.reidx q111 q112) q118) :); have q123 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q8 _ μ _ (fun i => q113 (q118.run i)) q122
        (Rep.reidx q114 q118) :); have q124 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q17 _ q121 _ q119 q123 q120 :); have q125 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.1.2.eval ρ.2) _ q11 _ q124
        (@Transfer.tr_std q118.stage Type ℝ) :); (Transfer.doneBase q118.stage _ q125 :) :); (Transfer.discharge _ _ q17 _ _ q117 q126 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q109 _ _ _ _
        (@Transfer.Prog.models_push q109 (PUnit.{1}) _ q4 _ I _ q110 (@Transfer.Prog.models_empty q109) q111)) q127 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q109 (Type (u + 1)) (Type u)) q129 :)
      have q158 := fun (q1 : ShelfModel.Stage) => have q156 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q154 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → FMeasure (q2 (q5.run i)))
        (q7 : Rep q5.stage μ q6) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q12 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q10 _ q11 _ (fun i => ℝ) q9 (@Transfer.tr_std q5.stage Type ℝ) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q153 := (fun (q14 : Reidx q5.stage) (q15 : (i : ShelfModel.Sample) → q2
        (q5.run (q14.run i)) → ℝ) (q16 : Rep q14.stage a q15) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q5.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx
        (Rep.reidx q3 q5) q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ (fun i => ℝ) q18 (@Transfer.tr_std q14.stage Type ℝ) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :);
        have q152 := (fun (q21 : Reidx q14.stage) (q22 : (i : ShelfModel.Sample) → q2 (q5.run (q14.run (q21.run i))) → ℝ) (q23 : Rep q21.stage b q22) => have q64 := (fun (q48 : Obj.El I) (q49 : Reidx q21.stage)
        (q50 : (i : ShelfModel.Sample) → q2 (q5.run (q14.run (q21.run (q49.run i))))) (q51 : Rep q49.stage q48 q50) => have q52 := (@instAddHy._proof_1 ℝ Real.instAdd (ieval a q48) (ieval b q48) :); have q53 := (Rep.reidx (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q5) q14) q21) q49 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q5.run (q14.run (q21.run (q49.run i))))) (@Transfer.Prog.models_empty q49.stage) q53 :);
        have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ (fun i => ℝ) q54 (@Transfer.tr_std q49.stage Type ℝ) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q17 _ a _ (fun i => q15 (q21.run
        (q49.run i))) q55 (Rep.reidx (Rep.reidx q16 q21) q49) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q48 _ q50 q56 q51 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q11 a q48) _ q57 :);
        have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (ieval a q48) _ (fun i => q15 (q21.run (q49.run i)) (q50 i)) (@Transfer.Prog.models_empty q49.stage) q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ρ.2) q17 _ b _ (fun i => q22 (q49.run i)) q55 (@Rep.reidx _ q17 _ b q22 q23 q49) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q48 _ q50 q60 q51 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 I q11 b q48) _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (ieval b q48) _ (fun i => q22 (q49.run i) (q50 i)) q59 q62 :); (Transfer.Prog.rep_read _ _ _ _ _ q52 _ q63 :) :);
        have q65 := (opackOn_rep _ _ (fun i => ieval a i + ieval b i) _ _ (fun i i_1 => q15 (q21.run i) i_1 + q22 i i_1) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q14) q21) (@Transfer.tr_std q21.stage Type ℝ) q64 q36 :);
        have q66 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q5.run (q14.run (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q14) q21) :);
        have q67 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q8 _ μ _ (fun i => q6 (q14.run (q21.run i))) q66 (Rep.reidx (Rep.reidx q7 q14) q21) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q17 _ q37 _
        (fun i i_1 => q15 (q21.run i) i_1 + q22 i i_1) q67 q65 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q47) _ q68 :); have q104 := (fun (q94 : Obj.El I) (q95 : Reidx q21.stage)
        (q96 : (i : ShelfModel.Sample) → q2 (q5.run (q14.run (q21.run (q95.run i))))) (q97 : Rep q95.stage q94 q96) => have q98 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q14) q21) q95 :); have q99 := (Transfer.Prog.models_push _
        (fun ρ => Type u) q4 _ I _ (fun i => q2 (q5.run (q14.run (q21.run (q95.run i))))) (@Transfer.Prog.models_empty q95.stage) q98 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ (fun i => ℝ) q99
        (@Transfer.tr_std q95.stage Type ℝ) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q17 _ a _ (fun i => q15 (q21.run (q95.run i))) q100 (Rep.reidx (Rep.reidx q16 q21) q95) :);
        have q102 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q94 _ q96 q101 q97 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q11 a q94) _ q102 :) :); have q105 := (opackOn_rep _ _ (ieval a) _ _ (fun i x => q15
        (q21.run i) x) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q14) q21) (@Transfer.tr_std q21.stage Type ℝ) q104 q36 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q17 _ q83 _ (fun i x => q15 (q21.run i) x) q67 q105 :);
        have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q93) _ q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (heval μ (ieval a)) _ (fun i => (q6 (q14.run (q21.run i))).eval fun x => q15
        (q21.run i) x) (@Transfer.Prog.models_empty q21.stage) q107 :); have q142 := (fun (q132 : Obj.El I) (q133 : Reidx q21.stage) (q134 : (i : ShelfModel.Sample) → q2 (q5.run (q14.run (q21.run (q133.run i)))))
        (q135 : Rep q133.stage q132 q134) => have q136 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q14) q21) q133 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q5.run (q14.run (q21.run
        (q133.run i))))) (@Transfer.Prog.models_empty q133.stage) q136 :); have q138 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ (fun i => ℝ) q137 (@Transfer.tr_std q133.stage Type ℝ) :);
        have q139 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q17 _ b _ (fun i => q22 (q133.run i)) q138 (Rep.reidx q23 q133) :); have q140 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q132 _ q134 q139 q135 :);
        (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q11 b q132) _ q140 :) :); have q143 := (opackOn_rep _ _ (ieval b) _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q14) q21) (@Transfer.tr_std q21.stage Type ℝ) q142 q36 :);
        have q144 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q17 _ q121 _ (fun i x => q22 i x) q67 q143 :); have q145 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q131) _ q144 :);
        have q146 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (heval μ (ieval b)) _ (fun i => (q6 (q14.run (q21.run i))).eval fun x => q22 i x) q108 q145 :); have q147 := (Transfer.tr_eq _ _ (heval μ fun i =>
        ieval a i + ieval b i) _ _ _ q69 (Transfer.Prog.rep_read _ _ _ _ _ q70 _ q146) :); have q150 := (fun (q148 : ShelfModel.Sample) => @q0 (q2 (q5.run (q14.run (q21.run q148)))) (q6 (q14.run (q21.run q148))) (q15 (q21.run q148))
        (q22 q148) :); (Transfer.doneBase q21.stage _ (Transfer.finish _ _ q147 q150) :) :); (Transfer.discharge _ _ q17 _ _ q20 q152 :) :); (Transfer.discharge _ _ q17 _ _ q13 q153 :) :); (Transfer.discharge _ _ q8 _ _
        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q154 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q156 :)
      exact Transfer.doneClose _ _ q158); rename_i qc0; clear I μ qc0 f g heval_add hf hg a ha b hb; intro I μ a b); exact μ.eval_add ..

theorem heval_sub (hf : Legal f) (hg : Legal g) :
    heval μ (fun i => f i - g i) = heval μ f - heval μ g := by
  obtain ⟨a,ha⟩ := hf.on_supp μ
  obtain ⟨b,hb⟩ := hg.on_supp μ
  rw [← heval_congr μ (f := fun i => a i - b i) (g := fun i => f i - g i)
      (by exact fun I_1 => plot_fun fun J r x a_1 => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 - ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
        (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Plot.app (legal_ieval_const a J) a_1)) (Plot.app (legal_ieval_const b J) a_1)))
        (by exact fun I_1 => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 - ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
        (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Plot.app (hf J) a)) (Plot.app (hg J) a))) (fun i hi => by rw [ha i hi,hb i hi]),
    ← heval_congr μ (by exact fun I_1 => legal_ieval_const a I_1) (by exact fun I => hf I) ha,
    ← heval_congr μ (by exact fun I_1 => legal_ieval_const b I_1) (by exact fun I => hg I) hb]
  (suffices q0 : ∀ {I : Type u} (μ : FMeasure I) (a b : I → ℝ), (μ.eval fun i => a i - b i) = (μ.eval fun x => a x) - μ.eval fun x => b x from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard (Type u)
      let q8 := HMeasure I
      let q10 := GermKit.U.standard Type
      let q11 := fixed ℝ
      let q17 := Arr I q11
      let q36 := HFinset.pred (supp μ)
      let q37 := opackOn q36 fun i => ieval a i - ieval b i
      have q47 := fun (q24 : ShelfModel.Stage) => have q45 := (fun (q25 : ShelfModel.Sample → Type u) (q26 : Rep q24 I q25) => have q43 := (fun (q27 : Reidx q24) (q28 : (i : ShelfModel.Sample) → FMeasure (q25 (q27.run i)))
        (q29 : Rep q27.stage μ q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q25 (q27.run i)) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx q26 q27) :); have q31 := (Transfer.Prog.models_push _
        (fun ρ => Type) q10 _ q11 _ (fun i => ℝ) q30 (@Transfer.tr_std q27.stage Type ℝ) :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :); have q42 := (fun (q33 : Reidx q27.stage)
        (q34 : (i : ShelfModel.Sample) → q25 (q27.run (q33.run i)) → ℝ) (q35 : Rep q33.stage q37 q34) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q25 (q27.run (q33.run i)))
        (@Transfer.Prog.models_empty q33.stage) (Rep.reidx (Rep.reidx q26 q27) q33) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q8 _ μ _ (fun i => q28 (q33.run i)) q38 (Rep.reidx q29 q33) :);
        have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q17 _ q37 _ q34 q39 q35 :); have q41 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.1.2.eval ρ.2) _ q11 _ q40 (@Transfer.tr_std q33.stage Type ℝ) :);
        (Transfer.doneBase q33.stage _ q41 :) :); (Transfer.discharge _ _ q17 _ _ q32 q42 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q24 _ _ _ _ (@Transfer.Prog.models_push q24 (PUnit.{1}) _ q4 _ I _ q25
        (@Transfer.Prog.models_empty q24) q26)) q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 (Type (u + 1)) (Type u)) q45 :)
      have q70 := @instSubHy._proof_1 ℝ Real.instSub (heval μ (ieval a)) (heval μ (ieval b))
      let q83 := opackOn q36 (ieval a)
      have q93 := fun (q71 : ShelfModel.Stage) => have q91 := (fun (q72 : ShelfModel.Sample → Type u) (q73 : Rep q71 I q72) => have q89 := (fun (q74 : Reidx q71) (q75 : (i : ShelfModel.Sample) → FMeasure (q72 (q74.run i)))
        (q76 : Rep q74.stage μ q75) => have q77 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q72 (q74.run i)) (@Transfer.Prog.models_empty q74.stage) (Rep.reidx q73 q74) :); have q78 := (Transfer.Prog.models_push _
        (fun ρ => Type) q10 _ q11 _ (fun i => ℝ) q77 (@Transfer.tr_std q74.stage Type ℝ) :); have q79 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q78 :); have q88 := (fun (q80 : Reidx q74.stage)
        (q81 : (i : ShelfModel.Sample) → q72 (q74.run (q80.run i)) → ℝ) (q82 : Rep q80.stage q83 q81) => have q84 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q72 (q74.run (q80.run i)))
        (@Transfer.Prog.models_empty q80.stage) (Rep.reidx (Rep.reidx q73 q74) q80) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q8 _ μ _ (fun i => q75 (q80.run i)) q84 (Rep.reidx q76 q80) :);
        have q86 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q17 _ q83 _ q81 q85 q82 :); have q87 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.1.2.eval ρ.2) _ q11 _ q86 (@Transfer.tr_std q80.stage Type ℝ) :);
        (Transfer.doneBase q80.stage _ q87 :) :); (Transfer.discharge _ _ q17 _ _ q79 q88 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q71 _ _ _ _ (@Transfer.Prog.models_push q71 (PUnit.{1}) _ q4 _ I _ q72
        (@Transfer.Prog.models_empty q71) q73)) q89 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q71 (Type (u + 1)) (Type u)) q91 :)
      let q121 := opackOn q36 (ieval b)
      have q131 := fun (q109 : ShelfModel.Stage) => have q129 := (fun (q110 : ShelfModel.Sample → Type u) (q111 : Rep q109 I q110) => have q127 := (fun (q112 : Reidx q109) (q113 : (i : ShelfModel.Sample) → FMeasure (q110 (q112.run i)))
        (q114 : Rep q112.stage μ q113) => have q115 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q110 (q112.run i)) (@Transfer.Prog.models_empty q112.stage) (Rep.reidx q111 q112) :);
        have q116 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ (fun i => ℝ) q115 (@Transfer.tr_std q112.stage Type ℝ) :); have q117 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q116 :); have q126 := (fun
        (q118 : Reidx q112.stage) (q119 : (i : ShelfModel.Sample) → q110 (q112.run (q118.run i)) → ℝ) (q120 : Rep q118.stage q121 q119) => have q122 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q110 (q112.run
        (q118.run i))) (@Transfer.Prog.models_empty q118.stage) (Rep.reidx (Rep.reidx q111 q112) q118) :); have q123 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q8 _ μ _ (fun i => q113 (q118.run i)) q122
        (Rep.reidx q114 q118) :); have q124 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q17 _ q121 _ q119 q123 q120 :); have q125 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.1.2.eval ρ.2) _ q11 _ q124
        (@Transfer.tr_std q118.stage Type ℝ) :); (Transfer.doneBase q118.stage _ q125 :) :); (Transfer.discharge _ _ q17 _ _ q117 q126 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q109 _ _ _ _
        (@Transfer.Prog.models_push q109 (PUnit.{1}) _ q4 _ I _ q110 (@Transfer.Prog.models_empty q109) q111)) q127 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q109 (Type (u + 1)) (Type u)) q129 :)
      have q158 := fun (q1 : ShelfModel.Stage) => have q156 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q154 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → FMeasure (q2 (q5.run i)))
        (q7 : Rep q5.stage μ q6) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q12 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q10 _ q11 _ (fun i => ℝ) q9 (@Transfer.tr_std q5.stage Type ℝ) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q153 := (fun (q14 : Reidx q5.stage) (q15 : (i : ShelfModel.Sample) → q2
        (q5.run (q14.run i)) → ℝ) (q16 : Rep q14.stage a q15) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q5.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx
        (Rep.reidx q3 q5) q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ (fun i => ℝ) q18 (@Transfer.tr_std q14.stage Type ℝ) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :);
        have q152 := (fun (q21 : Reidx q14.stage) (q22 : (i : ShelfModel.Sample) → q2 (q5.run (q14.run (q21.run i))) → ℝ) (q23 : Rep q21.stage b q22) => have q64 := (fun (q48 : Obj.El I) (q49 : Reidx q21.stage)
        (q50 : (i : ShelfModel.Sample) → q2 (q5.run (q14.run (q21.run (q49.run i))))) (q51 : Rep q49.stage q48 q50) => have q52 := (@instSubHy._proof_1 ℝ Real.instSub (ieval a q48) (ieval b q48) :); have q53 := (Rep.reidx (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q5) q14) q21) q49 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q5.run (q14.run (q21.run (q49.run i))))) (@Transfer.Prog.models_empty q49.stage) q53 :);
        have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ (fun i => ℝ) q54 (@Transfer.tr_std q49.stage Type ℝ) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q17 _ a _ (fun i => q15 (q21.run
        (q49.run i))) q55 (Rep.reidx (Rep.reidx q16 q21) q49) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q48 _ q50 q56 q51 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q11 a q48) _ q57 :);
        have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (ieval a q48) _ (fun i => q15 (q21.run (q49.run i)) (q50 i)) (@Transfer.Prog.models_empty q49.stage) q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ρ.2) q17 _ b _ (fun i => q22 (q49.run i)) q55 (@Rep.reidx _ q17 _ b q22 q23 q49) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q48 _ q50 q60 q51 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 I q11 b q48) _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (ieval b q48) _ (fun i => q22 (q49.run i) (q50 i)) q59 q62 :); (Transfer.Prog.rep_read _ _ _ _ _ q52 _ q63 :) :);
        have q65 := (opackOn_rep _ _ (fun i => ieval a i - ieval b i) _ _ (fun i i_1 => q15 (q21.run i) i_1 - q22 i i_1) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q14) q21) (@Transfer.tr_std q21.stage Type ℝ) q64 q36 :);
        have q66 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q5.run (q14.run (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q14) q21) :);
        have q67 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q8 _ μ _ (fun i => q6 (q14.run (q21.run i))) q66 (Rep.reidx (Rep.reidx q7 q14) q21) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q17 _ q37 _
        (fun i i_1 => q15 (q21.run i) i_1 - q22 i i_1) q67 q65 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q47) _ q68 :); have q104 := (fun (q94 : Obj.El I) (q95 : Reidx q21.stage)
        (q96 : (i : ShelfModel.Sample) → q2 (q5.run (q14.run (q21.run (q95.run i))))) (q97 : Rep q95.stage q94 q96) => have q98 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q14) q21) q95 :); have q99 := (Transfer.Prog.models_push _
        (fun ρ => Type u) q4 _ I _ (fun i => q2 (q5.run (q14.run (q21.run (q95.run i))))) (@Transfer.Prog.models_empty q95.stage) q98 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ (fun i => ℝ) q99
        (@Transfer.tr_std q95.stage Type ℝ) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q17 _ a _ (fun i => q15 (q21.run (q95.run i))) q100 (Rep.reidx (Rep.reidx q16 q21) q95) :);
        have q102 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q94 _ q96 q101 q97 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q11 a q94) _ q102 :) :); have q105 := (opackOn_rep _ _ (ieval a) _ _ (fun i x => q15
        (q21.run i) x) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q14) q21) (@Transfer.tr_std q21.stage Type ℝ) q104 q36 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q17 _ q83 _ (fun i x => q15 (q21.run i) x) q67 q105 :);
        have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q93) _ q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (heval μ (ieval a)) _ (fun i => (q6 (q14.run (q21.run i))).eval fun x => q15
        (q21.run i) x) (@Transfer.Prog.models_empty q21.stage) q107 :); have q142 := (fun (q132 : Obj.El I) (q133 : Reidx q21.stage) (q134 : (i : ShelfModel.Sample) → q2 (q5.run (q14.run (q21.run (q133.run i)))))
        (q135 : Rep q133.stage q132 q134) => have q136 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q14) q21) q133 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q5.run (q14.run (q21.run
        (q133.run i))))) (@Transfer.Prog.models_empty q133.stage) q136 :); have q138 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ (fun i => ℝ) q137 (@Transfer.tr_std q133.stage Type ℝ) :);
        have q139 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q17 _ b _ (fun i => q22 (q133.run i)) q138 (Rep.reidx q23 q133) :); have q140 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q132 _ q134 q139 q135 :);
        (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q11 b q132) _ q140 :) :); have q143 := (opackOn_rep _ _ (ieval b) _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q14) q21) (@Transfer.tr_std q21.stage Type ℝ) q142 q36 :);
        have q144 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q17 _ q121 _ (fun i x => q22 i x) q67 q143 :); have q145 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q131) _ q144 :);
        have q146 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (heval μ (ieval b)) _ (fun i => (q6 (q14.run (q21.run i))).eval fun x => q22 i x) q108 q145 :); have q147 := (Transfer.tr_eq _ _ (heval μ fun i =>
        ieval a i - ieval b i) _ _ _ q69 (Transfer.Prog.rep_read _ _ _ _ _ q70 _ q146) :); have q150 := (fun (q148 : ShelfModel.Sample) => @q0 (q2 (q5.run (q14.run (q21.run q148)))) (q6 (q14.run (q21.run q148))) (q15 (q21.run q148))
        (q22 q148) :); (Transfer.doneBase q21.stage _ (Transfer.finish _ _ q147 q150) :) :); (Transfer.discharge _ _ q17 _ _ q20 q152 :) :); (Transfer.discharge _ _ q17 _ _ q13 q153 :) :); (Transfer.discharge _ _ q8 _ _
        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q154 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q156 :)
      exact Transfer.doneClose _ _ q158); rename_i qc0; clear I μ qc0 f g heval_sub hf hg a ha b hb; intro I μ a b); exact μ.eval_sub ..

theorem heval_mul (c : ℝˢ) (hf : Legal f) :
    heval μ (fun i => c * f i) = c * heval μ f := by
  obtain ⟨a,ha⟩ := hf.on_supp μ
  rw [← heval_congr μ (f := fun i => c * a i) (g := fun i => c * f i)
      (by exact fun I_1 => plot_fun fun J r x a_1 => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto
        (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty c) J) (Plot.app (legal_ieval_const a J) a_1)))
        (by exact fun I_1 => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto
        (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty c) J) (Plot.app (hf J) a))) (fun i hi => by rw [ha i hi]),
    ← heval_congr μ (by exact fun I_1 => legal_ieval_const a I_1) (by exact fun I => hf I) ha]
  (suffices q0 : ∀ {I : Type u} (μ : FMeasure I) (c : ℝ) (a : I → ℝ), (μ.eval fun i => c * a i) = c * μ.eval fun x => a x from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard (Type u)
      let q10 := fixed ℝ
      let q17 := Arr I q10
      let q30 := HFinset.pred (supp μ)
      let q31 := opackOn q30 fun i => c * ieval a i
      have q41 := fun (q18 : ShelfModel.Stage) => have q39 := (fun (q19 : ShelfModel.Sample → Type u) (q20 : Rep q18 I q19) => have q37 := (fun (q21 : Reidx q18) (q22 : (i : ShelfModel.Sample) → FMeasure (q19 (q21.run i)))
        (q23 : Rep q21.stage μ q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q19 (q21.run i)) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx q20 q21) :); have q25 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ (fun i => ℝ) q24 (@Transfer.tr_std q21.stage Type ℝ) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q25 :); have q36 := (fun (q27 : Reidx q21.stage)
        (q28 : (i : ShelfModel.Sample) → q19 (q21.run (q27.run i)) → ℝ) (q29 : Rep q27.stage q31 q28) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q19 (q21.run (q27.run i)))
        (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx q20 q21) q27) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure I) _ μ _ (fun i => q22 (q27.run i)) q32 (Rep.reidx q23 q27) :);
        have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q17 _ q31 _ q28 q33 q29 :); have q35 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.1.2.eval ρ.2) _ q10 _ q34 (@Transfer.tr_std q27.stage Type ℝ) :);
        (Transfer.doneBase q27.stage _ q35 :) :); (Transfer.discharge _ _ q17 _ _ q26 q36 :) :); (Transfer.discharge _ _ (HMeasure I) _ _ (@Transfer.Prog.rep_readType q18 _ _ _ _ (@Transfer.Prog.models_push q18 (PUnit.{1}) _ q4 _ I _ q19
        (@Transfer.Prog.models_empty q18) q20)) q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 (Type (u + 1)) (Type u)) q39 :)
      have q60 := @instMulHy._proof_1 ℝ Real.instMul c (heval μ (ieval a))
      let q74 := opackOn q30 (ieval a)
      have q84 := fun (q62 : ShelfModel.Stage) => have q82 := (fun (q63 : ShelfModel.Sample → Type u) (q64 : Rep q62 I q63) => have q80 := (fun (q65 : Reidx q62) (q66 : (i : ShelfModel.Sample) → FMeasure (q63 (q65.run i)))
        (q67 : Rep q65.stage μ q66) => have q68 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q63 (q65.run i)) (@Transfer.Prog.models_empty q65.stage) (Rep.reidx q64 q65) :); have q69 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ (fun i => ℝ) q68 (@Transfer.tr_std q65.stage Type ℝ) :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q69 :); have q79 := (fun (q71 : Reidx q65.stage)
        (q72 : (i : ShelfModel.Sample) → q63 (q65.run (q71.run i)) → ℝ) (q73 : Rep q71.stage q74 q72) => have q75 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q63 (q65.run (q71.run i)))
        (@Transfer.Prog.models_empty q71.stage) (Rep.reidx (Rep.reidx q64 q65) q71) :); have q76 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure I) _ μ _ (fun i => q66 (q71.run i)) q75 (Rep.reidx q67 q71) :);
        have q77 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q17 _ q74 _ q72 q76 q73 :); have q78 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.1.2.eval ρ.2) _ q10 _ q77 (@Transfer.tr_std q71.stage Type ℝ) :);
        (Transfer.doneBase q71.stage _ q78 :) :); (Transfer.discharge _ _ q17 _ _ q70 q79 :) :); (Transfer.discharge _ _ (HMeasure I) _ _ (@Transfer.Prog.rep_readType q62 _ _ _ _ (@Transfer.Prog.models_push q62 (PUnit.{1}) _ q4 _ I _ q63
        (@Transfer.Prog.models_empty q62) q64)) q80 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q62 (Type (u + 1)) (Type u)) q82 :)
      have q111 := fun (q1 : ShelfModel.Stage) => have q109 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q107 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → FMeasure (q2 (q5.run i)))
        (q7 : Rep q5.stage μ q6) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q12 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ q10 _ (fun i => ℝ) q11 (@Transfer.tr_std q5.stage Type ℝ) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q105 := (fun (q8 : ShelfModel.Sample → ℝ)
        (q9 : Rep q5.stage c q8) => have q104 := (fun (q14 : Reidx q5.stage) (q15 : (i : ShelfModel.Sample) → q2 (q5.run (q14.run i)) → ℝ) (q16 : Rep q14.stage a q15) => have q54 := (fun (q42 : Obj.El I) (q43 : Reidx q14.stage)
        (q44 : (i : ShelfModel.Sample) → q2 (q5.run (q14.run (q43.run i)))) (q45 : Rep q43.stage q42 q44) => have q46 := (@instMulHy._proof_1 ℝ Real.instMul c (ieval a q42) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ c _
        (fun i => q8 (q14.run (q43.run i))) (@Transfer.Prog.models_empty q43.stage) (Rep.reidx (Rep.reidx q9 q14) q43) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q5.run (q14.run (q43.run i))))
        (@Transfer.Prog.models_empty q43.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q14) q43) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ (fun i => ℝ) q48
        (@Transfer.tr_std q43.stage Type ℝ) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q17 _ a _ (fun i => q15 (q43.run i)) q49 (Rep.reidx q16 q43) :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) I _ q42 _ q44 q50 q45 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q10 a q42) _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (ieval a q42) _ (fun i => q15 (q43.run i)
        (q44 i)) q47 q52 :); (Transfer.Prog.rep_read _ _ _ _ _ q46 _ q53 :) :); have q55 := (opackOn_rep _ _ (fun i => c * ieval a i) _ _ (fun i i_1 => q8 (q14.run i) * q15 i i_1) (Rep.reidx (Rep.reidx q3 q5) q14)
        (@Transfer.tr_std q14.stage Type ℝ) q54 q30 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q5.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q3 q5) q14) :);
        have q57 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure I) _ μ _ (fun i => q6 (q14.run i)) q56 (Rep.reidx q7 q14) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q17 _ q31 _ (fun i i_1 => q8
        (q14.run i) * q15 i i_1) q57 q55 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q41) _ q58 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ c _ (fun i => q8 (q14.run i))
        (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q9 q14) :); have q94 := (fun (q85 : Obj.El I) (q86 : Reidx q14.stage) (q87 : (i : ShelfModel.Sample) → q2 (q5.run (q14.run (q86.run i)))) (q88 : Rep q86.stage q85 q87) =>
        have q89 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q5.run (q14.run (q86.run i)))) (@Transfer.Prog.models_empty q86.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q14) q86) :);
        have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ (fun i => ℝ) q89 (@Transfer.tr_std q86.stage Type ℝ) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q17 _ a _ (fun i =>
        q15 (q86.run i)) q90 (Rep.reidx q16 q86) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q85 _ q87 q91 q88 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q10 a q85) _ q92 :) :);
        have q95 := (opackOn_rep _ _ (ieval a) _ _ _ (Rep.reidx (Rep.reidx q3 q5) q14) (@Transfer.tr_std q14.stage Type ℝ) q94 q30 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q17 _ q74 _ (fun i x =>
        q15 i x) q57 q95 :); have q97 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q84) _ q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (heval μ (ieval a)) _ (fun i => (q6 (q14.run i)).eval fun x =>
        q15 i x) q61 q97 :); have q99 := (Transfer.tr_eq _ _ (heval μ fun i => c * ieval a i) _ _ _ q59 (Transfer.Prog.rep_read _ _ _ _ _ q60 _ q98) :); have q102 := (fun (q100 : ShelfModel.Sample) => @q0 (q2 (q5.run (q14.run q100))) (q6
        (q14.run q100)) (q8 (q14.run q100)) (q15 q100) :); (Transfer.doneBase q14.stage _ (Transfer.finish _ _ q99 q102) :) :); (Transfer.discharge _ _ q17 _ _ q13 q104 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q5.stage Type ℝ) q105 :) :); (Transfer.discharge _ _ (HMeasure I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ I _ q2
        (@Transfer.Prog.models_empty q1) q3)) q107 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q109 :)
      exact Transfer.doneClose _ _ q111); rename_i qc0; clear I μ qc0 f heval_mul c hf a ha; intro I μ c a); exact μ.eval_mul ..


set_option maxHeartbeats 4000000 in
theorem heval_cs (hf : Legal f) (hg : Legal g) :
    heval μ (fun i => f i * g i) ^ 2 ≤
      heval μ (fun i => f i ^ 2) * heval μ (fun i => g i ^ 2) := by
  obtain ⟨a,ha⟩ := hf.on_supp μ
  obtain ⟨b,hb⟩ := hg.on_supp μ
  rw [← heval_congr μ (f := fun i => a i * b i) (g := fun i => f i * g i)
      (by exact fun I_1 => plot_fun fun J r x a_1 => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
        (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Plot.app (legal_ieval_const a J) a_1)) (Plot.app (legal_ieval_const b J) a_1)))
        (by exact fun I_1 => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
        (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Plot.app (hf J) a)) (Plot.app (hg J) a))) (fun i hi => by rw [ha i hi,hb i hi]),
    ← heval_congr μ (f := fun i => a i ^ 2) (g := fun i => f i ^ 2)
      (by exact fun I_1 => plot_fun fun J r x a_1 => Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.2 ^ 2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Plot.app
        (legal_ieval_const a J) a_1))) (by exact fun I_1 => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.2 ^ 2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ)
        (legal_auto Transfer.Prog.empty J) (Plot.app (hf J) a))) (fun i hi => by rw [ha i hi]),
    ← heval_congr μ (f := fun i => b i ^ 2) (g := fun i => g i ^ 2)
      (by exact fun I_1 => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.2 ^ 2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Plot.app
        (legal_ieval_const b J) a))) (by exact fun I_1 => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.2 ^ 2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ)
        (legal_auto Transfer.Prog.empty J) (Plot.app (hg J) a))) (fun i hi => by rw [hb i hi])]
  (suffices q0 : ∀ {I : Type u} (μ : FMeasure I) (a b : I → ℝ), (μ.eval fun i => a i * b i) ^ 2 ≤ (μ.eval fun i => a i ^ 2) * μ.eval fun i => b i ^ 2 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard (Type u)
      let q8 := HMeasure I
      let q10 := GermKit.U.standard Type
      let q11 := fixed ℝ
      let q17 := Arr I q11
      let q24 := heval μ fun i => ieval a i * ieval b i
      have q25 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 q24
      let q38 := HFinset.pred (supp μ)
      let q39 := opackOn q38 fun i => ieval a i * ieval b i
      have q49 := fun (q26 : ShelfModel.Stage) => have q47 := (fun (q27 : ShelfModel.Sample → Type u) (q28 : Rep q26 I q27) => have q45 := (fun (q29 : Reidx q26) (q30 : (i : ShelfModel.Sample) → FMeasure (q27 (q29.run i)))
        (q31 : Rep q29.stage μ q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q27 (q29.run i)) (@Transfer.Prog.models_empty q29.stage) (Rep.reidx q28 q29) :); have q33 := (Transfer.Prog.models_push _
        (fun ρ => Type) q10 _ q11 _ (fun i => ℝ) q32 (@Transfer.tr_std q29.stage Type ℝ) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q33 :); have q44 := (fun (q35 : Reidx q29.stage)
        (q36 : (i : ShelfModel.Sample) → q27 (q29.run (q35.run i)) → ℝ) (q37 : Rep q35.stage q39 q36) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q27 (q29.run (q35.run i)))
        (@Transfer.Prog.models_empty q35.stage) (Rep.reidx (Rep.reidx q28 q29) q35) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q8 _ μ _ (fun i => q30 (q35.run i)) q40 (Rep.reidx q31 q35) :);
        have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q17 _ q39 _ q36 q41 q37 :); have q43 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.1.2.eval ρ.2) _ q11 _ q42 (@Transfer.tr_std q35.stage Type ℝ) :);
        (Transfer.doneBase q35.stage _ q43 :) :); (Transfer.discharge _ _ q17 _ _ q34 q44 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q26 _ _ _ _ (@Transfer.Prog.models_push q26 (PUnit.{1}) _ q4 _ I _ q27
        (@Transfer.Prog.models_empty q26) q28)) q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 (Type (u + 1)) (Type u)) q47 :)
      let q74 := heval μ fun i => ieval a i ^ 2
      let q75 := heval μ fun i => ieval b i ^ 2
      let q88 := opackOn q38 fun i => ieval a i ^ 2
      have q98 := fun (q76 : ShelfModel.Stage) => have q96 := (fun (q77 : ShelfModel.Sample → Type u) (q78 : Rep q76 I q77) => have q94 := (fun (q79 : Reidx q76) (q80 : (i : ShelfModel.Sample) → FMeasure (q77 (q79.run i)))
        (q81 : Rep q79.stage μ q80) => have q82 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q77 (q79.run i)) (@Transfer.Prog.models_empty q79.stage) (Rep.reidx q78 q79) :); have q83 := (Transfer.Prog.models_push _
        (fun ρ => Type) q10 _ q11 _ (fun i => ℝ) q82 (@Transfer.tr_std q79.stage Type ℝ) :); have q84 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q83 :); have q93 := (fun (q85 : Reidx q79.stage)
        (q86 : (i : ShelfModel.Sample) → q77 (q79.run (q85.run i)) → ℝ) (q87 : Rep q85.stage q88 q86) => have q89 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q77 (q79.run (q85.run i)))
        (@Transfer.Prog.models_empty q85.stage) (Rep.reidx (Rep.reidx q78 q79) q85) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q8 _ μ _ (fun i => q80 (q85.run i)) q89 (Rep.reidx q81 q85) :);
        have q91 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q17 _ q88 _ q86 q90 q87 :); have q92 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.1.2.eval ρ.2) _ q11 _ q91 (@Transfer.tr_std q85.stage Type ℝ) :);
        (Transfer.doneBase q85.stage _ q92 :) :); (Transfer.discharge _ _ q17 _ _ q84 q93 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q76 _ _ _ _ (@Transfer.Prog.models_push q76 (PUnit.{1}) _ q4 _ I _ q77
        (@Transfer.Prog.models_empty q76) q78)) q94 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q76 (Type (u + 1)) (Type u)) q96 :)
      let q128 := opackOn q38 fun i => ieval b i ^ 2
      have q138 := fun (q116 : ShelfModel.Stage) => have q136 := (fun (q117 : ShelfModel.Sample → Type u) (q118 : Rep q116 I q117) => have q134 := (fun (q119 : Reidx q116) (q120 : (i : ShelfModel.Sample) → FMeasure (q117 (q119.run i)))
        (q121 : Rep q119.stage μ q120) => have q122 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q117 (q119.run i)) (@Transfer.Prog.models_empty q119.stage) (Rep.reidx q118 q119) :);
        have q123 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ (fun i => ℝ) q122 (@Transfer.tr_std q119.stage Type ℝ) :); have q124 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q123 :); have q133 := (fun
        (q125 : Reidx q119.stage) (q126 : (i : ShelfModel.Sample) → q117 (q119.run (q125.run i)) → ℝ) (q127 : Rep q125.stage q128 q126) => have q129 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q117 (q119.run
        (q125.run i))) (@Transfer.Prog.models_empty q125.stage) (Rep.reidx (Rep.reidx q118 q119) q125) :); have q130 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q8 _ μ _ (fun i => q120 (q125.run i)) q129
        (Rep.reidx q121 q125) :); have q131 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q17 _ q128 _ q126 q130 q127 :); have q132 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.1.2.eval ρ.2) _ q11 _ q131
        (@Transfer.tr_std q125.stage Type ℝ) :); (Transfer.doneBase q125.stage _ q132 :) :); (Transfer.discharge _ _ q17 _ _ q124 q133 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q116 _ _ _ _
        (@Transfer.Prog.models_push q116 (PUnit.{1}) _ q4 _ I _ q117 (@Transfer.Prog.models_empty q116) q118)) q134 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q116 (Type (u + 1)) (Type u)) q136 :)
      have q169 := fun (q1 : ShelfModel.Stage) => have q167 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q165 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → FMeasure (q2 (q5.run i)))
        (q7 : Rep q5.stage μ q6) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q12 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q10 _ q11 _ (fun i => ℝ) q9 (@Transfer.tr_std q5.stage Type ℝ) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q164 := (fun (q14 : Reidx q5.stage) (q15 : (i : ShelfModel.Sample) → q2
        (q5.run (q14.run i)) → ℝ) (q16 : Rep q14.stage a q15) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q5.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx
        (Rep.reidx q3 q5) q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ (fun i => ℝ) q18 (@Transfer.tr_std q14.stage Type ℝ) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :);
        have q163 := (fun (q21 : Reidx q14.stage) (q22 : (i : ShelfModel.Sample) → q2 (q5.run (q14.run (q21.run i))) → ℝ) (q23 : Rep q21.stage b q22) => have q66 := (fun (q50 : Obj.El I) (q51 : Reidx q21.stage)
        (q52 : (i : ShelfModel.Sample) → q2 (q5.run (q14.run (q21.run (q51.run i))))) (q53 : Rep q51.stage q50 q52) => have q54 := (@instMulHy._proof_1 ℝ Real.instMul (ieval a q50) (ieval b q50) :); have q55 := (Rep.reidx (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q5) q14) q21) q51 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q5.run (q14.run (q21.run (q51.run i))))) (@Transfer.Prog.models_empty q51.stage) q55 :);
        have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ (fun i => ℝ) q56 (@Transfer.tr_std q51.stage Type ℝ) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q17 _ a _ (fun i => q15 (q21.run
        (q51.run i))) q57 (Rep.reidx (Rep.reidx q16 q21) q51) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q50 _ q52 q58 q53 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q11 a q50) _ q59 :);
        have q61 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (ieval a q50) _ (fun i => q15 (q21.run (q51.run i)) (q52 i)) (@Transfer.Prog.models_empty q51.stage) q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ρ.2) q17 _ b _ (fun i => q22 (q51.run i)) q57 (@Rep.reidx _ q17 _ b q22 q23 q51) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q50 _ q52 q62 q53 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 I q11 b q50) _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (ieval b q50) _ (fun i => q22 (q51.run i) (q52 i)) q61 q64 :); (Transfer.Prog.rep_read _ _ _ _ _ q54 _ q65 :) :);
        have q67 := (opackOn_rep _ _ (fun i => ieval a i * ieval b i) _ _ (fun i i_1 => q15 (q21.run i) i_1 * q22 i i_1) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q14) q21) (@Transfer.tr_std q21.stage Type ℝ) q66 q38 :);
        have q68 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q5.run (q14.run (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q14) q21) :);
        have q69 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q8 _ μ _ (fun i => q6 (q14.run (q21.run i))) q68 (Rep.reidx (Rep.reidx q7 q14) q21) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q17 _ q39 _
        (fun i i_1 => q15 (q21.run i) i_1 * q22 i i_1) q69 q67 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q49) _ q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q24 _ (fun i => (q6 (q14.run
        (q21.run i))).eval fun i_1 => q15 (q21.run i) i_1 * q22 i i_1) (@Transfer.Prog.models_empty q21.stage) q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (q24 ^ 2) _ (fun i => ((q6 (q14.run (q21.run i))).eval
        fun i_1 => q15 (q21.run i) i_1 * q22 i i_1) ^ 2) (@Transfer.Prog.models_empty q21.stage) (Transfer.Prog.rep_read _ _ _ _ _ q25 _ q72) :); have q111 := (fun (q99 : Obj.El I) (q100 : Reidx q21.stage)
        (q101 : (i : ShelfModel.Sample) → q2 (q5.run (q14.run (q21.run (q100.run i))))) (q102 : Rep q100.stage q99 q101) => have q103 := (@instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 (ieval a q99) :); have q104 := (Rep.reidx (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q5) q14) q21) q100 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q5.run (q14.run (q21.run (q100.run i))))) (@Transfer.Prog.models_empty q100.stage) q104 :);
        have q106 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ (fun i => ℝ) q105 (@Transfer.tr_std q100.stage Type ℝ) :); have q107 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q17 _ a _ (fun i => q15 (q21.run
        (q100.run i))) q106 (Rep.reidx (Rep.reidx q16 q21) q100) :); have q108 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q99 _ q101 q107 q102 :); have q109 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 I q11 a q99) _ q108 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (ieval a q99) _ (fun i => q15 (q21.run (q100.run i)) (q101 i)) (@Transfer.Prog.models_empty q100.stage) q109 :);
        (Transfer.Prog.rep_read _ _ _ _ _ q103 _ q110 :) :); have q112 := (opackOn_rep _ _ (fun i => ieval a i ^ 2) _ _ (fun i i_1 => q15 (q21.run i) i_1 ^ 2) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q14) q21)
        (@Transfer.tr_std q21.stage Type ℝ) q111 q38 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q17 _ q88 _ (fun i i_1 => q15 (q21.run i) i_1 ^ 2) q69 q112 :); have q114 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q98) _ q113 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q74 _ (fun i => (q6 (q14.run (q21.run i))).eval fun i_1 => q15 (q21.run i) i_1 ^ 2)
        (@Transfer.Prog.models_empty q21.stage) q114 :); have q151 := (fun (q139 : Obj.El I) (q140 : Reidx q21.stage) (q141 : (i : ShelfModel.Sample) → q2 (q5.run (q14.run (q21.run (q140.run i))))) (q142 : Rep q140.stage q139 q141) =>
        have q143 := (@instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 (ieval b q139) :); have q144 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q14) q21) q140 :); have q145 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _
        (fun i => q2 (q5.run (q14.run (q21.run (q140.run i))))) (@Transfer.Prog.models_empty q140.stage) q144 :); have q146 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ (fun i => ℝ) q145
        (@Transfer.tr_std q140.stage Type ℝ) :); have q147 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q17 _ b _ (fun i => q22 (q140.run i)) q146 (Rep.reidx q23 q140) :); have q148 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) I _ q139 _ q141 q147 q142 :); have q149 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q11 b q139) _ q148 :); have q150 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (ieval b q139) _ (fun i => q22 (q140.run i)
        (q141 i)) (@Transfer.Prog.models_empty q140.stage) q149 :); (Transfer.Prog.rep_read _ _ _ _ _ q143 _ q150 :) :); have q152 := (opackOn_rep _ _ (fun i => ieval b i ^ 2) _ _ (fun i i_1 => q22 i i_1 ^ 2) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q5) q14) q21) (@Transfer.tr_std q21.stage Type ℝ) q151 q38 :); have q153 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q17 _ q128 _ (fun i i_1 => q22 i i_1 ^ 2) q69 q152 :);
        have q154 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q138) _ q153 :); have q155 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q75 _ (fun i => (q6 (q14.run (q21.run i))).eval fun i_1 =>
        q22 i i_1 ^ 2) q115 q154 :); have q156 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q74 q75) _ q155 :); have q157 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (q74 * q75) _ (fun i => ((q6 (q14.run
        (q21.run i))).eval fun i_1 => q15 (q21.run i) i_1 ^ 2) * (q6 (q14.run (q21.run i))).eval fun i_1 => q22 i i_1 ^ 2) q73 q156 :); have q158 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q157 :); have q161 := (fun
        (q159 : ShelfModel.Sample) => @q0 (q2 (q5.run (q14.run (q21.run q159)))) (q6 (q14.run (q21.run q159))) (q15 (q21.run q159)) (q22 q159) :); (Transfer.doneBase q21.stage _ (Transfer.finish _ _ q158 q161) :) :);
        (Transfer.discharge _ _ q17 _ _ q20 q163 :) :); (Transfer.discharge _ _ q17 _ _ q13 q164 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ I _ q2
        (@Transfer.Prog.models_empty q1) q3)) q165 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q167 :)
      exact Transfer.doneClose _ _ q169); rename_i qc0; clear I μ qc0 f g heval_cs hf hg a ha b hb; intro I μ a b); exact μ.cs ..

end

variable [Testable I] {f : I → ℝˢ}

theorem heval_dirac (i : I) (hf : Legal f) : heval (dirac i) f = f i := by
  obtain ⟨f,rfl⟩ := hf.internal
  (suffices q0 : ∀ {I : Type u} (i : I) (f : I → ℝ), ((FMeasure.dirac i).eval fun x => f x) = f i from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard (Type u)
      let q14 := Arr I (fixed ℝ)
      let q21 := dirac i
      let q28 := opackOn (HFinset.pred (supp q21)) (ieval f)
      have q38 := fun (q15 : ShelfModel.Stage) => have q36 := (fun (q16 : ShelfModel.Sample → Type u) (q17 : Rep q15 I q16) => have q34 := (fun (q18 : Reidx q15) (q19 : (i : ShelfModel.Sample) → FMeasure (q16 (q18.run i)))
        (q20 : Rep q18.stage q21 q19) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q16 (q18.run i)) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx q17 q18) :); have q23 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q22 (@Transfer.tr_std q18.stage Type ℝ) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q33 := (fun (q25 : Reidx q18.stage)
        (q26 : (i : ShelfModel.Sample) → q16 (q18.run (q25.run i)) → ℝ) (q27 : Rep q25.stage q28 q26) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q16 (q18.run (q25.run i)))
        (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx q17 q18) q25) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure I) _ q21 _ (fun i => q19 (q25.run i)) q29 (Rep.reidx q20 q25) :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q14 _ q28 _ q26 q30 q27 :); have q32 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.1.2.eval ρ.2) _ (fixed ℝ) _ q31 (@Transfer.tr_std q25.stage Type ℝ) :);
        (Transfer.doneBase q25.stage _ q32 :) :); (Transfer.discharge _ _ q14 _ _ q24 q33 :) :); (Transfer.discharge _ _ (HMeasure I) _ _ (@Transfer.Prog.rep_readType q15 _ _ _ _ (@Transfer.Prog.models_push q15 (PUnit.{1}) _ q4 _ I _ q16
        (@Transfer.Prog.models_empty q15) q17)) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 (Type (u + 1)) (Type u)) q36 :)
      have q53 := fun (q40 : ShelfModel.Stage) => have q51 := (fun (q41 : ShelfModel.Sample → Type u) (q42 : Rep q40 I q41) => have q50 := (fun (q43 : Reidx q40) (q44 : (i : ShelfModel.Sample) → q41 (q43.run i))
        (q45 : Rep q43.stage i q44) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q41 (q43.run i)) (@Transfer.Prog.models_empty q43.stage) (Rep.reidx q42 q43) :); have q47 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2) I _ i _ q44 q46 q45 :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => FMeasure ρ.2) _ _ q46 :); have q49 := (@Transfer.Prog.fits q43.stage ((ρ : (_ : PUnit.{1}) × Type u) × ρ.2) (fun ρ => FMeasure ρ.1.2)
        (fun ρ => FMeasure.dirac ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2) I (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) q4 Transfer.Prog.empty I) i) (HMeasure I) (fun i => ⟨⟨PUnit.unit, q41
        (q43.run i)⟩, q44 i⟩) q47 q48 :); (Transfer.doneBase q43.stage _ q49 :) :); (Transfer.discharge _ _ _ _ _ q42 q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q40 (Type (u + 1)) (Type u)) q51 :)
      have q79 := fun (q1 : ShelfModel.Stage) => have q77 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q76 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → q2 (q5.run i)) (q7 : Rep q5.stage i q6) =>
        have q8 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q8 (@Transfer.tr_std q5.stage Type ℝ) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q75 := (fun (q11 : Reidx q5.stage)
        (q12 : (i : ShelfModel.Sample) → q2 (q5.run (q11.run i)) → ℝ) (q13 : Rep q11.stage f q12) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q5.run (q11.run i)))
        (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q5) q11) :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q53) _ (@Transfer.Prog.models_push _ _ _ I _ i _ _ q39
        (@Rep.reidx _ I _ i q6 q7 q11)) :); have q55 := (@Transfer.Prog.models_push q11.stage ((_ : PUnit.{1}) × Type u) (fun ρ => FMeasure ρ.2) (HMeasure I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) q4 Transfer.Prog.empty I) q21
        (fun i => ⟨PUnit.unit, q2 (q5.run (q11.run i))⟩) (fun i => FMeasure.dirac (q6 (q11.run i))) q39 q54 :); have q65 := (fun (q56 : Obj.El I) (q57 : Reidx q11.stage) (q58 : (i : ShelfModel.Sample) → q2 (q5.run (q11.run (q57.run i))))
        (q59 : Rep q57.stage q56 q58) => have q60 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q5.run (q11.run (q57.run i)))) (@Transfer.Prog.models_empty q57.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q5) q11) q57) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q60 (@Transfer.tr_std q57.stage Type ℝ) :); have q62 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2 → ρ.2) q14 _ f _ (fun i => q12 (q57.run i)) q61 (Rep.reidx q13 q57) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q56 _ q58 q62 q59 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I
        (fixed ℝ) f q56) _ q63 :) :); have q66 := (opackOn_rep _ _ (ieval f) _ _ _ (Rep.reidx (Rep.reidx q3 q5) q11) (@Transfer.tr_std q11.stage Type ℝ) q65 (HFinset.pred (supp q21)) :); have q67 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ℝ) q14 _ q28 _ (fun i x => q12 i x) q55 q66 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ q67 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed ℝ) f i) _
        (@Transfer.Prog.models_push _ _ _ I _ i _ _ (@Transfer.Prog.models_push _ _ _ q14 _ f _ q12 (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q39 (@Transfer.tr_std q11.stage Type ℝ)) q13) (@Rep.reidx _ I _ i q6 q7 q11)) :);
        have q70 := (Transfer.tr_eq _ _ (heval q21 (ieval f)) (ieval f i) _ _ q68 q69 :); have q73 := (fun (q71 : ShelfModel.Sample) => @q0 (q2 (q5.run (q11.run q71))) (q6 (q11.run q71)) (q12 q71) :); (Transfer.doneBase q11.stage _
        (Transfer.finish _ _ q70 q73) :) :); (Transfer.discharge _ _ q14 _ _ q10 q75 :) :); (Transfer.discharge _ _ _ _ _ q3 q76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q77 :)
      exact Transfer.doneClose _ _ q79); rename_i qc0; clear I qc0 i f hf; intro I i f); rfl

theorem heval_normalize (h) (hf : Legal f) :
    hexpect (normalize μ h) f = heval μ f / mass μ := by
  obtain ⟨f,rfl⟩ := hf.internal
  (suffices q0 : ∀ {I : Type u} (μ : FMeasure I) (h : 0 < FMeasure.mass μ) (f : I → ℝ), ((FMeasure.normalize μ (normalize._proof_1 ⟨⟨⟨PUnit.unit, I⟩, μ⟩, h⟩)).eval fun x => f x) = (μ.eval fun x => f x) / FMeasure.mass μ from (by
      set_option backward.isDefEq.respectTransparency false in
      let q7 := HMeasure I
      let q8 := fixed ℝ
      have q23 := fun (q10 : ShelfModel.Stage) => have q21 := (fun (q11 : ShelfModel.Sample → Type u) (q12 : Rep q10 I q11) => have q19 := (fun (q13 : Reidx q10) (q14 : (i : ShelfModel.Sample) → FMeasure (q11 (q13.run i)))
        (q15 : Rep q13.stage μ q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q11 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q12 q13) :);
        have q17 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q7 _ μ _ q14 q16 q15 :); have q18 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => FMeasure.mass ρ.2) _ q8 _ q17 (@Transfer.tr_std q13.stage Type ℝ) :);
        (Transfer.doneBase q13.stage _ q18 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q10 _ _ _ _ (@Transfer.Prog.models_push q10 (PUnit.{1}) _ _ _ I _ q11 (@Transfer.Prog.models_empty q10) q12)) q19 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type (u + 1)) (Type u)) q21 :)
      let q37 := Arr I q8
      let q44 := HDist.measure (normalize μ h)
      let q51 := opackOn (HFinset.pred (supp q44)) (ieval f)
      have q61 := fun (q38 : ShelfModel.Stage) => have q59 := (fun (q39 : ShelfModel.Sample → Type u) (q40 : Rep q38 I q39) => have q57 := (fun (q41 : Reidx q38) (q42 : (i : ShelfModel.Sample) → FMeasure (q39 (q41.run i)))
        (q43 : Rep q41.stage q44 q42) => have q45 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q39 (q41.run i)) (@Transfer.Prog.models_empty q41.stage) (Rep.reidx q40 q41) :);
        have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _ (fun i => ℝ) q45 (@Transfer.tr_std q41.stage Type ℝ) :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q46 :);
        have q56 := (fun (q48 : Reidx q41.stage) (q49 : (i : ShelfModel.Sample) → q39 (q41.run (q48.run i)) → ℝ) (q50 : Rep q48.stage q51 q49) => have q52 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _
        (fun i => q39 (q41.run (q48.run i))) (@Transfer.Prog.models_empty q48.stage) (Rep.reidx (Rep.reidx q40 q41) q48) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q7 _ q44 _ (fun i => q42 (q48.run i)) q52
        (Rep.reidx q43 q48) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q37 _ q51 _ q49 q53 q50 :); have q55 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.1.2.eval ρ.2) _ q8 _ q54
        (@Transfer.tr_std q48.stage Type ℝ) :); (Transfer.doneBase q48.stage _ q55 :) :); (Transfer.discharge _ _ q37 _ _ q47 q56 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q38 _ _ _ _ (@Transfer.Prog.models_push q38
        (PUnit.{1}) _ _ _ I _ q39 (@Transfer.Prog.models_empty q38) q40)) q57 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q38 (Type (u + 1)) (Type u)) q59 :)
      have q77 := fun (q63 : ShelfModel.Stage) => have q75 := (fun (q64 : ShelfModel.Sample → Type u) (q65 : Rep q63 I q64) => have q73 := (fun (q66 : Reidx q63) (q67 : (i : ShelfModel.Sample) → FProb (q64 (q66.run i))) (q68 : Rep q66.stage
        (normalize μ h) q67) => have q69 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q64 (q66.run i)) (@Transfer.Prog.models_empty q66.stage) (Rep.reidx q65 q66) :);
        have q70 := (Transfer.Prog.models_push _ (fun ρ => FProb ρ.2) (HDist I) _ (normalize μ h) _ q67 q69 q68 :); have q71 := (Transfer.Prog.rep_readType _ (fun ρ => FMeasure ρ.2) _ _ q69 :); have q72 := (@Transfer.Prog.fits q66.stage
        ((ρ : (_ : PUnit.{1}) × Type u) × FProb ρ.2) (fun ρ => FMeasure ρ.1.2) (fun ρ => ρ.2.toFMeasure) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => FProb ρ.2) (HDist I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u)
        (GermKit.U.standard (Type u)) Transfer.Prog.empty I) (normalize μ h)) q7 (fun i => ⟨⟨PUnit.unit, q64 (q66.run i)⟩, q67 i⟩) q70 q71 :); (Transfer.doneBase q66.stage _ q72 :) :); (Transfer.discharge _ _ (HDist I) _ _
        (@Transfer.Prog.rep_readType q63 _ _ _ _ (@Transfer.Prog.models_push q63 (PUnit.{1}) _ _ _ I _ q64 (@Transfer.Prog.models_empty q63) q65)) q73 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q63 (Type (u + 1)) (Type u)) q75 :)
      let q92 := Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => FMeasure ρ.2) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) μ
      have q100 := fun (q78 : ShelfModel.Stage) => have q98 := (fun (q79 : ShelfModel.Sample → Type u) (q80 : Rep q78 I q79) => have q96 := (fun (q81 : Reidx q78) (q82 : (i : ShelfModel.Sample) → FMeasure (q79 (q81.run i)))
        (q83 : Rep q81.stage μ q82) => have q84 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q81.stage) (@Transfer.tr_std q81.stage ℝ 0) :); have q85 := (Transfer.Prog.models_push _
        (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q79 (q81.run i)) (@Transfer.Prog.models_empty q81.stage) (Rep.reidx q80 q81) :); have q86 := (Transfer.Prog.models_push _ (fun ρ =>
        FMeasure ρ.2) q7 _ μ _ q82 q85 q83 :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q23) _ q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (mass μ) _ (fun i => FMeasure.mass
        (q82 i)) q84 q87 :); have q89 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q88 :); have q95 := (fun (q90 : Reidx q81.stage) (q91 : ∀ (i : ShelfModel.Sample), 0 < FMeasure.mass (q82 (q90.run i))) =>
        have q93 := (@Transfer.Prog.models_assumeProof q90.stage ((ρ : (_ : PUnit.{1}) × Type u) × FMeasure ρ.2) (fun ρ => 0 < FMeasure.mass ρ.2) _ q92 h (fun i => ⟨⟨PUnit.unit, q79 (q81.run (q90.run i))⟩, q82 (q90.run i)⟩) q91
        (@Transfer.Prog.models_push _ _ _ q7 _ μ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ I _ (Rep.reidx q80 q81) q90)) (@Rep.reidx _ q7 _ μ q82 q83 q90)) :);
        have q94 := (Transfer.Prog.fits _ (fun ρ => FProb ρ.1.1.2) (fun ρ => FMeasure.normalize ρ.1.2 ρ.2) _ (HDist I) _ q93 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ I _ (Rep.reidx q80 q81) q90))) :); (Transfer.doneBase q90.stage _ q94 :) :); (Transfer.dischargeProof _ _ _ h _ q89 q95 :) :); (Transfer.discharge _ _ q7 _ _
        (@Transfer.Prog.rep_readType q78 _ _ _ _ (@Transfer.Prog.models_push q78 (PUnit.{1}) _ _ _ I _ q79 (@Transfer.Prog.models_empty q78) q80)) q96 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q78 (Type (u + 1)) (Type u)) q98 :)
      have q122 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (heval μ (ieval f)) (mass μ)
      let q135 := opackOn (HFinset.pred (supp μ)) (ieval f)
      have q145 := fun (q123 : ShelfModel.Stage) => have q143 := (fun (q124 : ShelfModel.Sample → Type u) (q125 : Rep q123 I q124) => have q141 := (fun (q126 : Reidx q123) (q127 : (i : ShelfModel.Sample) → FMeasure (q124 (q126.run i)))
        (q128 : Rep q126.stage μ q127) => have q129 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q124 (q126.run i)) (@Transfer.Prog.models_empty q126.stage) (Rep.reidx q125 q126) :);
        have q130 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _ (fun i => ℝ) q129 (@Transfer.tr_std q126.stage Type ℝ) :); have q131 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q130 :);
        have q140 := (fun (q132 : Reidx q126.stage) (q133 : (i : ShelfModel.Sample) → q124 (q126.run (q132.run i)) → ℝ) (q134 : Rep q132.stage q135 q133) => have q136 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
        (Type u)) _ I _ (fun i => q124 (q126.run (q132.run i))) (@Transfer.Prog.models_empty q132.stage) (Rep.reidx (Rep.reidx q125 q126) q132) :); have q137 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q7 _ μ _ (fun i => q127
        (q132.run i)) q136 (Rep.reidx q128 q132) :); have q138 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q37 _ q135 _ q133 q137 q134 :); have q139 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.1.2.eval ρ.2) _ q8 _ q138
        (@Transfer.tr_std q132.stage Type ℝ) :); (Transfer.doneBase q132.stage _ q139 :) :); (Transfer.discharge _ _ q37 _ _ q131 q140 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q123 _ _ _ _
        (@Transfer.Prog.models_push q123 (PUnit.{1}) _ _ _ I _ q124 (@Transfer.Prog.models_empty q123) q125)) q141 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q123 (Type (u + 1)) (Type u)) q143 :)
      have q162 := fun (q1 : ShelfModel.Stage) => have q160 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q158 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → FMeasure (q2 (q4.run i)))
        (q6 : Rep q4.stage μ q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage ℝ 0) :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
        Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q7 _ μ _ q5 q24 q6 :);
        have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q23) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (mass μ) _ (fun i => FMeasure.mass (q5 i)) q9 q26 :);
        have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q27 :); have q157 := (fun (q29 : Reidx q4.stage) (q30 : ∀ (i : ShelfModel.Sample), 0 < FMeasure.mass (q5 (q29.run i))) => have q31 := (Transfer.Prog.models_push _
        (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run (q29.run i))) (@Transfer.Prog.models_empty q29.stage) (Rep.reidx (Rep.reidx q3 q4) q29) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q8 _ (fun i => ℝ) q31 (@Transfer.tr_std q29.stage Type ℝ) :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q32 :); have q156 := (fun (q34 : Reidx q29.stage)
        (q35 : (i : ShelfModel.Sample) → q2 (q4.run (q29.run (q34.run i))) → ℝ) (q36 : Rep q34.stage f q35) => have q62 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run (q29.run
        (q34.run i)))) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q29) q34) :); have q102 := (fun (q101 : ShelfModel.Sample) => q30 (q34.run q101) :);
        have q103 := (@Transfer.Prog.models_assumeProof q34.stage ((ρ : (_ : PUnit.{1}) × Type u) × FMeasure ρ.2) (fun ρ => 0 < FMeasure.mass ρ.2) _ q92 h (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q29.run (q34.run i)))⟩, q5 (q29.run
        (q34.run i))⟩) q102 (@Transfer.Prog.models_push _ _ _ q7 _ μ _ _ q62 (@Rep.reidx _ q7 _ μ _ (@Rep.reidx _ q7 _ μ q5 q6 q29) q34)) :); have q104 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q100) _ q103 :);
        have q105 := (@Transfer.Prog.models_push q34.stage ((_ : PUnit.{1}) × Type u) (fun ρ => FProb ρ.2) (HDist I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) (normalize μ h)
        (fun i => ⟨PUnit.unit, q2 (q4.run (q29.run (q34.run i)))⟩) (fun (i : ShelfModel.Sample) => @FMeasure.normalize (q2 (q4.run (q29.run (q34.run i)))) (q5 (q29.run (q34.run i))) ((@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Type u) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u) => FMeasure ρ.2) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u) =>
        FMeasure ρ.2) => @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@FMeasure.mass ρ.1.2 ρ.2)) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u) (fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Type u) => FMeasure ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type u) PUnit.unit (q2 (@Reidx.run q1 q4 (@Reidx.run (@Reidx.stage q1 q4) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q4) q29) q34 i)))))
        (q5 (@Reidx.run (@Reidx.stage q1 q4) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q4) q29) q34 i)))) (q30 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q4) q29) q34 i))).2)) q62 q104 :); have q106 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q77) _ q105 :); have q107 := (@Transfer.Prog.models_push q34.stage ((_ : PUnit.{1}) × Type u) (fun ρ => FMeasure ρ.2) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard
        (Type u)) Transfer.Prog.empty I) q44 (fun i => ⟨PUnit.unit, q2 (q4.run (q29.run (q34.run i)))⟩) (fun (i : ShelfModel.Sample) => @FProb.toFMeasure (q2 (q4.run (q29.run (q34.run i)))) (@FMeasure.normalize (q2 (q4.run (q29.run
        (q34.run i)))) (q5 (q29.run (q34.run i))) ((@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u) => FMeasure ρ.2) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Type u) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u) => FMeasure ρ.2) => @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@FMeasure.mass ρ.1.2 ρ.2))
        (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u) => FMeasure ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type u) PUnit.unit (q2 (@Reidx.run q1 q4 (@Reidx.run
        (@Reidx.stage q1 q4) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q4) q29) q34 i))))) (q5 (@Reidx.run (@Reidx.stage q1 q4) q29 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q4) q29) q34 i)))) (q30 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q4) q29) q34 i))).2))) q62 q106 :); have q118 := (fun (q108 : Obj.El I) (q109 : Reidx q34.stage) (q110 : (i : ShelfModel.Sample) → q2 (q4.run (q29.run (q34.run (q109.run i))))) (q111 : Rep q109.stage q108 q110) =>
        have q112 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q29) q34) q109 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run (q29.run (q34.run
        (q109.run i))))) (@Transfer.Prog.models_empty q109.stage) q112 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _ (fun i => ℝ) q113 (@Transfer.tr_std q109.stage Type ℝ) :);
        have q115 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q37 _ f _ (fun i => q35 (q109.run i)) q114 (Rep.reidx q36 q109) :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q108 _ q110 q115 q111 :);
        (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q8 f q108) _ q116 :) :); have q119 := (opackOn_rep _ _ (ieval f) _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q29) q34) (@Transfer.tr_std q34.stage Type ℝ) q118 (HFinset.pred
        (supp q44)) :); have q120 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q37 _ q51 _ (fun i x => q35 i x) q107 q119 :); have q121 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q61) _ q120 :);
        have q146 := (opackOn_rep _ _ (ieval f) _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q29) q34) (@Transfer.tr_std q34.stage Type ℝ) q118 (HFinset.pred (supp μ)) :); have q147 := (Transfer.Prog.models_push _ (fun ρ =>
        FMeasure ρ.2) q7 _ μ _ (fun i => q5 (q29.run (q34.run i))) q62 (Rep.reidx (Rep.reidx q6 q29) q34) :); have q148 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q37 _ q135 _ (fun i x => q35 i x) q147 q146 :);
        have q149 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q145) _ q148 :); have q150 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (heval μ (ieval f)) _ (fun i => (q5 (q29.run (q34.run i))).eval fun x => q35 i x)
        (@Transfer.Prog.models_empty q34.stage) q149 :); have q151 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (mass μ) _ (fun i => FMeasure.mass (q5 (q29.run (q34.run i)))) q150 (@Transfer.Prog.rep_read _ _ _ _ q92 q8
        (Transfer.doneClose _ _ q23) _ q147) :); have q152 := (Transfer.tr_eq _ _ (hexpect (normalize μ h) (ieval f)) _ _ _ q121 (Transfer.Prog.rep_read _ _ _ _ _ q122 _ q151) :); have q154 := (fun (q153 : ShelfModel.Sample) => q0 _ (q30
        (q34.run q153)) (q35 q153) :); (Transfer.doneBase q34.stage _ (Transfer.finish _ _ q152 q154) :) :); (Transfer.discharge _ _ q37 _ _ q33 q156 :) :); (Transfer.dischargeProof _ _ _ h _ q28 q157 :) :); (Transfer.discharge _ _ q7 _ _
        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q158 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q160 :)
      exact Transfer.doneClose _ _ q162); rename_i qc0; clear I μ qc0 h f hf; intro I μ h f); exact FMeasure.eval_normalize ..


variable [Testable J] {k : J → ℝˢ}

theorem heval_map {g : I → J} (hg : Legal g) (hk : Legal k) :
    heval (HMeasure.map μ g) k = heval μ (fun i => k (g i)) := by
  obtain ⟨g,rfl⟩ := hg.internal
  obtain ⟨k,rfl⟩ := hk.internal
  (suffices q0 : ∀ {J : Type v} {I : Type u} (μ : FMeasure I) (g : I → J) (k : J → ℝ), ((FMeasure.map μ fun x => g x).eval fun x => k x) = μ.eval fun i => k (g i) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q16 := fixed ℝ
      let q22 := Arr J q16
      let q29 := HMeasure.map μ (ieval g)
      let q36 := opackOn (HFinset.pred (supp q29)) (ieval k)
      have q46 := fun (q23 : ShelfModel.Stage) => have q44 := (fun (q24 : ShelfModel.Sample → Type v) (q25 : Rep q23 J q24) => have q42 := (fun (q26 : Reidx q23) (q27 : (i : ShelfModel.Sample) → FMeasure (q24 (q26.run i)))
        (q28 : Rep q26.stage q29 q27) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q24 (q26.run i)) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx q25 q26) :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q16 _ (fun i => ℝ) q30 (@Transfer.tr_std q26.stage Type ℝ) :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :);
        have q41 := (fun (q33 : Reidx q26.stage) (q34 : (i : ShelfModel.Sample) → q24 (q26.run (q33.run i)) → ℝ) (q35 : Rep q33.stage q36 q34) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _
        (fun i => q24 (q26.run (q33.run i))) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx (Rep.reidx q25 q26) q33) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure J) _ q29 _ (fun i => q27
        (q33.run i)) q37 (Rep.reidx q28 q33) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q22 _ q36 _ q34 q38 q35 :); have q40 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.1.2.eval ρ.2) _ q16 _ q39
        (@Transfer.tr_std q33.stage Type ℝ) :); (Transfer.doneBase q33.stage _ q40 :) :); (Transfer.discharge _ _ q22 _ _ q32 q41 :) :); (Transfer.discharge _ _ (HMeasure J) _ _ (@Transfer.Prog.rep_readType q23 _ _ _ _
        (@Transfer.Prog.models_push q23 (PUnit.{1}) _ _ _ J _ q24 (@Transfer.Prog.models_empty q23) q25)) q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 (Type (v + 1)) (Type v)) q44 :)
      have q76 := fun (q48 : ShelfModel.Stage) => have q74 := (fun (q49 : ShelfModel.Sample → Type u) (q50 : Rep q48 I q49) => have q53 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ q49
        (@Transfer.Prog.models_empty q48) q50 :); have q72 := (fun (q51 : ShelfModel.Sample → Type v) (q52 : Rep q48 J q51) => have q54 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ q51 q53 q52 :);
        have q55 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q54 :); have q71 := (fun (q56 : Reidx q48) (q57 : (i : ShelfModel.Sample) → q49 (q56.run i) → q51 (q56.run i)) (q58 : Rep q56.stage (opack (ieval g)) q57) =>
        have q69 := (fun (q59 : Reidx q56.stage) (q60 : (i : ShelfModel.Sample) → FMeasure (q49 (q56.run (q59.run i)))) (q61 : Rep q59.stage μ q60) => have q62 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
        (Type u)) _ I _ (fun i => q49 (q56.run (q59.run i))) (@Transfer.Prog.models_empty q59.stage) (Rep.reidx (Rep.reidx q50 q56) q59) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _
        (fun i => q51 (q56.run (q59.run i))) q62 (Rep.reidx (Rep.reidx q52 q56) q59) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.1.2) (HMeasure I) _ μ _ q60 q63 q61 :); have q65 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2 → ρ.1.2) (Arr I J) _ (opack (ieval g)) _ (fun i => q57 (q59.run i)) q64 (Rep.reidx q58 q59) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q51 (q56.run
        (q59.run i))) (@Transfer.Prog.models_empty q59.stage) (Rep.reidx (Rep.reidx q52 q56) q59) :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ => FMeasure ρ.2) _ _ q66 :); have q68 := (@Transfer.Prog.fits q59.stage
        ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × FMeasure ρ.1.2) × (ρ.1.1.2 → ρ.1.2)) (fun ρ => FMeasure ρ.1.1.2) (fun ρ => FMeasure.map ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × FMeasure ρ.1.2) (fun ρ => ρ.1.1.2 → ρ.1.2) (Arr I J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => FMeasure ρ.1.2) (HMeasure I) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) J) μ) (opack (ieval g))) (HMeasure J) (fun i =>
        ⟨⟨⟨⟨PUnit.unit, q49 (q56.run (q59.run i))⟩, q51 (q56.run (q59.run i))⟩, q60 i⟩, q57 (q59.run i)⟩) q65 q67 :); (Transfer.doneBase q59.stage _ q68 :) :); (Transfer.discharge _ _ (HMeasure I) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q48 _ _ I q49 q50 q56))) q69 :) :); (Transfer.discharge _ _ (Arr I J) _ _ q55 q71 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q48 (Type (v + 1)) (Type v)) q72 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q48 (Type (u + 1)) (Type u)) q74 :)
      let q122 := opackOn (HFinset.pred (supp μ)) fun i => ieval k (ieval g i)
      have q132 := fun (q110 : ShelfModel.Stage) => have q130 := (fun (q111 : ShelfModel.Sample → Type u) (q112 : Rep q110 I q111) => have q128 := (fun (q113 : Reidx q110) (q114 : (i : ShelfModel.Sample) → FMeasure (q111 (q113.run i)))
        (q115 : Rep q113.stage μ q114) => have q116 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q111 (q113.run i)) (@Transfer.Prog.models_empty q113.stage) (Rep.reidx q112 q113) :);
        have q117 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q16 _ (fun i => ℝ) q116 (@Transfer.tr_std q113.stage Type ℝ) :); have q118 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q117 :);
        have q127 := (fun (q119 : Reidx q113.stage) (q120 : (i : ShelfModel.Sample) → q111 (q113.run (q119.run i)) → ℝ) (q121 : Rep q119.stage q122 q120) => have q123 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
        (Type u)) _ I _ (fun i => q111 (q113.run (q119.run i))) (@Transfer.Prog.models_empty q119.stage) (Rep.reidx (Rep.reidx q112 q113) q119) :); have q124 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure I) _ μ _
        (fun i => q114 (q119.run i)) q123 (Rep.reidx q115 q119) :); have q125 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr I q16) _ q122 _ q120 q124 q121 :); have q126 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
        ρ.1.2.eval ρ.2) _ q16 _ q125 (@Transfer.tr_std q119.stage Type ℝ) :); (Transfer.doneBase q119.stage _ q126 :) :); (Transfer.discharge _ _ (Arr I q16) _ _ q118 q127 :) :); (Transfer.discharge _ _ (HMeasure I) _ _
        (@Transfer.Prog.rep_readType q110 _ _ _ _ (@Transfer.Prog.models_push q110 (PUnit.{1}) _ _ _ I _ q111 (@Transfer.Prog.models_empty q110) q112)) q128 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q110 (Type (u + 1)) (Type u)) q130 :)
      have q167 := fun (q1 : ShelfModel.Stage) => have q165 := (fun (q2 : ShelfModel.Sample → Type v) (q3 : Rep q1 J q2) => have q163 := (fun (q4 : ShelfModel.Sample → Type u) (q5 : Rep q1 I q4) => have q161 := (fun (q6 : Reidx q1)
        (q7 : (i : ShelfModel.Sample) → FMeasure (q4 (q6.run i))) (q8 : Rep q6.stage μ q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q4 (q6.run i))
        (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q5 q6) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q2 (q6.run i)) q9 (Rep.reidx q3 q6) :);
        have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q160 := (fun (q12 : Reidx q6.stage) (q13 : (i : ShelfModel.Sample) → q4 (q6.run (q12.run i)) → q2 (q6.run (q12.run i))) (q14 : Rep q12.stage g q13) =>
        have q15 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q2 (q6.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q6) q12) :);
        have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q16 _ (fun i => ℝ) q15 (@Transfer.tr_std q12.stage Type ℝ) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q17 :);
        have q159 := (fun (q19 : Reidx q12.stage) (q20 : (i : ShelfModel.Sample) → q2 (q6.run (q12.run (q19.run i))) → ℝ) (q21 : Rep q19.stage k q20) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard
        (Type v)) _ J _ (fun i => q2 (q6.run (q12.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q12) q19) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type u)
        (GermKit.U.standard (Type u)) _ I _ (fun i => q4 (q6.run (q12.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx (Rep.reidx q5 q6) q12) q19) :); have q78 := (Transfer.Prog.models_push _ (fun ρ =>
        Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q2 (q6.run (q12.run (q19.run i)))) q77 (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q12) q19) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.1.2) (HMeasure I) _ μ _
        (fun i => q7 (q12.run (q19.run i))) q78 (Rep.reidx (Rep.reidx q8 q12) q19) :); have q91 := (fun (q80 : Obj.El I) (q81 : Reidx q19.stage) (q82 : (i : ShelfModel.Sample) → q4 (q6.run (q12.run (q19.run (q81.run i)))))
        (q83 : Rep q81.stage q80 q82) => have q84 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q12) q19) q81 :); have q85 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q6) q12) q19) q81 :);
        have q86 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q4 (q6.run (q12.run (q19.run (q81.run i))))) (@Transfer.Prog.models_empty q81.stage) q85 :);
        have q87 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q2 (q6.run (q12.run (q19.run (q81.run i))))) q86 q84 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
        (Arr I J) _ g _ (fun i => q13 (q19.run (q81.run i))) q87 (Rep.reidx (@Rep.reidx _ _ _ g q13 q14 q19) q81) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q80 _ q82 q88 q83 :); (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 I J g q80) _ q89 :) :); have q92 := (opack_rep _ _ (ieval g) _ _ (fun i x => q13 (q19.run i) x) (Rep.reidx (Rep.reidx (Rep.reidx q5 q6) q12) q19) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q12) q19) q91 :);
        have q93 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2) (Arr I J) _ (opack (ieval g)) _ (fun i x => q13 (q19.run i) x) q79 q92 :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q76) _ q93 :);
        have q95 := (@Transfer.Prog.models_push q19.stage ((_ : PUnit.{1}) × Type v) (fun ρ => FMeasure ρ.2) (HMeasure J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) (GermKit.U.standard (Type v)) Transfer.Prog.empty J) q29 (fun i =>
        ⟨PUnit.unit, q2 (q6.run (q12.run (q19.run i)))⟩) (fun i => FMeasure.map (q7 (q12.run (q19.run i))) fun x => q13 (q19.run i) x) q47 q94 :); have q106 := (fun (q96 : Obj.El J) (q97 : Reidx q19.stage)
        (q98 : (i : ShelfModel.Sample) → q2 (q6.run (q12.run (q19.run (q97.run i))))) (q99 : Rep q97.stage q96 q98) => have q100 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q12) q19) q97 :);
        have q101 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q2 (q6.run (q12.run (q19.run (q97.run i))))) (@Transfer.Prog.models_empty q97.stage) q100 :);
        have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q16 _ (fun i => ℝ) q101 (@Transfer.tr_std q97.stage Type ℝ) :); have q103 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q22 _ k _
        (fun i => q20 (q97.run i)) q102 (Rep.reidx q21 q97) :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q96 _ q98 q103 q99 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J q16 k q96) _ q104 :) :);
        have q107 := (opackOn_rep _ _ (ieval k) _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q12) q19) (@Transfer.tr_std q19.stage Type ℝ) q106 (HFinset.pred (supp q29)) :); have q108 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ℝ) q22 _ q36 _ (fun i x => q20 i x) q95 q107 :); have q109 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q46) _ q108 :); have q149 := (fun (q133 : Obj.El I) (q134 : Reidx q19.stage)
        (q135 : (i : ShelfModel.Sample) → q4 (q6.run (q12.run (q19.run (q134.run i))))) (q136 : Rep q134.stage q133 q135) => have q137 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q12) q19) q134 :);
        have q138 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q2 (q6.run (q12.run (q19.run (q134.run i))))) (@Transfer.Prog.models_empty q134.stage) q137 :);
        have q139 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q16 _ (fun i => ℝ) q138 (@Transfer.tr_std q134.stage Type ℝ) :); have q140 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q22 _ k _
        (fun i => q20 (q134.run i)) q139 (Rep.reidx q21 q134) :); have q141 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q6) q12) q19) q134 :); have q142 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
        (Type u)) _ I _ (fun i => q4 (q6.run (q12.run (q19.run (q134.run i))))) (@Transfer.Prog.models_empty q134.stage) q141 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q2
        (q6.run (q12.run (q19.run (q134.run i))))) q142 q137 :); have q144 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I J) _ g _ (fun i => q13 (q19.run (q134.run i))) q143 (Rep.reidx
        (@Rep.reidx _ _ _ g q13 q14 q19) q134) :); have q145 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q133 _ q135 q144 q136 :); have q146 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I J g q133) _ q145 :);
        have q147 := (@Transfer.Prog.models_push q134.stage ((ρ : (_ : (_ : PUnit.{1}) × Type v) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) J (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type v) × Type) (fun ρ => ρ.1.2 → ρ.2) q22
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type v) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) (GermKit.U.standard (Type v)) Transfer.Prog.empty J) q16) k) (ieval g q133) (fun i =>
        ⟨⟨⟨PUnit.unit, q2 (q6.run (q12.run (q19.run (q134.run i))))⟩, ℝ⟩, q20 (q134.run i)⟩) (fun i => q13 (q19.run (q134.run i)) (q135 i)) q140 q146 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J q16 k
        (ieval g q133)) _ q147 :) :); have q150 := (opackOn_rep _ _ (fun i => ieval k (ieval g i)) _ _ (fun i i_1 => q20 i (q13 (q19.run i) i_1)) (Rep.reidx (Rep.reidx (Rep.reidx q5 q6) q12) q19) (@Transfer.tr_std q19.stage Type ℝ) q149
        (HFinset.pred (supp μ)) :); have q151 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure I) _ μ _ (fun i => q7 (q12.run (q19.run i))) q77 (Rep.reidx (Rep.reidx q8 q12) q19) :);
        have q152 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr I q16) _ q122 _ (fun i i_1 => q20 i (q13 (q19.run i) i_1)) q151 q150 :); have q153 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q132) _ q152 :);
        have q154 := (Transfer.tr_eq _ _ (heval q29 (ieval k)) (heval μ fun i => ieval k (ieval g i)) _ _ q109 q153 :); have q157 := (fun (q155 : ShelfModel.Sample) => @q0 (q2 (q6.run (q12.run (q19.run q155)))) (q4 (q6.run (q12.run
        (q19.run q155)))) (q7 (q12.run (q19.run q155))) (q13 (q19.run q155)) (q20 q155) :); (Transfer.doneBase q19.stage _ (Transfer.finish _ _ q154 q157) :) :); (Transfer.discharge _ _ q22 _ _ q18 q159 :) :); (Transfer.discharge _ _
        (Arr I J) _ _ q11 q160 :) :); (Transfer.discharge _ _ (HMeasure I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q4 (@Transfer.Prog.models_empty q1) q5)) q161 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q163 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) q165 :)
      exact Transfer.doneClose _ _ q167); rename_i qc1 qc0; clear I J μ qc1 qc0 g hg k hk; intro J I μ g k); rfl

theorem heval_bind {ν : I → HMeasure J} (hν : Legal ν) (hk : Legal k) :
    heval (bind μ ν) k = heval μ (fun i => heval (ν i) k) := by
  obtain ⟨ν,rfl⟩ := hν.internal
  obtain ⟨k,rfl⟩ := hk.internal
  (suffices q0 : ∀ {J : Type v} {I : Type u} (μ : FMeasure I) (ν : I → FMeasure J) (k : J → ℝ), ((FMeasure.bind μ fun x => ν x).eval fun x => k x) = μ.eval fun i => (ν i).eval fun x => k x from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard (Type v)
      let q11 := HMeasure J
      let q17 := Arr I q11
      let q19 := fixed ℝ
      let q25 := Arr J q19
      let q32 := HMeasure.bind μ (ieval ν)
      let q39 := opackOn (HFinset.pred (supp q32)) (ieval k)
      have q49 := fun (q26 : ShelfModel.Stage) => have q47 := (fun (q27 : ShelfModel.Sample → Type v) (q28 : Rep q26 J q27) => have q45 := (fun (q29 : Reidx q26) (q30 : (i : ShelfModel.Sample) → FMeasure (q27 (q29.run i)))
        (q31 : Rep q29.stage q32 q30) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Type v) q4 _ J _ (fun i => q27 (q29.run i)) (@Transfer.Prog.models_empty q29.stage) (Rep.reidx q28 q29) :); have q34 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ q19 _ (fun i => ℝ) q33 (@Transfer.tr_std q29.stage Type ℝ) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q34 :); have q44 := (fun (q36 : Reidx q29.stage)
        (q37 : (i : ShelfModel.Sample) → q27 (q29.run (q36.run i)) → ℝ) (q38 : Rep q36.stage q39 q37) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Type v) q4 _ J _ (fun i => q27 (q29.run (q36.run i)))
        (@Transfer.Prog.models_empty q36.stage) (Rep.reidx (Rep.reidx q28 q29) q36) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q11 _ q32 _ (fun i => q30 (q36.run i)) q40 (Rep.reidx q31 q36) :);
        have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q25 _ q39 _ q37 q41 q38 :); have q43 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.1.2.eval ρ.2) _ q19 _ q42 (@Transfer.tr_std q36.stage Type ℝ) :);
        (Transfer.doneBase q36.stage _ q43 :) :); (Transfer.discharge _ _ q25 _ _ q35 q44 :) :); (Transfer.discharge _ _ q11 _ _ (@Transfer.Prog.rep_readType q26 _ _ _ _ (@Transfer.Prog.models_push q26 (PUnit.{1}) _ q4 _ J _ q27
        (@Transfer.Prog.models_empty q26) q28)) q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 (Type (v + 1)) (Type v)) q47 :)
      have q81 := fun (q51 : ShelfModel.Stage) => have q79 := (fun (q52 : ShelfModel.Sample → Type u) (q53 : Rep q51 I q52) => have q56 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ q52
        (@Transfer.Prog.models_empty q51) q53 :); have q77 := (fun (q54 : ShelfModel.Sample → Type v) (q55 : Rep q51 J q54) => have q57 := (Transfer.Prog.models_push _ (fun ρ => Type v) q4 _ J _ q54 (@Transfer.Prog.models_empty q51) q55 :);
        have q58 := (Transfer.Prog.rep_readType _ (fun ρ => FMeasure ρ.2) _ _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type v) q4 _ q11 _ (fun i => FMeasure (q54 i)) q56 q58 :); have q60 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q59 :); have q76 := (fun (q61 : Reidx q51) (q62 : (i : ShelfModel.Sample) → q52 (q61.run i) → FMeasure (q54 (q61.run i))) (q63 : Rep q61.stage (opack (ieval ν)) q62) => have q74 := (fun
        (q64 : Reidx q61.stage) (q65 : (i : ShelfModel.Sample) → FMeasure (q52 (q61.run (q64.run i)))) (q66 : Rep q64.stage μ q65) => have q67 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i =>
        q52 (q61.run (q64.run i))) (@Transfer.Prog.models_empty q64.stage) (Rep.reidx (Rep.reidx q53 q61) q64) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type v) q4 _ J _ (fun i => q54 (q61.run (q64.run i))) q67 (Rep.reidx
        (Rep.reidx q55 q61) q64) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.1.2) (HMeasure I) _ μ _ q65 q68 q66 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → FMeasure ρ.1.2) q17 _ (opack
        (ieval ν)) _ (fun i => q62 (q64.run i)) q69 (@Rep.reidx _ q17 _ _ q62 q63 q64) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type v) q4 _ J _ (fun i => q54 (q61.run (q64.run i))) (@Transfer.Prog.models_empty q64.stage)
        (Rep.reidx (Rep.reidx q55 q61) q64) :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ => FMeasure ρ.2) _ _ q71 :); have q73 := (@Transfer.Prog.fits q64.stage
        ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × FMeasure ρ.1.2) × (ρ.1.1.2 → FMeasure ρ.1.2)) (fun ρ => FMeasure ρ.1.1.2) (fun ρ => FMeasure.bind ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × FMeasure ρ.1.2) (fun ρ => ρ.1.1.2 → FMeasure ρ.1.2) q17 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => FMeasure ρ.1.2) (HMeasure I) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) J) μ) (opack (ieval ν))) q11 (fun i => ⟨⟨⟨⟨PUnit.unit, q52 (q61.run
        (q64.run i))⟩, q54 (q61.run (q64.run i))⟩, q65 i⟩, q62 (q64.run i)⟩) q70 q72 :); (Transfer.doneBase q64.stage _ q73 :) :); (Transfer.discharge _ _ (HMeasure I) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q51 _ _ I q52 q53 q61))) q74 :) :); (Transfer.discharge _ _ q17 _ _ q60 q76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q51 (Type (v + 1))
        (Type v)) q77 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q51 (Type (u + 1)) (Type u)) q79 :)
      let q129 := opackOn (HFinset.pred (supp μ)) fun i => heval (ieval ν i) (ieval k)
      have q139 := fun (q117 : ShelfModel.Stage) => have q137 := (fun (q118 : ShelfModel.Sample → Type u) (q119 : Rep q117 I q118) => have q135 := (fun (q120 : Reidx q117) (q121 : (i : ShelfModel.Sample) → FMeasure (q118 (q120.run i)))
        (q122 : Rep q120.stage μ q121) => have q123 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q118 (q120.run i)) (@Transfer.Prog.models_empty q120.stage) (Rep.reidx q119 q120) :);
        have q124 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q19 _ (fun i => ℝ) q123 (@Transfer.tr_std q120.stage Type ℝ) :); have q125 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q124 :);
        have q134 := (fun (q126 : Reidx q120.stage) (q127 : (i : ShelfModel.Sample) → q118 (q120.run (q126.run i)) → ℝ) (q128 : Rep q126.stage q129 q127) => have q130 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
        (Type u)) _ I _ (fun i => q118 (q120.run (q126.run i))) (@Transfer.Prog.models_empty q126.stage) (Rep.reidx (Rep.reidx q119 q120) q126) :); have q131 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure I) _ μ _
        (fun i => q121 (q126.run i)) q130 (Rep.reidx q122 q126) :); have q132 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr I q19) _ q129 _ q127 q131 q128 :); have q133 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
        ρ.1.2.eval ρ.2) _ q19 _ q132 (@Transfer.tr_std q126.stage Type ℝ) :); (Transfer.doneBase q126.stage _ q133 :) :); (Transfer.discharge _ _ (Arr I q19) _ _ q125 q134 :) :); (Transfer.discharge _ _ (HMeasure I) _ _
        (@Transfer.Prog.rep_readType q117 _ _ _ _ (@Transfer.Prog.models_push q117 (PUnit.{1}) _ _ _ I _ q118 (@Transfer.Prog.models_empty q117) q119)) q135 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q117 (Type (u + 1)) (Type u)) q137 :)
      have q209 := fun (q1 : ShelfModel.Stage) => have q207 := (fun (q2 : ShelfModel.Sample → Type v) (q3 : Rep q1 J q2) => have q205 := (fun (q5 : ShelfModel.Sample → Type u) (q6 : Rep q1 I q5) => have q203 := (fun (q7 : Reidx q1)
        (q8 : (i : ShelfModel.Sample) → FMeasure (q5 (q7.run i))) (q9 : Rep q7.stage μ q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q5 (q7.run i))
        (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q6 q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type v) q4 _ q11 _ (fun i => FMeasure (q2 (q7.run i))) q10 (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ J _ _ (@Transfer.Prog.models_empty q7.stage) (@Rep.reidx q1 q4 _ J q2 q3 q7))) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q202 := (fun
        (q14 : Reidx q7.stage) (q15 : (i : ShelfModel.Sample) → q5 (q7.run (q14.run i)) → FMeasure (q2 (q7.run (q14.run i)))) (q16 : Rep q14.stage ν q15) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type v) q4 _ J _ (fun i => q2
        (q7.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q3 q7) q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q19 _ (fun i => ℝ) q18
        (@Transfer.tr_std q14.stage Type ℝ) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q201 := (fun (q22 : Reidx q14.stage) (q23 : (i : ShelfModel.Sample) → q2 (q7.run (q14.run (q22.run i))) → ℝ)
        (q24 : Rep q22.stage k q23) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Type v) q4 _ J _ (fun i => q2 (q7.run (q14.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q7) q14) q22) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q5 (q7.run (q14.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx
        (Rep.reidx (Rep.reidx q6 q7) q14) q22) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type v) q4 _ J _ (fun i => q2 (q7.run (q14.run (q22.run i)))) q82 (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q14) q22) :);
        have q84 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.1.2) (HMeasure I) _ μ _ (fun i => q8 (q14.run (q22.run i))) q83 (Rep.reidx (Rep.reidx q9 q14) q22) :); have q98 := (fun (q85 : Obj.El I) (q86 : Reidx q22.stage)
        (q87 : (i : ShelfModel.Sample) → q5 (q7.run (q14.run (q22.run (q86.run i))))) (q88 : Rep q86.stage q85 q87) => have q89 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q7) q14) q22) q86 :); have q90 := (Transfer.Prog.models_push _
        (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q5 (q7.run (q14.run (q22.run (q86.run i))))) (@Transfer.Prog.models_empty q86.stage) q89 :); have q91 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q7) q14) q22) q86 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type v) q4 _ J _ (fun i => q2 (q7.run (q14.run (q22.run (q86.run i))))) (@Transfer.Prog.models_empty q86.stage) q91 :);
        have q93 := (Transfer.Prog.rep_readType _ (fun ρ => FMeasure ρ.2) _ _ q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type v) q4 _ q11 _ (fun i => FMeasure (q2 (q7.run (q14.run (q22.run (q86.run i)))))) q90 q93 :);
        have q95 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q17 _ ν _ (fun i => q15 (q22.run (q86.run i))) q94 (@Rep.reidx _ q17 _ ν _ (@Rep.reidx _ q17 _ ν q15 q16 q22) q86) :); have q96 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) I _ q85 _ q87 q95 q88 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q11 ν q85) _ q96 :) :); have q99 := (opack_rep _ q11 (ieval ν) _ _ (fun i x => q15 (q22.run i) x) (Rep.reidx (Rep.reidx
        (Rep.reidx q6 q7) q14) q22) (@Transfer.Prog.rep_readType _ _ _ _ _ q50) q98 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → FMeasure ρ.1.2) q17 _ (opack (ieval ν)) _ (fun i x => q15 (q22.run i) x) q84 q99 :);
        have q101 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q81) _ q100 :); have q102 := (@Transfer.Prog.models_push q22.stage ((_ : PUnit.{1}) × Type v) (fun ρ => FMeasure ρ.2) q11 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type v) q4 Transfer.Prog.empty J) q32 (fun i => ⟨PUnit.unit, q2 (q7.run (q14.run (q22.run i)))⟩) (fun i => FMeasure.bind (q8 (q14.run (q22.run i))) fun x => q15 (q22.run i) x) q50 q101 :); have q113 := (fun (q103 : Obj.El J)
        (q104 : Reidx q22.stage) (q105 : (i : ShelfModel.Sample) → q2 (q7.run (q14.run (q22.run (q104.run i))))) (q106 : Rep q104.stage q103 q105) => have q107 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q14) q22) q104 :);
        have q108 := (Transfer.Prog.models_push _ (fun ρ => Type v) q4 _ J _ (fun i => q2 (q7.run (q14.run (q22.run (q104.run i))))) (@Transfer.Prog.models_empty q104.stage) q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q19 _ (fun i => ℝ) q108 (@Transfer.tr_std q104.stage Type ℝ) :); have q110 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q25 _ k _ (fun i => q23 (q104.run i)) q109 (Rep.reidx q24 q104) :);
        have q111 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q103 _ q105 q110 q106 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J q19 k q103) _ q111 :) :); have q114 := (opackOn_rep _ _ (ieval k) _ _ _ (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q7) q14) q22) (@Transfer.tr_std q22.stage Type ℝ) q113 (HFinset.pred (supp q32)) :); have q115 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q25 _ q39 _ (fun i x => q23 i x) q102 q114 :);
        have q116 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q49) _ q115 :); have q191 := (fun (q140 : Obj.El I) (q141 : Reidx q22.stage) (q142 : (i : ShelfModel.Sample) → q5 (q7.run (q14.run (q22.run (q141.run i)))))
        (q143 : Rep q141.stage q140 q142) => let q156 := (opackOn (HFinset.pred (supp (ieval ν q140))) (ieval k) :); have q166 := (fun (q144 : ShelfModel.Stage) => have q164 := (fun (q145 : ShelfModel.Sample → Type v)
        (q146 : Rep q144 J q145) => have q162 := (fun (q147 : Reidx q144) (q148 : (i : ShelfModel.Sample) → FMeasure (q145 (q147.run i))) (q149 : Rep q147.stage (ieval ν q140) q148) => have q150 := (Transfer.Prog.models_push _ (fun ρ =>
        Type v) q4 _ J _ (fun i => q145 (q147.run i)) (@Transfer.Prog.models_empty q147.stage) (Rep.reidx q146 q147) :); have q151 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q19 _ (fun i => ℝ) q150
        (@Transfer.tr_std q147.stage Type ℝ) :); have q152 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q151 :); have q161 := (fun (q153 : Reidx q147.stage) (q154 : (i : ShelfModel.Sample) → q145 (q147.run (q153.run i)) → ℝ)
        (q155 : Rep q153.stage q156 q154) => have q157 := (Transfer.Prog.models_push _ (fun ρ => Type v) q4 _ J _ (fun i => q145 (q147.run (q153.run i))) (@Transfer.Prog.models_empty q153.stage) (Rep.reidx (Rep.reidx q146 q147) q153) :);
        have q158 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q11 _ (ieval ν q140) _ (fun i => q148 (q153.run i)) q157 (Rep.reidx q149 q153) :); have q159 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ℝ) q25 _ q156 _ q154 q158 q155 :); have q160 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.1.2.eval ρ.2) _ q19 _ q159 (@Transfer.tr_std q153.stage Type ℝ) :); (Transfer.doneBase q153.stage _ q160 :) :);
        (Transfer.discharge _ _ q25 _ _ q152 q161 :) :); (Transfer.discharge _ _ q11 _ _ (@Transfer.Prog.rep_readType q144 _ _ _ _ (@Transfer.Prog.models_push q144 (PUnit.{1}) _ q4 _ J _ q145
        (@Transfer.Prog.models_empty q144) q146)) q162 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q144 (Type (v + 1)) (Type v)) q164 :) :); have q167 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q7) q14) q22) q141 :);
        have q168 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q5 (q7.run (q14.run (q22.run (q141.run i))))) (@Transfer.Prog.models_empty q141.stage) q167 :); have q169 := (Rep.reidx
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q14) q22) q141 :); have q170 := (Transfer.Prog.models_push _ (fun ρ => Type v) q4 _ J _ (fun i => q2 (q7.run (q14.run (q22.run (q141.run i)))))
        (@Transfer.Prog.models_empty q141.stage) q169 :); have q171 := (Transfer.Prog.rep_readType _ (fun ρ => FMeasure ρ.2) _ _ q170 :); have q172 := (Transfer.Prog.models_push _ (fun ρ => Type v) q4 _ q11 _ (fun i => FMeasure (q2 (q7.run
        (q14.run (q22.run (q141.run i)))))) q168 q171 :); have q173 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q17 _ ν _ (fun i => q15 (q22.run (q141.run i))) q172 (@Rep.reidx _ q17 _ ν _
        (@Rep.reidx _ q17 _ ν q15 q16 q22) q141) :); have q174 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q140 _ q142 q173 q143 :); have q175 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q11 ν q140) _ q174 :);
        have q176 := (@Transfer.Prog.models_push q141.stage ((_ : PUnit.{1}) × Type v) (fun ρ => FMeasure ρ.2) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) q4 Transfer.Prog.empty J) (ieval ν q140) (fun i => ⟨PUnit.unit, q2 (q7.run
        (q14.run (q22.run (q141.run i))))⟩) (fun i => q15 (q22.run (q141.run i)) (q142 i)) q170 q175 :); have q187 := (fun (q177 : Obj.El J) (q178 : Reidx q141.stage) (q179 : (i : ShelfModel.Sample) → q2 (q7.run (q14.run (q22.run (q141.run
        (q178.run i)))))) (q180 : Rep q178.stage q177 q179) => have q181 := (Transfer.Prog.models_push _ (fun ρ => Type v) q4 _ J _ (fun i => q2 (q7.run (q14.run (q22.run (q141.run (q178.run i)))))) (@Transfer.Prog.models_empty q178.stage)
        (@Rep.reidx _ q4 _ J _ q169 q178) :); have q182 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q19 _ (fun i => ℝ) q181 (@Transfer.tr_std q178.stage Type ℝ) :); have q183 := (Rep.reidx
        (@Rep.reidx _ q25 _ k q23 q24 q141) q178 :); have q184 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q25 _ k _ (fun i => q23 (q141.run (q178.run i))) q182 q183 :); have q185 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) J _ q177 _ q179 q184 q180 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J q19 k q177) _ q185 :) :); have q188 := (opackOn_rep _ _ (ieval k) _ _ (fun i x => q23 (q141.run i) x) q169
        (@Transfer.tr_std q141.stage Type ℝ) q187 (HFinset.pred (supp (ieval ν q140))) :); have q189 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q25 _ q156 _ (fun i x => q23 (q141.run i) x) q176 q188 :);
        (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q166) _ q189 :) :); have q192 := (opackOn_rep _ _ (fun i => heval (ieval ν i) (ieval k)) _ _ (fun i i_1 => (q15 (q22.run i) i_1).eval fun x => q23 i x) (Rep.reidx (Rep.reidx
        (Rep.reidx q6 q7) q14) q22) (@Transfer.tr_std q22.stage Type ℝ) q191 (HFinset.pred (supp μ)) :); have q193 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure I) _ μ _ (fun i => q8 (q14.run (q22.run i))) q82 (Rep.reidx
        (Rep.reidx q9 q14) q22) :); have q194 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr I q19) _ q129 _ (fun i i_1 => (q15 (q22.run i) i_1).eval fun x => q23 i x) q193 q192 :); have q195 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q139) _ q194 :); have q196 := (Transfer.tr_eq _ _ (heval q32 (ieval k)) (heval μ fun i => heval (ieval ν i) (ieval k)) _ _ q116 q195 :); have q199 := (fun (q197 : ShelfModel.Sample) => @q0 (q2 (q7.run
        (q14.run (q22.run q197)))) (q5 (q7.run (q14.run (q22.run q197)))) (q8 (q14.run (q22.run q197))) (q15 (q22.run q197)) (q23 q197) :); (Transfer.doneBase q22.stage _ (Transfer.finish _ _ q196 q199) :) :);
        (Transfer.discharge _ _ q25 _ _ q21 q201 :) :); (Transfer.discharge _ _ q17 _ _ q13 q202 :) :); (Transfer.discharge _ _ (HMeasure I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q5
        (@Transfer.Prog.models_empty q1) q6)) q203 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q205 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) q207 :)
      exact Transfer.doneClose _ _ q209); rename_i qc1 qc0; clear I J μ qc1 qc0 ν hν k hk; intro J I μ ν k); rfl

end


theorem HMeasure.supp_prod (μ : HMeasure I) (ν : HMeasure J) :
    supp (prod μ ν) = HFinset.product (supp μ) (supp ν) := by
  (suffices q0 : ∀ {I : Type u} {J : Type v} (μ : FMeasure I) (ν : FMeasure J), FMeasure.supp (FMeasure.prod μ ν) = FMeasure.supp μ ×ˢ FMeasure.supp ν from (by
      set_option backward.isDefEq.respectTransparency false in
      let q9 := HMeasure I
      let q13 := HMeasure J
      let q18 := ProdObj I J
      let q22 := HMeasure q18
      let q23 := prod μ ν
      let q27 := Transfer.Prog.push PUnit.{1} (fun ρ => Type (max v u)) (GermKit.U.standard (Type (max v u))) Transfer.Prog.empty q18
      have q32 := fun (q14 : ShelfModel.Stage) => have q15 := (@Transfer.tr_std q14 (Type ((max v u) + 1)) (Type (max v u)) :); have q31 := (fun (q16 : ShelfModel.Sample → Type (max v u)) (q17 : Rep q14 q18 q16) => have q29 := (fun
        (q19 : Reidx q14) (q20 : (i : ShelfModel.Sample) → FMeasure (q16 (q19.run i))) (q21 : Rep q19.stage q23 q20) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type (max v u)) (GermKit.U.standard (Type (max v u))) _ q18 _
        (fun i => q16 (q19.run i)) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx q17 q19) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q22 _ q23 _ q20 q24 q21 :); have q26 := (Transfer.Prog.rep_readType _
        (fun ρ => Finset ρ.2) _ _ q24 :); have q28 := (@Transfer.Prog.fits q19.stage ((ρ : (_ : PUnit.{1}) × Type (max v u)) × FMeasure ρ.2) (fun ρ => Finset ρ.1.2) (fun ρ => FMeasure.supp ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type
        (max v u)) (fun ρ => FMeasure ρ.2) q22 q27 q23) (HFinset q18) (fun i => ⟨⟨PUnit.unit, q16 (q19.run i)⟩, q20 i⟩) q25 q26 :); (Transfer.doneBase q19.stage _ q28 :) :); (Transfer.discharge _ _ q22 _ _
        (@Transfer.Prog.rep_readType q14 _ _ _ _ (@Transfer.Prog.models_push q14 (PUnit.{1}) _ _ _ q18 _ q16 (@Transfer.Prog.models_empty q14) q17)) q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ q15 q31 :)
      let q55 := Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) J
      have q64 := fun (q37 : ShelfModel.Stage) => have q62 := (fun (q38 : ShelfModel.Sample → Type u) (q39 : Rep q37 I q38) => have q60 := (fun (q40 : Reidx q37) (q41 : (i : ShelfModel.Sample) → FMeasure (q38 (q40.run i)))
        (q42 : Rep q40.stage μ q41) => have q43 := (@Transfer.tr_std q40.stage (Type (v + 1)) (Type v) :); have q59 := (fun (q44 : ShelfModel.Sample → Type v) (q45 : Rep q40.stage J q44) => have q57 := (fun (q46 : Reidx q40.stage)
        (q47 : (i : ShelfModel.Sample) → FMeasure (q44 (q46.run i))) (q48 : Rep q46.stage ν q47) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q38 (q40.run (q46.run i)))
        (@Transfer.Prog.models_empty q46.stage) (Rep.reidx (Rep.reidx q39 q40) q46) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q44 (q46.run i)) q49 (Rep.reidx q45 q46) :);
        have q51 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.1.2) q9 _ μ _ (fun i => q41 (q46.run i)) q50 (Rep.reidx q42 q46) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.1.2) q13 _ ν _ q47 q51 q48 :);
        have q53 := (Transfer.Prog.models_push _ (fun ρ => Type (max v u)) (GermKit.U.standard (Type (max v u))) _ q18 _ (fun i => q38 (q40.run (q46.run i)) × q44 (q46.run i)) (@Transfer.Prog.models_empty q46.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ q50) :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => FMeasure ρ.2) _ _ q53 :); have q56 := (@Transfer.Prog.fits q46.stage
        ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × FMeasure ρ.1.2) × FMeasure ρ.1.2) (fun ρ => FMeasure (ρ.1.1.1.2 × ρ.1.1.2)) (fun ρ => FMeasure.prod ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × FMeasure ρ.1.2) (fun ρ => FMeasure ρ.1.2) q13 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => FMeasure ρ.1.2) q9 q55 μ) ν) q22 (fun i => ⟨⟨⟨⟨PUnit.unit, q38
        (q40.run (q46.run i))⟩, q44 (q46.run i)⟩, q41 (q46.run i)⟩, q47 i⟩) q52 q54 :); (Transfer.doneBase q46.stage _ q56 :) :); (Transfer.discharge _ _ q13 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ J _ q44 (@Transfer.Prog.models_empty _) q45)) q57 :) :); (Transfer.dischargeFixed _ _ _ _ _ q43 q59 :) :); (Transfer.discharge _ _ q9 _ _ (@Transfer.Prog.rep_readType q37 _ _ _ _ (@Transfer.Prog.models_push q37
        (PUnit.{1}) _ _ _ I _ q38 (@Transfer.Prog.models_empty q37) q39)) q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q37 (Type (u + 1)) (Type u)) q62 :)
      let q88 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => Finset ρ.1.2) (HFinset I) q55 (supp μ)
      have q97 := fun (q70 : ShelfModel.Stage) => have q95 := (fun (q71 : ShelfModel.Sample → Type u) (q72 : Rep q70 I q71) => have q93 := (fun (q73 : Reidx q70) (q74 : (i : ShelfModel.Sample) → Finset (q71 (q73.run i)))
        (q75 : Rep q73.stage (supp μ) q74) => have q76 := (@Transfer.tr_std q73.stage (Type (v + 1)) (Type v) :); have q92 := (fun (q77 : ShelfModel.Sample → Type v) (q78 : Rep q73.stage J q77) => have q90 := (fun (q79 : Reidx q73.stage)
        (q80 : (i : ShelfModel.Sample) → Finset (q77 (q79.run i))) (q81 : Rep q79.stage (supp ν) q80) => have q82 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q71 (q73.run (q79.run i)))
        (@Transfer.Prog.models_empty q79.stage) (Rep.reidx (Rep.reidx q72 q73) q79) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q77 (q79.run i)) q82 (Rep.reidx q78 q79) :);
        have q84 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) (HFinset I) _ (supp μ) _ (fun i => q74 (q79.run i)) q83 (Rep.reidx q75 q79) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) (HFinset J) _
        (supp ν) _ q80 q84 q81 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type (max v u)) (GermKit.U.standard (Type (max v u))) _ q18 _ (fun i => q71 (q73.run (q79.run i)) × q77 (q79.run i))
        (@Transfer.Prog.models_empty q79.stage) (@Transfer.Prog.rep_readType _ _ _ q55 _ q83) :); have q87 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q86 :); have q89 := (@Transfer.Prog.fits q79.stage
        ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × Finset ρ.1.2) × Finset ρ.1.2) (fun ρ => Finset (ρ.1.1.1.2 × ρ.1.1.2)) (fun ρ => ρ.1.2 ×ˢ ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × Finset ρ.1.2)
        (fun ρ => Finset ρ.1.2) (HFinset J) q88 (supp ν)) (HFinset q18) (fun i => ⟨⟨⟨⟨PUnit.unit, q71 (q73.run (q79.run i))⟩, q77 (q79.run i)⟩, q74 (q79.run i)⟩, q80 i⟩) q85 q87 :); (Transfer.doneBase q79.stage _ q89 :) :);
        (Transfer.discharge _ _ (HFinset J) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ q77 (@Transfer.Prog.models_empty _) q78)) q90 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ q76 q92 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q70 _ _ _ _ (@Transfer.Prog.models_push q70 (PUnit.{1}) _ _ _ I _ q71
        (@Transfer.Prog.models_empty q70) q72)) q93 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q70 (Type (u + 1)) (Type u)) q95 :)
      have q112 := fun (q98 : ShelfModel.Stage) => have q110 := (fun (q99 : ShelfModel.Sample → Type u) (q100 : Rep q98 I q99) => have q108 := (fun (q101 : Reidx q98) (q102 : (i : ShelfModel.Sample) → FMeasure (q99 (q101.run i)))
        (q103 : Rep q101.stage μ q102) => have q104 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q99 (q101.run i)) (@Transfer.Prog.models_empty q101.stage) (Rep.reidx q100 q101) :);
        have q105 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q9 _ μ _ q102 q104 q103 :); have q106 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q104 :); have q107 := (@Transfer.Prog.fits q101.stage
        ((ρ : (_ : PUnit.{1}) × Type u) × FMeasure ρ.2) (fun ρ => Finset ρ.1.2) (fun ρ => FMeasure.supp ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => FMeasure ρ.2) q9 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u)
        (GermKit.U.standard (Type u)) Transfer.Prog.empty I) μ) (HFinset I) (fun i => ⟨⟨PUnit.unit, q99 (q101.run i)⟩, q102 i⟩) q105 q106 :); (Transfer.doneBase q101.stage _ q107 :) :); (Transfer.discharge _ _ q9 _ _
        (@Transfer.Prog.rep_readType q98 _ _ _ _ (@Transfer.Prog.models_push q98 (PUnit.{1}) _ _ _ I _ q99 (@Transfer.Prog.models_empty q98) q100)) q108 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q98 (Type (u + 1)) (Type u)) q110 :)
      have q129 := fun (q115 : ShelfModel.Stage) => have q127 := (fun (q116 : ShelfModel.Sample → Type v) (q117 : Rep q115 J q116) => have q125 := (fun (q118 : Reidx q115) (q119 : (i : ShelfModel.Sample) → FMeasure (q116 (q118.run i)))
        (q120 : Rep q118.stage ν q119) => have q121 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q116 (q118.run i)) (@Transfer.Prog.models_empty q118.stage) (Rep.reidx q117 q118) :);
        have q122 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q13 _ ν _ q119 q121 q120 :); have q123 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q121 :); have q124 := (@Transfer.Prog.fits q118.stage
        ((ρ : (_ : PUnit.{1}) × Type v) × FMeasure ρ.2) (fun ρ => Finset ρ.1.2) (fun ρ => FMeasure.supp ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type v) (fun ρ => FMeasure ρ.2) q13 (Transfer.Prog.push PUnit.{1} (fun ρ => Type v)
        (GermKit.U.standard (Type v)) Transfer.Prog.empty J) ν) (HFinset J) (fun i => ⟨⟨PUnit.unit, q116 (q118.run i)⟩, q119 i⟩) q122 q123 :); (Transfer.doneBase q118.stage _ q124 :) :); (Transfer.discharge _ _ q13 _ _
        (@Transfer.Prog.rep_readType q115 _ _ _ _ (@Transfer.Prog.models_push q115 (PUnit.{1}) _ _ _ J _ q116 (@Transfer.Prog.models_empty q115) q117)) q125 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q115 (Type (v + 1)) (Type v)) q127 :)
      have q148 := fun (q1 : ShelfModel.Stage) => have q146 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q144 := (fun (q4 : ShelfModel.Sample → Type v) (q5 : Rep q1 J q4) => have q142 := (fun (q6 : Reidx q1)
        (q7 : (i : ShelfModel.Sample) → FMeasure (q2 (q6.run i))) (q8 : Rep q6.stage μ q7) => have q140 := (fun (q10 : Reidx q6.stage) (q11 : (i : ShelfModel.Sample) → FMeasure (q4 (q6.run (q10.run i)))) (q12 : Rep q10.stage ν q11) =>
        have q33 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q6.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q6) q10) :);
        have q34 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q4 (q6.run (q10.run i))) q33 (Rep.reidx (Rep.reidx q5 q6) q10) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type (max v u)) (GermKit.U.standard (Type (max v u))) _ q18 _ (fun i => q2 (q6.run (q10.run i)) × q4 (q6.run (q10.run i)))
        (@Transfer.Prog.models_empty q10.stage) q35 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.1.2) q9 _ μ _ (fun i => q7 (q10.run i)) q34 (Rep.reidx q8 q10) :); have q66 := (Transfer.Prog.models_push _ (fun ρ =>
        FMeasure ρ.1.2) q13 _ ν _ q11 q65 q12 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q64) _ q66 :); have q68 := (@Transfer.Prog.models_push q10.stage ((_ : PUnit.{1}) × Type (max v u)) (fun ρ =>
        FMeasure ρ.2) q22 q27 q23 (fun i => ⟨PUnit.unit, q2 (q6.run (q10.run i)) × q4 (q6.run (q10.run i))⟩) (fun i => FMeasure.prod (q7 (q10.run i)) (q11 i)) q36 q67 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q32) _ q68 :); have q113 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q112) _ (@Transfer.Prog.models_push _ _ _ q9 _ μ _ _ q33 (Rep.reidx q8 q10)) :);
        have q114 := (@Transfer.Prog.models_push q10.stage ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => Finset ρ.1.2) (HFinset I) q55 (supp μ) (fun i => ⟨⟨PUnit.unit, q2 (q6.run (q10.run i))⟩, q4 (q6.run (q10.run i))⟩) (fun i =>
        FMeasure.supp (q7 (q10.run i))) q34 q113 :); have q130 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q4 (q6.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx
        (Rep.reidx q5 q6) q10) :); have q131 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q13 _ ν _ q11 q130 q12 :); have q132 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q129) _ q131 :);
        have q133 := (@Transfer.Prog.models_push q10.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × Finset ρ.1.2) (fun ρ => Finset ρ.1.2) (HFinset J) q88 (supp ν) (fun i => ⟨⟨⟨PUnit.unit, q2 (q6.run (q10.run i))⟩, q4 (q6.run
        (q10.run i))⟩, FMeasure.supp (q7 (q10.run i))⟩) (fun i => FMeasure.supp (q11 i)) q114 q132 :); have q134 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q97) _ q133 :); have q135 := (Transfer.tr_eq _ _ (supp q23)
        (HFinset.product (supp μ) (supp ν)) _ _ q69 q134 :); have q138 := (fun (q136 : ShelfModel.Sample) => @q0 (q2 (q6.run (q10.run q136))) (q4 (q6.run (q10.run q136))) (q7 (q10.run q136)) (q11 q136) :); (Transfer.doneBase q10.stage _
        (Transfer.finish _ _ q135 q138) :) :); (Transfer.discharge _ _ q13 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q1 _ _ J q4 q5 q6))) q140 :) :); (Transfer.discharge _ _ q9 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q142 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) q144 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q146 :)
      exact Transfer.doneClose _ _ q148); clear I J supp_prod μ ν; intro I J μ ν)
  classical
  ext ⟨i,j⟩
  rw [Finset.mem_product,FMeasure.mem_supp_iff,FMeasure.mem_supp_iff,FMeasure.mem_supp_iff,
    ← mul_ne_zero_iff]
  refine iff_of_eq (congrArg (· ≠ (0 : ℝ)) ?_)
  rw [FMeasure.weight,FMeasure.eval_prod, ← μ.spike]
  congr 1; funext x
  by_cases h : i = x
  · subst x; simp [FMeasure.weight]
  · simp [h]

theorem HMeasure.prod_mem {μ : HMeasure I} {ν : HMeasure J} {i : I} {j : J}
    (hi : i ∈ supp μ) (hj : j ∈ supp ν) : ipair i j ∈ supp (prod μ ν) := by
  rw [supp_prod]
  (suffices q0 : ∀ {I : Type u} {μ : FMeasure I} {i : I}, i ∈ FMeasure.supp μ → ∀ {J : Type v} {ν : FMeasure J} {j : J}, j ∈ FMeasure.supp ν → (i, j) ∈ FMeasure.supp μ ×ˢ FMeasure.supp ν from (by
      set_option backward.isDefEq.respectTransparency false in
      have q25 := fun (q11 : ShelfModel.Stage) => have q23 := (fun (q12 : ShelfModel.Sample → Type u) (q13 : Rep q11 I q12) => have q21 := (fun (q14 : Reidx q11) (q15 : (i : ShelfModel.Sample) → FMeasure (q12 (q14.run i)))
        (q16 : Rep q14.stage μ q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q12 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q13 q14) :);
        have q18 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure I) _ μ _ q15 q17 q16 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q17 :); have q20 := (@Transfer.Prog.fits q14.stage
        ((ρ : (_ : PUnit.{1}) × Type u) × FMeasure ρ.2) (fun ρ => Finset ρ.1.2) (fun ρ => FMeasure.supp ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => FMeasure ρ.2) (HMeasure I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u)
        (GermKit.U.standard (Type u)) Transfer.Prog.empty I) μ) (HFinset I) (fun i => ⟨⟨PUnit.unit, q12 (q14.run i)⟩, q15 i⟩) q18 q19 :); (Transfer.doneBase q14.stage _ q20 :) :); (Transfer.discharge _ _ (HMeasure I) _ _
        (@Transfer.Prog.rep_readType q11 _ _ _ _ (@Transfer.Prog.models_push q11 (PUnit.{1}) _ _ _ I _ q12 (@Transfer.Prog.models_empty q11) q13)) q21 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 (Type (u + 1)) (Type u)) q23 :)
      have q56 := fun (q42 : ShelfModel.Stage) => have q54 := (fun (q43 : ShelfModel.Sample → Type v) (q44 : Rep q42 J q43) => have q52 := (fun (q45 : Reidx q42) (q46 : (i : ShelfModel.Sample) → FMeasure (q43 (q45.run i)))
        (q47 : Rep q45.stage ν q46) => have q48 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q43 (q45.run i)) (@Transfer.Prog.models_empty q45.stage) (Rep.reidx q44 q45) :);
        have q49 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure J) _ ν _ q46 q48 q47 :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q48 :); have q51 := (@Transfer.Prog.fits q45.stage
        ((ρ : (_ : PUnit.{1}) × Type v) × FMeasure ρ.2) (fun ρ => Finset ρ.1.2) (fun ρ => FMeasure.supp ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type v) (fun ρ => FMeasure ρ.2) (HMeasure J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type v)
        (GermKit.U.standard (Type v)) Transfer.Prog.empty J) ν) (HFinset J) (fun i => ⟨⟨PUnit.unit, q43 (q45.run i)⟩, q46 i⟩) q49 q50 :); (Transfer.doneBase q45.stage _ q51 :) :); (Transfer.discharge _ _ (HMeasure J) _ _
        (@Transfer.Prog.rep_readType q42 _ _ _ _ (@Transfer.Prog.models_push q42 (PUnit.{1}) _ _ _ J _ q43 (@Transfer.Prog.models_empty q42) q44)) q52 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42 (Type (v + 1)) (Type v)) q54 :)
      have q93 := fun (q69 : ShelfModel.Stage) => have q91 := (fun (q70 : ShelfModel.Sample → Type u) (q71 : Rep q69 I q70) => have q89 := (fun (q72 : Reidx q69) (q73 : (i : ShelfModel.Sample) → Finset (q70 (q72.run i)))
        (q74 : Rep q72.stage (supp μ) q73) => have q75 := (@Transfer.tr_std q72.stage (Type (v + 1)) (Type v) :); have q88 := (fun (q76 : ShelfModel.Sample → Type v) (q77 : Rep q72.stage J q76) => have q86 := (fun (q78 : Reidx q72.stage)
        (q79 : (i : ShelfModel.Sample) → Finset (q76 (q78.run i))) (q80 : Rep q78.stage (supp ν) q79) => have q81 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q70 (q72.run (q78.run i)))
        (@Transfer.Prog.models_empty q78.stage) (Rep.reidx (Rep.reidx q71 q72) q78) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q76 (q78.run i)) q81 (Rep.reidx q77 q78) :);
        have q83 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) (HFinset I) _ (supp μ) _ (fun i => q73 (q78.run i)) q82 (Rep.reidx q74 q78) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) (HFinset J) _
        (supp ν) _ q79 q83 q80 :); have q85 := (Transfer.Prog.fits _ (fun ρ => Finset (ρ.1.1.1.2 × ρ.1.1.2)) (fun ρ => ρ.1.2 ×ˢ ρ.2) _ (HFinset (ProdObj I J)) _ q84 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q78.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q82))) :); (Transfer.doneBase q78.stage _ q85 :) :); (Transfer.discharge _ _ (HFinset J) _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ q76 (@Transfer.Prog.models_empty _) q77)) q86 :) :); (Transfer.dischargeFixed _ _ _ _ _ q75 q88 :) :); (Transfer.discharge _ _
        (HFinset I) _ _ (@Transfer.Prog.rep_readType q69 _ _ _ _ (@Transfer.Prog.models_push q69 (PUnit.{1}) _ _ _ I _ q70 (@Transfer.Prog.models_empty q69) q71)) q89 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q69 (Type (u + 1)) (Type u)) q91 :)
      have q125 := fun (q1 : ShelfModel.Stage) => have q123 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q121 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → FMeasure (q2 (q4.run i)))
        (q6 : Rep q4.stage μ q5) => have q119 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run i))) (q9 : Rep q7.stage i q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
        (Type u)) _ I _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q25) _
        (@Transfer.Prog.models_push _ _ _ _ _ μ _ _ q10 (@Rep.reidx _ _ _ μ q5 q6 q7)) :); have q27 := (@Transfer.Prog.models_push q7.stage ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) (supp μ) (fun i => ⟨PUnit.unit, q2 (q4.run (q7.run i))⟩) (fun i => FMeasure.supp (q5 (q7.run i))) q10 q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2) I _ i _ q8 q27 q9 :); have q29 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q28 :); have q118 := (fun (q30 : Reidx q7.stage) (q31 : ∀ (i : ShelfModel.Sample), q8 (q30.run i) ∈ FMeasure.supp (q5 (q7.run
        (q30.run i)))) => have q32 := (@Transfer.tr_std q30.stage (Type (v + 1)) (Type v) :); have q117 := (fun (q33 : ShelfModel.Sample → Type v) (q34 : Rep q30.stage J q33) => have q115 := (fun (q35 : Reidx q30.stage)
        (q36 : (i : ShelfModel.Sample) → FMeasure (q33 (q35.run i))) (q37 : Rep q35.stage ν q36) => have q113 := (fun (q38 : Reidx q35.stage) (q39 : (i : ShelfModel.Sample) → q33 (q35.run (q38.run i))) (q40 : Rep q38.stage j q39) =>
        have q41 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q33 (q35.run (q38.run i))) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx (Rep.reidx q34 q35) q38) :);
        have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q56) _ (@Transfer.Prog.models_push _ _ _ _ _ ν _ _ q41 (@Rep.reidx _ _ _ ν q36 q37 q38)) :); have q58 := (@Transfer.Prog.models_push q38.stage
        ((_ : PUnit.{1}) × Type v) (fun ρ => Finset ρ.2) (HFinset J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) (GermKit.U.standard (Type v)) Transfer.Prog.empty J) (supp ν) (fun i => ⟨PUnit.unit, q33 (q35.run (q38.run i))⟩) (fun i =>
        FMeasure.supp (q36 (q38.run i))) q41 q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ j _ q39 q58 q40 :); have q60 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q59 :); have q94 := (Rep.reidx
        (@Rep.reidx _ _ _ μ _ (@Rep.reidx _ _ _ μ _ (@Rep.reidx _ _ _ μ q5 q6 q7) q30) q35) q38 :); have q112 := (fun (q61 : Reidx q38.stage) (q62 : ∀ (i : ShelfModel.Sample), q39 (q61.run i) ∈ FMeasure.supp (q36 (q38.run (q61.run i)))) =>
        have q63 := (Rep.reidx (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (Rep.reidx (Rep.reidx q3 q4) q7) q30) q35) q38) q61 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
        (Type u)) _ I _ (fun i => q2 (q4.run (q7.run (q30.run (q35.run (q38.run (q61.run i))))))) (@Transfer.Prog.models_empty q61.stage) q63 :); have q65 := (Rep.reidx (Rep.reidx (Rep.reidx q34 q35) q38) q61 :);
        have q66 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q33 (q35.run (q38.run (q61.run i)))) q64 q65 :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q66 :);
        have q68 := (Transfer.Prog.models_push _ (fun ρ => Type (max u v)) (GermKit.U.standard (Type (max u v))) _ (ProdObj I J) _ (fun i => q2 (q4.run (q7.run (q30.run (q35.run (q38.run (q61.run i)))))) × q33 (q35.run (q38.run
        (q61.run i)))) (@Transfer.Prog.models_empty q61.stage) q67 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure I) _ μ _ (fun i => q5 (q7.run (q30.run (q35.run (q38.run (q61.run i)))))) q64
        (Rep.reidx q94 q61) :); have q96 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q25) _ q95 :); have q97 := (@Transfer.Prog.models_push q61.stage ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => Finset ρ.1.2)
        (HFinset I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) J) (supp μ) (fun i =>
        ⟨⟨PUnit.unit, q2 (q4.run (q7.run (q30.run (q35.run (q38.run (q61.run i))))))⟩, q33 (q35.run (q38.run (q61.run i)))⟩) (fun i => FMeasure.supp (q5 (q7.run (q30.run (q35.run (q38.run (q61.run i))))))) q66 q96 :);
        have q98 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q56) _ (@Transfer.Prog.models_push _ _ _ _ _ ν _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty q61.stage) q65)
        (@Rep.reidx _ _ _ ν _ (@Rep.reidx _ _ _ ν q36 q37 q38) q61)) :); have q99 := (@Transfer.Prog.models_push q61.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × Finset ρ.1.2) (fun ρ => Finset ρ.1.2) (HFinset J)
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => Finset ρ.1.2) (HFinset I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) J) (supp μ)) (supp ν) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run (q30.run (q35.run (q38.run (q61.run i))))))⟩, q33 (q35.run (q38.run (q61.run i)))⟩, FMeasure.supp (q5
        (q7.run (q30.run (q35.run (q38.run (q61.run i))))))⟩) (fun i => FMeasure.supp (q36 (q38.run (q61.run i)))) q97 q98 :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q93) _ q99 :);
        have q101 := (@Transfer.Prog.models_push q61.stage ((_ : PUnit.{1}) × Type (max u v)) (fun ρ => Finset ρ.2) (HFinset (ProdObj I J)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type (max u v)) (GermKit.U.standard (Type
        (max u v))) Transfer.Prog.empty (ProdObj I J)) (HFinset.product (supp μ) (supp ν)) (fun i => ⟨PUnit.unit, q2 (q4.run (q7.run (q30.run (q35.run (q38.run (q61.run i)))))) × q33 (q35.run (q38.run (q61.run i)))⟩) (fun i => FMeasure.supp
        (q5 (q7.run (q30.run (q35.run (q38.run (q61.run i)))))) ×ˢ FMeasure.supp (q36 (q38.run (q61.run i)))) q68 q100 :); have q102 := (Rep.reidx (@Rep.reidx _ I _ i _ (@Rep.reidx _ I _ i _ (@Rep.reidx _ I _ i q8 q9 q30) q35) q38) q61 :);
        have q103 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ (fun i => q8 (q30.run (q35.run (q38.run (q61.run i))))) q66 q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ j _ (fun i => q39
        (q61.run i)) q103 (Rep.reidx q40 q61) :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 I J i j) _ q104 :); have q106 := (@Transfer.Prog.models_push q61.stage ((ρ : (_ : PUnit.{1}) × Type (max u v)) × Finset ρ.2)
        (fun ρ => ρ.1.2) (ProdObj I J) (Transfer.Prog.push ((_ : PUnit.{1}) × Type (max u v)) (fun ρ => Finset ρ.2) (HFinset (ProdObj I J)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type (max u v)) (GermKit.U.standard (Type
        (max u v))) Transfer.Prog.empty (ProdObj I J)) (HFinset.product (supp μ) (supp ν))) (ipair i j) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q7.run (q30.run (q35.run (q38.run (q61.run i)))))) × q33 (q35.run (q38.run
        (q61.run i)))⟩, FMeasure.supp (q5 (q7.run (q30.run (q35.run (q38.run (q61.run i)))))) ×ˢ FMeasure.supp (q36 (q38.run (q61.run i)))⟩) (fun i => (q8 (q30.run (q35.run (q38.run (q61.run i)))), q39 (q61.run i))) q101 q105 :);
        have q107 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q106 :); have q110 := (fun (q108 : ShelfModel.Sample) => q0 (q31 (q35.run (q38.run (q61.run q108)))) (q62 q108) :); (Transfer.doneBase q61.stage _
        (Transfer.finish _ _ q107 q110) :) :); (Transfer.dischargeProof _ _ _ hj _ q60 q112 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q34 q35) q113 :) :); (Transfer.discharge _ _ (HMeasure J) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ q33 (@Transfer.Prog.models_empty _) q34)) q115 :) :); (Transfer.dischargeFixed _ _ _ _ _ q32 q117 :) :); (Transfer.dischargeProof _ _ _ hi _ q29 q118 :) :);
        (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q4) q119 :) :); (Transfer.discharge _ _ (HMeasure I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2
        (@Transfer.Prog.models_empty q1) q3)) q121 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q123 :)
      exact Transfer.doneClose _ _ q125); clear I J prod_mem μ ν i j hi hj; intro I μ i hi J ν j hj)
  exact Finset.mem_product.mpr ⟨hi,hj⟩

instance slim_prod (μ : HMeasure I) (ν : HMeasure J) [SlimSupport μ] [SlimSupport ν] :
    SlimSupport (prod μ ν) := by
  have : Testable (SupportObj μ) := SlimSupport.test
  have : Testable (SupportObj ν) := SlimSupport.test
  constructor
  refine ⟨inferInstance,?_⟩
  have h : hcard (SupportObj (prod μ ν)) = hcard (SupportObj μ ×ᵢ SupportObj ν) := by
    unfold SupportObj; rw [supp_prod,HFinset.hcard_sub]
    (suffices q0 : ∀ {I : Type u} {J : Type v} (μ : FMeasure I) (ν : FMeasure J), Finset.card (FMeasure.supp μ ×ˢ FMeasure.supp ν) = Nat.card (↥(FMeasure.supp μ) × ↥(FMeasure.supp ν)) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q19 := supp μ
        let q20 := supp ν
        let q21 := HFinset.product q19 q20
        have q28 := fun (q12 : ShelfModel.Stage) => have q13 := (@Transfer.tr_std q12 (Type ((max u v) + 1)) (Type (max u v)) :); have q27 := (fun (q14 : ShelfModel.Sample → Type (max u v)) (q15 : Rep q12 (ProdObj I J) q14) =>
          have q25 := (fun (q16 : Reidx q12) (q17 : (i : ShelfModel.Sample) → Finset (q14 (q16.run i))) (q18 : Rep q16.stage q21 q17) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type (max u v)) (GermKit.U.standard (Type
          (max u v))) _ (ProdObj I J) _ (fun i => q14 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q15 q16) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset
          (ProdObj I J)) _ q21 _ q17 q22 q18 :); have q24 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Finset.card ρ.2) _ (fixed ℕ) _ q23 (@Transfer.tr_std q16.stage Type ℕ) :); (Transfer.doneBase q16.stage _ q24 :) :);
          (Transfer.discharge _ _ (HFinset (ProdObj I J)) _ _ (@Transfer.Prog.rep_readType q12 _ _ _ _ (@Transfer.Prog.models_push q12 (PUnit.{1}) _ _ _ _ _ q14 (@Transfer.Prog.models_empty q12) q15)) q25 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ q13 q27 :)
        have q57 := fun (q33 : ShelfModel.Stage) => have q55 := (fun (q34 : ShelfModel.Sample → Type u) (q35 : Rep q33 I q34) => have q53 := (fun (q36 : Reidx q33) (q37 : (i : ShelfModel.Sample) → Finset (q34 (q36.run i)))
          (q38 : Rep q36.stage q19 q37) => have q39 := (@Transfer.tr_std q36.stage (Type (v + 1)) (Type v) :); have q52 := (fun (q40 : ShelfModel.Sample → Type v) (q41 : Rep q36.stage J q40) => have q50 := (fun (q42 : Reidx q36.stage)
          (q43 : (i : ShelfModel.Sample) → Finset (q40 (q42.run i))) (q44 : Rep q42.stage q20 q43) => have q45 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q34 (q36.run (q42.run i)))
          (@Transfer.Prog.models_empty q42.stage) (Rep.reidx (Rep.reidx q35 q36) q42) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q40 (q42.run i)) q45 (Rep.reidx q41 q42) :);
          have q47 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) (HFinset I) _ q19 _ (fun i => q37 (q42.run i)) q46 (Rep.reidx q38 q42) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2)
          (HFinset J) _ q20 _ q43 q47 q44 :); have q49 := (Transfer.Prog.fits _ (fun ρ => Finset (ρ.1.1.1.2 × ρ.1.1.2)) (fun ρ => ρ.1.2 ×ˢ ρ.2) _ (HFinset (ProdObj I J)) _ q48 (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q42.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q46))) :); (Transfer.doneBase q42.stage _ q49 :) :); (Transfer.discharge _ _ (HFinset J) _ _
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ q40 (@Transfer.Prog.models_empty _) q41)) q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ q39 q52 :) :); (Transfer.discharge _ _
          (HFinset I) _ _ (@Transfer.Prog.rep_readType q33 _ _ _ _ (@Transfer.Prog.models_push q33 (PUnit.{1}) _ _ _ I _ q34 (@Transfer.Prog.models_empty q33) q35)) q53 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q33 (Type (u + 1)) (Type u)) q55 :)
        have q72 := fun (q58 : ShelfModel.Stage) => have q70 := (fun (q59 : ShelfModel.Sample → Type u) (q60 : Rep q58 I q59) => have q68 := (fun (q61 : Reidx q58) (q62 : (i : ShelfModel.Sample) → FMeasure (q59 (q61.run i)))
          (q63 : Rep q61.stage μ q62) => have q64 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q59 (q61.run i)) (@Transfer.Prog.models_empty q61.stage) (Rep.reidx q60 q61) :);
          have q65 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure I) _ μ _ q62 q64 q63 :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q64 :); have q67 := (@Transfer.Prog.fits q61.stage
          ((ρ : (_ : PUnit.{1}) × Type u) × FMeasure ρ.2) (fun ρ => Finset ρ.1.2) (fun ρ => FMeasure.supp ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => FMeasure ρ.2) (HMeasure I) (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) μ) (HFinset I) (fun i => ⟨⟨PUnit.unit, q59 (q61.run i)⟩, q62 i⟩) q65 q66 :); (Transfer.doneBase q61.stage _ q67 :) :); (Transfer.discharge _ _ (HMeasure I) _ _
          (@Transfer.Prog.rep_readType q58 _ _ _ _ (@Transfer.Prog.models_push q58 (PUnit.{1}) _ _ _ I _ q59 (@Transfer.Prog.models_empty q58) q60)) q68 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q58 (Type (u + 1)) (Type u)) q70 :)
        have q89 := fun (q75 : ShelfModel.Stage) => have q87 := (fun (q76 : ShelfModel.Sample → Type v) (q77 : Rep q75 J q76) => have q85 := (fun (q78 : Reidx q75) (q79 : (i : ShelfModel.Sample) → FMeasure (q76 (q78.run i)))
          (q80 : Rep q78.stage ν q79) => have q81 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q76 (q78.run i)) (@Transfer.Prog.models_empty q78.stage) (Rep.reidx q77 q78) :);
          have q82 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure J) _ ν _ q79 q81 q80 :); have q83 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q81 :); have q84 := (@Transfer.Prog.fits q78.stage
          ((ρ : (_ : PUnit.{1}) × Type v) × FMeasure ρ.2) (fun ρ => Finset ρ.1.2) (fun ρ => FMeasure.supp ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type v) (fun ρ => FMeasure ρ.2) (HMeasure J) (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type v) (GermKit.U.standard (Type v)) Transfer.Prog.empty J) ν) (HFinset J) (fun i => ⟨⟨PUnit.unit, q76 (q78.run i)⟩, q79 i⟩) q82 q83 :); (Transfer.doneBase q78.stage _ q84 :) :); (Transfer.discharge _ _ (HMeasure J) _ _
          (@Transfer.Prog.rep_readType q75 _ _ _ _ (@Transfer.Prog.models_push q75 (PUnit.{1}) _ _ _ J _ q76 (@Transfer.Prog.models_empty q75) q77)) q85 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q75 (Type (v + 1)) (Type v)) q87 :)
        let q97 := ProdObj (ISub (HFinset.pred q19)) (ISub (HFinset.pred q20))
        have q113 := fun (q98 : ShelfModel.Stage) => have q111 := (fun (q99 : ShelfModel.Sample → Type u) (q100 : Rep q98 I q99) => have q109 := (fun (q101 : Reidx q98) (q102 : (i : ShelfModel.Sample) → Finset (q99 (q101.run i)))
          (q103 : Rep q101.stage q19 q102) => have q104 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q99 (q101.run i)) (@Transfer.Prog.models_empty q101.stage) (Rep.reidx q100 q101) :);
          have q105 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q104 (@Transfer.tr_std q101.stage Type Prop) :); have q106 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q105 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ q19 _ q102 q104 q103 :); have q108 := (@Transfer.Prog.fits q101.stage ((ρ : (_ : PUnit.{1}) × Type u) × Finset ρ.2) (fun ρ =>
          ρ.1.2 → Prop) (fun ρ i => i ∈ ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) q19)
          (IPred I) (fun i => ⟨⟨PUnit.unit, q99 (q101.run i)⟩, q102 i⟩) q107 q106 :); (Transfer.doneBase q101.stage _ q108 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q98 _ _ _ _
          (@Transfer.Prog.models_push q98 (PUnit.{1}) _ _ _ I _ q99 (@Transfer.Prog.models_empty q98) q100)) q109 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q98 (Type (u + 1)) (Type u)) q111 :)
        have q133 := fun (q118 : ShelfModel.Stage) => have q131 := (fun (q119 : ShelfModel.Sample → Type v) (q120 : Rep q118 J q119) => have q129 := (fun (q121 : Reidx q118) (q122 : (i : ShelfModel.Sample) → Finset (q119 (q121.run i)))
          (q123 : Rep q121.stage q20 q122) => have q124 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q119 (q121.run i)) (@Transfer.Prog.models_empty q121.stage) (Rep.reidx q120 q121) :);
          have q125 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q124 (@Transfer.tr_std q121.stage Type Prop) :); have q126 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q125 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset J) _ q20 _ q122 q124 q123 :); have q128 := (@Transfer.Prog.fits q121.stage ((ρ : (_ : PUnit.{1}) × Type v) × Finset ρ.2) (fun ρ =>
          ρ.1.2 → Prop) (fun ρ i => i ∈ ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type v) (fun ρ => Finset ρ.2) (HFinset J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) (GermKit.U.standard (Type v)) Transfer.Prog.empty J) q20)
          (IPred J) (fun i => ⟨⟨PUnit.unit, q119 (q121.run i)⟩, q122 i⟩) q127 q126 :); (Transfer.doneBase q121.stage _ q128 :) :); (Transfer.discharge _ _ (HFinset J) _ _ (@Transfer.Prog.rep_readType q118 _ _ _ _
          (@Transfer.Prog.models_push q118 (PUnit.{1}) _ _ _ J _ q119 (@Transfer.Prog.models_empty q118) q120)) q129 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q118 (Type (v + 1)) (Type v)) q131 :)
        have q154 := fun (q1 : ShelfModel.Stage) => have q152 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q150 := (fun (q4 : ShelfModel.Sample → Type v) (q5 : Rep q1 J q4) => have q148 := (fun (q6 : Reidx q1)
          (q7 : (i : ShelfModel.Sample) → FMeasure (q2 (q6.run i))) (q8 : Rep q6.stage μ q7) => have q146 := (fun (q9 : Reidx q6.stage) (q10 : (i : ShelfModel.Sample) → FMeasure (q4 (q6.run (q9.run i)))) (q11 : Rep q9.stage ν q10) =>
          have q29 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q6.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q6) q9) :);
          have q30 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q4 (q6.run (q9.run i))) q29 (Rep.reidx (Rep.reidx q5 q6) q9) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 × ρ.2) _ _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type (max u v)) (GermKit.U.standard (Type (max u v))) _ (ProdObj I J) _ (fun i => q2 (q6.run (q9.run i)) × q4 (q6.run (q9.run i)))
          (@Transfer.Prog.models_empty q9.stage) q31 :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q72) _ (@Transfer.Prog.models_push _ _ _ _ _ μ _ _ q29 (@Rep.reidx _ _ _ μ q7 q8 q9)) :);
          have q74 := (@Transfer.Prog.models_push q9.stage ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => Finset ρ.1.2) (HFinset I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v))
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) J) q19 (fun i => ⟨⟨PUnit.unit, q2 (q6.run (q9.run i))⟩, q4 (q6.run (q9.run i))⟩) (fun i => FMeasure.supp (q7
          (q9.run i))) q30 q73 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q4 (q6.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q5 q6) q9) :);
          have q91 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure J) _ ν _ q10 q90 q11 :); have q92 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q89) _ q91 :);
          have q93 := (@Transfer.Prog.models_push q9.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × Finset ρ.1.2) (fun ρ => Finset ρ.1.2) (HFinset J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ =>
          Finset ρ.1.2) (HFinset I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard
          (Type u)) Transfer.Prog.empty I) J) q19) q20 (fun i => ⟨⟨⟨PUnit.unit, q2 (q6.run (q9.run i))⟩, q4 (q6.run (q9.run i))⟩, FMeasure.supp (q7 (q9.run i))⟩) (fun i => FMeasure.supp (q10 i)) q74 q92 :);
          have q94 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q57) _ q93 :); have q95 := (@Transfer.Prog.models_push q9.stage ((_ : PUnit.{1}) × Type (max u v)) (fun ρ => Finset ρ.2) (HFinset (ProdObj I J))
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type (max u v)) (GermKit.U.standard (Type (max u v))) Transfer.Prog.empty (ProdObj I J)) q21 (fun i => ⟨PUnit.unit, q2 (q6.run (q9.run i)) × q4 (q6.run (q9.run i))⟩) (fun i => FMeasure.supp
          (q7 (q9.run i)) ×ˢ FMeasure.supp (q10 i)) q32 q94 :); have q96 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q28) _ q95 :); have q114 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q113) _
          (@Transfer.Prog.models_push _ _ _ _ _ q19 _ _ q29 q73) :); have q115 := (@Transfer.Prog.models_push q9.stage ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u)
          (GermKit.U.standard (Type u)) Transfer.Prog.empty I) (HFinset.pred q19) (fun i => ⟨PUnit.unit, q2 (q6.run (q9.run i))⟩) (fun i i_1 => i_1 ∈ FMeasure.supp (q7 (q9.run i))) q29 q114 :); have q116 := (Transfer.Prog.rep_readType _
          (fun ρ => Subtype ρ.2) _ _ q115 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ (ISub (HFinset.pred q19)) _ (fun i => ↥(FMeasure.supp (q7 (q9.run i))))
          (@Transfer.Prog.models_empty q9.stage) q116 :); have q134 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q133) _ (@Transfer.Prog.models_push _ _ _ _ _ q20 _ _ q90 q92) :);
          have q135 := (@Transfer.Prog.models_push q9.stage ((_ : PUnit.{1}) × Type v) (fun ρ => ρ.2 → Prop) (IPred J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) (GermKit.U.standard (Type v)) Transfer.Prog.empty J) (HFinset.pred q20)
          (fun i => ⟨PUnit.unit, q4 (q6.run (q9.run i))⟩) (fun i i_1 => i_1 ∈ FMeasure.supp (q10 i)) q90 q134 :); have q136 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q135 :); have q137 := (Transfer.Prog.models_push _
          (fun ρ => Type v) (GermKit.U.standard (Type v)) _ (ISub (HFinset.pred q20)) _ (fun i => ↥(FMeasure.supp (q10 i))) q117 q136 :); have q138 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q137 :);
          have q139 := (Transfer.Prog.models_push _ (fun ρ => Type (max v u)) (GermKit.U.standard (Type (max v u))) _ q97 _ (fun i => ↥(FMeasure.supp (q7 (q9.run i))) × ↥(FMeasure.supp (q10 i)))
          (@Transfer.Prog.models_empty q9.stage) q138 :); have q140 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q97) _ q139 :); have q141 := (Transfer.tr_eq _ _ (HFinset.card q21) (hcard q97) _ _ q96 q140 :); have q144 := (fun
          (q142 : ShelfModel.Sample) => @q0 (q2 (q6.run (q9.run q142))) (q4 (q6.run (q9.run q142))) (q7 (q9.run q142)) (q10 q142) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q141 q144) :) :); (Transfer.discharge _ _
          (HMeasure J) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ J q4 q5 q6))) q146 :) :); (Transfer.discharge _ _ (HMeasure I) _ _
          (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q148 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (v + 1))
          (Type v)) q150 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q152 :)
        exact Transfer.doneClose _ _ q154); rename_i qc2 qc1 qc0; clear I J slim_prod μ ν qc2 qc1 qc0 this; intro I J μ ν)
    simp
  rw [h]
  exact Testable.card

theorem heval_prod (μ : HMeasure I) (ν : HMeasure J) [SlimSupport μ] [SlimSupport ν]
    {f : (I ×ᵢ J) → ℝˢ} (hf : Legal f) :
    heval (prod μ ν) f = heval μ (fun i => heval ν (fun j => f (ipair i j))) := by
  obtain ⟨a,ha⟩ := hf.on_supp (prod μ ν)
  rw [heval_eq_eval _ a ha, ← heval_congr μ (f:=fun i => heval ν (fun j => a (ipair i j)))
    (by exact fun I_1 => plot_fun fun J_1 r x a_1 => plot_heval (legal_auto J J_1) (legal_auto ν J_1) (plot_fun fun J_2 r x_1 a_2 => Plot.app (legal_ieval_const a J_2) (Transfer.Prog.plot_read
      ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × ρ.1.2) (fun ρ => ρ.1.2)
      (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
      Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) J) J_2) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2)))) a_2))))
      (by exact fun I_1 => plot_fun fun J_1 r x a => plot_heval (legal_auto J J_1) (legal_auto ν J_1) (plot_fun fun J_2 r x_1 a_1 => Plot.app (hf J_2) (Transfer.Prog.plot_read
      ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × ρ.1.2) (fun ρ => ρ.1.2)
      (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
      Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) J) J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2)))) a_1)))) (fun i hi => heval_congr ν
      (by exact fun I_1 => plot_fun fun J_1 r x a_1 => Plot.app (legal_ieval_const a J_1) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2))
      (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => ρ.1.2) I (Transfer.Prog.push
      ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) J) i) J_1) a_1)))
      (by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (hf J_1) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2))
      (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => ρ.1.2) I (Transfer.Prog.push
      ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) J) i) J_1) a)))
      (fun j hj => ha _ (prod_mem hi hj)))]
  (suffices q0 : ∀ {I : Type u} {J : Type v} (μ : FMeasure I) (ν : FMeasure J) (a : I × J → ℝ), (FMeasure.prod μ ν).eval a = μ.eval fun i => ν.eval fun j => a (i, j) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := GermKit.U.standard (Type v)
      let q10 := HMeasure I
      let q14 := HMeasure J
      let q18 := ProdObj I J
      let q20 := fixed ℝ
      let q39 := Arr q18 q20
      have q48 := fun (q26 : ShelfModel.Stage) => have q27 := (@Transfer.tr_std q26 (Type ((max u v) + 1)) (Type (max u v)) :); have q47 := (fun (q28 : ShelfModel.Sample → Type (max u v)) (q29 : Rep q26 q18 q28) => have q45 := (fun
        (q30 : Reidx q26) (q31 : (i : ShelfModel.Sample) → FMeasure (q28 (q30.run i))) (q32 : Rep q30.stage (prod μ ν) q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Type (max u v)) (GermKit.U.standard (Type (max u v))) _ q18 _
        (fun i => q28 (q30.run i)) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx q29 q30) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q20 _ (fun i => ℝ) q33
        (@Transfer.tr_std q30.stage Type ℝ) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q34 :); have q44 := (fun (q36 : Reidx q30.stage) (q37 : (i : ShelfModel.Sample) → q28 (q30.run (q36.run i)) → ℝ)
        (q38 : Rep q36.stage a q37) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Type (max u v)) (GermKit.U.standard (Type (max u v))) _ q18 _ (fun i => q28 (q30.run (q36.run i))) (@Transfer.Prog.models_empty q36.stage) (Rep.reidx
        (Rep.reidx q29 q30) q36) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) (HMeasure q18) _ (prod μ ν) _ (fun i => q31 (q36.run i)) q40 (Rep.reidx q32 q36) :); have q42 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ℝ) q39 _ a _ q37 q41 q38 :); have q43 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.1.2.eval ρ.2) _ q20 _ q42 (@Transfer.tr_std q36.stage Type ℝ) :); (Transfer.doneBase q36.stage _ q43 :) :);
        (Transfer.discharge _ _ q39 _ _ q35 q44 :) :); (Transfer.discharge _ _ (HMeasure q18) _ _ (@Transfer.Prog.rep_readType q26 _ _ _ _ (@Transfer.Prog.models_push q26 (PUnit.{1}) _ _ _ q18 _ q28
        (@Transfer.Prog.models_empty q26) q29)) q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ q27 q47 :)
      have q79 := fun (q53 : ShelfModel.Stage) => have q77 := (fun (q54 : ShelfModel.Sample → Type u) (q55 : Rep q53 I q54) => have q75 := (fun (q56 : Reidx q53) (q57 : (i : ShelfModel.Sample) → FMeasure (q54 (q56.run i)))
        (q58 : Rep q56.stage μ q57) => have q59 := (@Transfer.tr_std q56.stage (Type (v + 1)) (Type v) :); have q74 := (fun (q60 : ShelfModel.Sample → Type v) (q61 : Rep q56.stage J q60) => have q72 := (fun (q62 : Reidx q56.stage)
        (q63 : (i : ShelfModel.Sample) → FMeasure (q60 (q62.run i))) (q64 : Rep q62.stage ν q63) => have q65 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q54 (q56.run (q62.run i)))
        (@Transfer.Prog.models_empty q62.stage) (Rep.reidx (Rep.reidx q55 q56) q62) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type v) q6 _ J _ (fun i => q60 (q62.run i)) q65 (Rep.reidx q61 q62) :);
        have q67 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.1.2) q10 _ μ _ (fun i => q57 (q62.run i)) q66 (Rep.reidx q58 q62) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.1.2) q14 _ ν _ q63 q67 q64 :);
        have q69 := (Transfer.Prog.models_push _ (fun ρ => Type (max v u)) (GermKit.U.standard (Type (max v u))) _ q18 _ (fun i => q54 (q56.run (q62.run i)) × q60 (q62.run i)) (@Transfer.Prog.models_empty q62.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ q66) :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ => FMeasure ρ.2) _ _ q69 :); have q71 := (@Transfer.Prog.fits q62.stage
        ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × FMeasure ρ.1.2) × FMeasure ρ.1.2) (fun ρ => FMeasure (ρ.1.1.1.2 × ρ.1.1.2)) (fun ρ => FMeasure.prod ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × FMeasure ρ.1.2) (fun ρ => FMeasure ρ.1.2) q14 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => FMeasure ρ.1.2) q10 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) J) μ) ν) (HMeasure q18) (fun i => ⟨⟨⟨⟨PUnit.unit, q54 (q56.run (q62.run i))⟩, q60
        (q62.run i)⟩, q57 (q62.run i)⟩, q63 i⟩) q68 q70 :); (Transfer.doneBase q62.stage _ q71 :) :); (Transfer.discharge _ _ q14 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q6 _ J _ q60
        (@Transfer.Prog.models_empty _) q61)) q72 :) :); (Transfer.dischargeFixed _ _ _ _ _ q59 q74 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType q53 _ _ _ _ (@Transfer.Prog.models_push q53 (PUnit.{1}) _ _ _ I _ q54
        (@Transfer.Prog.models_empty q53) q55)) q75 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q53 (Type (u + 1)) (Type u)) q77 :)
      let q83 := Transfer.Prog.push PUnit.{1} (fun ρ => Type (max u v)) (GermKit.U.standard (Type (max u v))) Transfer.Prog.empty q18
      let q99 := opackOn (HFinset.pred (supp μ)) fun i => heval ν fun j => ieval a (ipair i j)
      have q109 := fun (q87 : ShelfModel.Stage) => have q107 := (fun (q88 : ShelfModel.Sample → Type u) (q89 : Rep q87 I q88) => have q105 := (fun (q90 : Reidx q87) (q91 : (i : ShelfModel.Sample) → FMeasure (q88 (q90.run i)))
        (q92 : Rep q90.stage μ q91) => have q93 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q88 (q90.run i)) (@Transfer.Prog.models_empty q90.stage) (Rep.reidx q89 q90) :);
        have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q20 _ (fun i => ℝ) q93 (@Transfer.tr_std q90.stage Type ℝ) :); have q95 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q94 :);
        have q104 := (fun (q96 : Reidx q90.stage) (q97 : (i : ShelfModel.Sample) → q88 (q90.run (q96.run i)) → ℝ) (q98 : Rep q96.stage q99 q97) => have q100 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
        (Type u)) _ I _ (fun i => q88 (q90.run (q96.run i))) (@Transfer.Prog.models_empty q96.stage) (Rep.reidx (Rep.reidx q89 q90) q96) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q10 _ μ _ (fun i => q91
        (q96.run i)) q100 (Rep.reidx q92 q96) :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr I q20) _ q99 _ q97 q101 q98 :); have q103 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.1.2.eval ρ.2) _ q20 _ q102
        (@Transfer.tr_std q96.stage Type ℝ) :); (Transfer.doneBase q96.stage _ q103 :) :); (Transfer.discharge _ _ (Arr I q20) _ _ q95 q104 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType q87 _ _ _ _
        (@Transfer.Prog.models_push q87 (PUnit.{1}) _ _ _ I _ q88 (@Transfer.Prog.models_empty q87) q89)) q105 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q87 (Type (u + 1)) (Type u)) q107 :)
      have q179 := fun (q1 : ShelfModel.Stage) => have q177 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q175 := (fun (q4 : ShelfModel.Sample → Type v) (q5 : Rep q1 J q4) => have q173 := (fun (q7 : Reidx q1)
        (q8 : (i : ShelfModel.Sample) → FMeasure (q2 (q7.run i))) (q9 : Rep q7.stage μ q8) => have q171 := (fun (q11 : Reidx q7.stage) (q12 : (i : ShelfModel.Sample) → FMeasure (q4 (q7.run (q11.run i)))) (q13 : Rep q11.stage ν q12) =>
        have q15 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q7.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q7) q11) :);
        have q16 := (Transfer.Prog.models_push _ (fun ρ => Type v) q6 _ J _ (fun i => q4 (q7.run (q11.run i))) q15 (Rep.reidx (Rep.reidx q5 q7) q11) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q16 :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => Type (max v u)) (GermKit.U.standard (Type (max v u))) _ q18 _ (fun i => q2 (q7.run (q11.run i)) × q4 (q7.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) q17 :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q20 _ (fun i => ℝ) q19 (@Transfer.tr_std q11.stage Type ℝ) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :);
        have q169 := (fun (q23 : Reidx q11.stage) (q24 : (i : ShelfModel.Sample) → q2 (q7.run (q11.run (q23.run i))) × q4 (q7.run (q11.run (q23.run i))) → ℝ) (q25 : Rep q23.stage a q24) => have q49 := (Transfer.Prog.models_push _ (fun ρ =>
        Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q7.run (q11.run (q23.run i)))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q11) q23) :); have q50 := (Transfer.Prog.models_push _
        (fun ρ => Type v) q6 _ J _ (fun i => q4 (q7.run (q11.run (q23.run i)))) q49 (Rep.reidx (Rep.reidx (Rep.reidx q5 q7) q11) q23) :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q50 :);
        have q52 := (Transfer.Prog.models_push _ (fun ρ => Type (max u v)) (GermKit.U.standard (Type (max u v))) _ q18 _ (fun i => q2 (q7.run (q11.run (q23.run i))) × q4 (q7.run (q11.run (q23.run i))))
        (@Transfer.Prog.models_empty q23.stage) q51 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.1.2) q10 _ μ _ (fun i => q8 (q11.run (q23.run i))) q50 (Rep.reidx (Rep.reidx q9 q11) q23) :);
        have q81 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.1.2) q14 _ ν _ (fun i => q12 (q23.run i)) q80 (Rep.reidx q13 q23) :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q79) _ q81 :);
        have q84 := (@Transfer.Prog.models_push q23.stage ((_ : PUnit.{1}) × Type (max u v)) (fun ρ => FMeasure ρ.2) (HMeasure q18) q83 (prod μ ν) (fun i => ⟨PUnit.unit, q2 (q7.run (q11.run (q23.run i))) × q4 (q7.run (q11.run
        (q23.run i)))⟩) (fun i => FMeasure.prod (q8 (q11.run (q23.run i))) (q12 (q23.run i))) q52 q82 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q39 _ a _ q24 q84 q25 :); have q86 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q48) _ q85 :); have q159 := (fun (q110 : Obj.El I) (q111 : Reidx q23.stage) (q112 : (i : ShelfModel.Sample) → q2 (q7.run (q11.run (q23.run (q111.run i))))) (q113 : Rep q111.stage q110 q112) =>
        let q126 := (opackOn (HFinset.pred (supp ν)) fun j => ieval a (ipair q110 j) :); have q136 := (fun (q114 : ShelfModel.Stage) => have q134 := (fun (q115 : ShelfModel.Sample → Type v) (q116 : Rep q114 J q115) => have q132 := (fun
        (q117 : Reidx q114) (q118 : (i : ShelfModel.Sample) → FMeasure (q115 (q117.run i))) (q119 : Rep q117.stage ν q118) => have q120 := (Transfer.Prog.models_push _ (fun ρ => Type v) q6 _ J _ (fun i => q115 (q117.run i))
        (@Transfer.Prog.models_empty q117.stage) (Rep.reidx q116 q117) :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q20 _ (fun i => ℝ) q120 (@Transfer.tr_std q117.stage Type ℝ) :);
        have q122 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q121 :); have q131 := (fun (q123 : Reidx q117.stage) (q124 : (i : ShelfModel.Sample) → q115 (q117.run (q123.run i)) → ℝ) (q125 : Rep q123.stage q126 q124) =>
        have q127 := (Transfer.Prog.models_push _ (fun ρ => Type v) q6 _ J _ (fun i => q115 (q117.run (q123.run i))) (@Transfer.Prog.models_empty q123.stage) (Rep.reidx (Rep.reidx q116 q117) q123) :);
        have q128 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q14 _ ν _ (fun i => q118 (q123.run i)) q127 (Rep.reidx q119 q123) :); have q129 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ)
        (Arr J q20) _ q126 _ q124 q128 q125 :); have q130 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.1.2.eval ρ.2) _ q20 _ q129 (@Transfer.tr_std q123.stage Type ℝ) :); (Transfer.doneBase q123.stage _ q130 :) :);
        (Transfer.discharge _ _ (Arr J q20) _ _ q122 q131 :) :); (Transfer.discharge _ _ q14 _ _ (@Transfer.Prog.rep_readType q114 _ _ _ _ (@Transfer.Prog.models_push q114 (PUnit.{1}) _ q6 _ J _ q115
        (@Transfer.Prog.models_empty q114) q116)) q132 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q114 (Type (v + 1)) (Type v)) q134 :) :); have q137 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q7) q11) q23) q111 :);
        have q153 := (fun (q138 : Obj.El J) (q139 : Reidx q111.stage) (q140 : (i : ShelfModel.Sample) → q4 (q7.run (q11.run (q23.run (q111.run (q139.run i)))))) (q141 : Rep q139.stage q138 q140) => have q142 := (Transfer.Prog.models_push _
        (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q7.run (q11.run (q23.run (q111.run (q139.run i)))))) (@Transfer.Prog.models_empty q139.stage) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q7) q11) q23) q111) q139) :); have q143 := (Transfer.Prog.models_push _ (fun ρ => Type v) q6 _ J _ (fun i => q4 (q7.run (q11.run (q23.run (q111.run (q139.run i)))))) q142 (Rep.reidx q137 q139) :);
        have q144 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q143 :); have q145 := (Transfer.Prog.models_push _ (fun ρ => Type (max u v)) (GermKit.U.standard (Type (max u v))) _ q18 _ (fun i => q2 (q7.run (q11.run (q23.run
        (q111.run (q139.run i))))) × q4 (q7.run (q11.run (q23.run (q111.run (q139.run i)))))) (@Transfer.Prog.models_empty q139.stage) q144 :); have q146 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q20 _
        (fun i => ℝ) q145 (@Transfer.tr_std q139.stage Type ℝ) :); have q147 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q39 _ a _ (fun i => q24 (q111.run (q139.run i))) q146 (@Rep.reidx _ _ _ a _
        (@Rep.reidx _ _ _ a q24 q25 q111) q139) :); have q148 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q110 _ (fun i => q112 (q139.run i)) q143 (@Rep.reidx _ I _ q110 q112 q113 q139) :); have q149 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2) J _ q138 _ q140 q148 q141 :); have q150 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 I J q110 q138) _ q149 :); have q151 := (@Transfer.Prog.models_push q139.stage ((ρ : (_ : (_ : PUnit.{1}) × Type
        (max u v)) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q18 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type (max u v)) × Type) (fun ρ => ρ.1.2 → ρ.2) q39 (Transfer.Prog.push ((_ : PUnit.{1}) × Type (max u v)) (fun ρ => Type)
        (GermKit.U.standard Type) q83 q20) a) (ipair q110 q138) (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run (q11.run (q23.run (q111.run (q139.run i))))) × q4 (q7.run (q11.run (q23.run (q111.run (q139.run i)))))⟩, ℝ⟩, q24 (q111.run (q139.run i))⟩)
        (fun i => (q112 (q139.run i), q140 i)) q147 q150 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q18 q20 a (ipair q110 q138)) _ q151 :) :); have q154 := (opackOn_rep _ _ (fun j => ieval a (ipair q110 j)) _ _ (fun i j => q24
        (q111.run i) (q112 i, j)) q137 (@Transfer.tr_std q111.stage Type ℝ) q153 (HFinset.pred (supp ν)) :); have q155 := (Transfer.Prog.models_push _ (fun ρ => Type v) q6 _ J _ (fun i => q4 (q7.run (q11.run (q23.run (q111.run i)))))
        (@Transfer.Prog.models_empty q111.stage) q137 :); have q156 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q14 _ ν _ (fun i => q12 (q23.run (q111.run i))) q155 (Rep.reidx (Rep.reidx q13 q23) q111) :);
        have q157 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr J q20) _ q126 _ (fun i j => q24 (q111.run i) (q112 i, j)) q156 q154 :); (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q136) _ q157 :) :);
        have q160 := (opackOn_rep _ _ (fun i => heval ν fun j => ieval a (ipair i j)) _ _ (fun i i_1 => (q12 (q23.run i)).eval fun j => q24 i (i_1, j)) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q11) q23)
        (@Transfer.tr_std q23.stage Type ℝ) q159 (HFinset.pred (supp μ)) :); have q161 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q10 _ μ _ (fun i => q8 (q11.run (q23.run i))) q49 (Rep.reidx (Rep.reidx q9 q11) q23) :);
        have q162 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr I q20) _ q99 _ (fun i i_1 => (q12 (q23.run i)).eval fun j => q24 i (i_1, j)) q161 q160 :); have q163 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q109) _ q162 :); have q164 := (Transfer.tr_eq _ _ (eval (prod μ ν) a) (heval μ fun i => heval ν fun j => ieval a (ipair i j)) _ _ q86 q163 :); have q167 := (fun (q165 : ShelfModel.Sample) => @q0 (q2 (q7.run
        (q11.run (q23.run q165)))) (q4 (q7.run (q11.run (q23.run q165)))) (q8 (q11.run (q23.run q165))) (q12 (q23.run q165)) (q24 q165) :); (Transfer.doneBase q23.stage _ (Transfer.finish _ _ q164 q167) :) :); (Transfer.discharge _ _
        (Arr q18 q20) _ _ q22 q169 :) :); (Transfer.discharge _ _ q14 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q6 _ J _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q1 q6 _ J q4 q5 q7))) q171 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q173 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) q175 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q177 :)
      exact Transfer.doneClose _ _ q179); rename_i qc1 qc0; clear I J heval_prod μ ν qc1 qc0 f hf a ha; intro I J μ ν a); rfl

theorem Legal.internal_pair [Testable (I ×ᵢ J)] {K : Obj}
    {f : I → J → K} (hf : Legal f) :
    ∃ g : (I ×ᵢ J) ⟶ᵢ K, f = fun i j => g (ipair i j) := by
  have : Legal (fun p => f (ifst p) (isnd p)) := by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (hf J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ =>
                                                      ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v)
                                                      (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) J) J_1) a))) (Transfer.Prog.plot_read
    ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push
    ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) J) J_1) a))
  obtain ⟨g,h⟩ := this.internal
  exact ⟨g,by rw [← h]; simp⟩


theorem heval_comm (μ : HMeasure I) (ν : HMeasure J) [SlimSupport μ] [SlimSupport ν]
    {f : I → J → ℝˢ} (hf : Legal f) :
    heval μ (fun i => heval ν (f i)) = heval ν (fun j => heval μ (fun i => f i j)) := by

  obtain ⟨a,ha⟩ := Legal.on_supp (prod μ ν) (f:=fun p => f (ifst p) (isnd p)) (by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (hf J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × ρ.1.2 × ρ.2)
                                                                                    (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => ρ.1.2 × ρ.2) (legal_auto
                                                                                    (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u)
                                                                                    (GermKit.U.standard (Type u)) Transfer.Prog.empty I) J) J_1) a))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × ρ.1.2 × ρ.2)
    (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v))
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) J) J_1) a)))
  have h i j (hi : i ∈ supp μ) (hj : j ∈ supp ν) : a (ipair i j) = f i j :=
    by simpa using ha _ (prod_mem hi hj)
  rw [← heval_congr μ (f:=fun i => heval ν (fun j => a (ipair i j))) (by exact fun I_1 => plot_fun fun J_1 r x a_1 => plot_heval (legal_auto J J_1) (legal_auto ν J_1) (plot_fun fun J_2 r x_1 a_2 => Plot.app (legal_ieval_const a J_2)
    (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × ρ.1.2)
    (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v))
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) J) J_2) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2)))) a_2))))
    (by exact fun I_1 => plot_fun fun J_1 r x a => plot_heval (legal_auto J J_1) (legal_auto ν J_1) (Plot.app (hf J_1) a))
        (fun i hi => heval_congr ν (by exact fun I_1 => plot_fun fun J_1 r x a_1 => Plot.app (legal_ieval_const a J_1) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × ρ.1.2) × ρ.1.2) (fun ρ =>
           ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ =>
           ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) J) i) J_1) a_1)))
           (by exact fun I_1 => Plot.app (hf I_1) (legal_auto i I_1)) (fun j hj => h i j hi hj)),
      ← heval_congr ν (f:=fun j => heval μ (fun i => a (ipair i j))) (by exact fun I_1 => plot_fun fun J_1 r x a_1 => plot_heval (legal_auto I J_1) (legal_auto μ J_1) (plot_fun fun J_2 r x_1 a_2 => Plot.app (legal_ieval_const a J_2)
        (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × ρ.1.2)
        (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v))
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) J) J_2) a_2) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2)))))))
        (by exact fun I_1 => plot_fun fun J_1 r x a => plot_heval (legal_auto I J_1) (legal_auto μ J_1) (plot_fun fun J_2 r x_1 a_1 => Plot.app (Plot.app (hf J_2) a_1) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2)
        (plot_id J_2)))))
        (fun j hj => heval_congr μ (by exact fun I_1 => plot_fun fun J_1 r x a_1 => Plot.app (legal_ieval_const a J_1) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × ρ.1.2) × ρ.1.2) (fun ρ =>
           ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => ρ.1.2)
           (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) J) J_1) a_1)
           (legal_auto j J_1)))) (by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (hf J_1) a) (legal_auto j J_1)) (fun i hi => h i j hi hj))]
  (suffices q0 : ∀ {I : Type u} (μ : FMeasure I) {J : Type v} (ν : FMeasure J) (a : I × J → ℝ), (μ.eval fun i => ν.eval fun j => a (i, j)) = ν.eval fun j => μ.eval fun i => a (i, j) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard (Type u)
      let q8 := HMeasure I
      let q12 := GermKit.U.standard (Type v)
      let q16 := HMeasure J
      let q20 := ProdObj I J
      let q22 := GermKit.U.standard Type
      let q23 := fixed ℝ
      let q41 := Arr I q23
      let q42 := HFinset.pred (supp μ)
      let q43 := opackOn q42 fun i => heval ν fun j => ieval a (ipair i j)
      have q53 := fun (q29 : ShelfModel.Stage) => have q51 := (fun (q30 : ShelfModel.Sample → Type u) (q31 : Rep q29 I q30) => have q49 := (fun (q32 : Reidx q29) (q33 : (i : ShelfModel.Sample) → FMeasure (q30 (q32.run i)))
        (q34 : Rep q32.stage μ q33) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q30 (q32.run i)) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx q31 q32) :); have q36 := (Transfer.Prog.models_push _
        (fun ρ => Type) q22 _ q23 _ (fun i => ℝ) q35 (@Transfer.tr_std q32.stage Type ℝ) :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q36 :); have q48 := (fun (q38 : Reidx q32.stage)
        (q39 : (i : ShelfModel.Sample) → q30 (q32.run (q38.run i)) → ℝ) (q40 : Rep q38.stage q43 q39) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q30 (q32.run (q38.run i)))
        (@Transfer.Prog.models_empty q38.stage) (Rep.reidx (Rep.reidx q31 q32) q38) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q8 _ μ _ (fun i => q33 (q38.run i)) q44 (Rep.reidx q34 q38) :);
        have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q41 _ q43 _ q39 q45 q40 :); have q47 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.1.2.eval ρ.2) _ q23 _ q46 (@Transfer.tr_std q38.stage Type ℝ) :);
        (Transfer.doneBase q38.stage _ q47 :) :); (Transfer.discharge _ _ q41 _ _ q37 q48 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q29 _ _ _ _ (@Transfer.Prog.models_push q29 (PUnit.{1}) _ q4 _ I _ q30
        (@Transfer.Prog.models_empty q29) q31)) q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 (Type (u + 1)) (Type u)) q51 :)
      let q70 := Arr J q23
      let q71 := HFinset.pred (supp ν)
      let q95 := Arr q20 q23
      let q100 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type (max u v)) × Type) (fun ρ => ρ.1.2 → ρ.2) q95 (Transfer.Prog.push ((_ : PUnit.{1}) × Type (max u v)) (fun ρ => Type) q22 (Transfer.Prog.push PUnit.{1} (fun ρ => Type
        (max u v)) (GermKit.U.standard (Type (max u v))) Transfer.Prog.empty q20) q23) a
      let q125 := opackOn q71 fun j => heval μ fun i => ieval a (ipair i j)
      have q135 := fun (q113 : ShelfModel.Stage) => have q133 := (fun (q114 : ShelfModel.Sample → Type v) (q115 : Rep q113 J q114) => have q131 := (fun (q116 : Reidx q113) (q117 : (i : ShelfModel.Sample) → FMeasure (q114 (q116.run i)))
        (q118 : Rep q116.stage ν q117) => have q119 := (Transfer.Prog.models_push _ (fun ρ => Type v) q12 _ J _ (fun i => q114 (q116.run i)) (@Transfer.Prog.models_empty q116.stage) (Rep.reidx q115 q116) :);
        have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) q22 _ q23 _ (fun i => ℝ) q119 (@Transfer.tr_std q116.stage Type ℝ) :); have q121 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q120 :); have q130 := (fun
        (q122 : Reidx q116.stage) (q123 : (i : ShelfModel.Sample) → q114 (q116.run (q122.run i)) → ℝ) (q124 : Rep q122.stage q125 q123) => have q126 := (Transfer.Prog.models_push _ (fun ρ => Type v) q12 _ J _ (fun i => q114 (q116.run
        (q122.run i))) (@Transfer.Prog.models_empty q122.stage) (Rep.reidx (Rep.reidx q115 q116) q122) :); have q127 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q16 _ ν _ (fun i => q117 (q122.run i)) q126
        (Rep.reidx q118 q122) :); have q128 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q70 _ q125 _ q123 q127 q124 :); have q129 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.1.2.eval ρ.2) _ q23 _ q128
        (@Transfer.tr_std q122.stage Type ℝ) :); (Transfer.doneBase q122.stage _ q129 :) :); (Transfer.discharge _ _ q70 _ _ q121 q130 :) :); (Transfer.discharge _ _ q16 _ _ (@Transfer.Prog.rep_readType q113 _ _ _ _
        (@Transfer.Prog.models_push q113 (PUnit.{1}) _ q12 _ J _ q114 (@Transfer.Prog.models_empty q113) q115)) q131 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q113 (Type (v + 1)) (Type v)) q133 :)
      have q207 := fun (q1 : ShelfModel.Stage) => have q205 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q203 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → FMeasure (q2 (q5.run i)))
        (q7 : Rep q5.stage μ q6) => have q9 := (@Transfer.tr_std q5.stage (Type (v + 1)) (Type v) :); have q202 := (fun (q10 : ShelfModel.Sample → Type v) (q11 : Rep q5.stage J q10) => have q200 := (fun (q13 : Reidx q5.stage)
        (q14 : (i : ShelfModel.Sample) → FMeasure (q10 (q13.run i))) (q15 : Rep q13.stage ν q14) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q5.run (q13.run i)))
        (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q5) q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type v) q12 _ J _ (fun i => q10 (q13.run i)) q17 (Rep.reidx q11 q13) :);
        have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q18 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type (max v u)) (GermKit.U.standard (Type (max v u))) _ q20 _ (fun i => q2 (q5.run (q13.run i)) × q10
        (q13.run i)) (@Transfer.Prog.models_empty q13.stage) q19 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q22 _ q23 _ (fun i => ℝ) q21 (@Transfer.tr_std q13.stage Type ℝ) :); have q25 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :); have q198 := (fun (q26 : Reidx q13.stage) (q27 : (i : ShelfModel.Sample) → q2 (q5.run (q13.run (q26.run i))) × q10 (q13.run (q26.run i)) → ℝ) (q28 : Rep q26.stage a q27) => have q107 := (fun
        (q54 : Obj.El I) (q55 : Reidx q26.stage) (q56 : (i : ShelfModel.Sample) → q2 (q5.run (q13.run (q26.run (q55.run i))))) (q57 : Rep q55.stage q54 q56) => let q72 := (opackOn q71 fun j => ieval a (ipair q54 j) :); have q82 := (fun
        (q58 : ShelfModel.Stage) => have q80 := (fun (q59 : ShelfModel.Sample → Type v) (q60 : Rep q58 J q59) => have q78 := (fun (q61 : Reidx q58) (q62 : (i : ShelfModel.Sample) → FMeasure (q59 (q61.run i))) (q63 : Rep q61.stage ν q62) =>
        have q64 := (Transfer.Prog.models_push _ (fun ρ => Type v) q12 _ J _ (fun i => q59 (q61.run i)) (@Transfer.Prog.models_empty q61.stage) (Rep.reidx q60 q61) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q22 _ q23 _
        (fun i => ℝ) q64 (@Transfer.tr_std q61.stage Type ℝ) :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q65 :); have q77 := (fun (q67 : Reidx q61.stage) (q68 : (i : ShelfModel.Sample) → q59 (q61.run
        (q67.run i)) → ℝ) (q69 : Rep q67.stage q72 q68) => have q73 := (Transfer.Prog.models_push _ (fun ρ => Type v) q12 _ J _ (fun i => q59 (q61.run (q67.run i))) (@Transfer.Prog.models_empty q67.stage) (Rep.reidx
        (Rep.reidx q60 q61) q67) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q16 _ ν _ (fun i => q62 (q67.run i)) q73 (Rep.reidx q63 q67) :); have q75 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ℝ) q70 _ q72 _ q68 q74 q69 :); have q76 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.1.2.eval ρ.2) _ q23 _ q75 (@Transfer.tr_std q67.stage Type ℝ) :); (Transfer.doneBase q67.stage _ q76 :) :);
        (Transfer.discharge _ _ q70 _ _ q66 q77 :) :); (Transfer.discharge _ _ q16 _ _ (@Transfer.Prog.rep_readType q58 _ _ _ _ (@Transfer.Prog.models_push q58 (PUnit.{1}) _ q12 _ J _ q59 (@Transfer.Prog.models_empty q58) q60)) q78 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q58 (Type (v + 1)) (Type v)) q80 :) :); have q83 := (Rep.reidx (Rep.reidx (Rep.reidx q11 q13) q26) q55 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type v) q12 _ J _
        (fun i => q10 (q13.run (q26.run (q55.run i)))) (@Transfer.Prog.models_empty q55.stage) q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q16 _ ν _ (fun i => q14 (q26.run (q55.run i))) q84 (Rep.reidx
        (Rep.reidx q15 q26) q55) :); have q103 := (fun (q86 : Obj.El J) (q87 : Reidx q55.stage) (q88 : (i : ShelfModel.Sample) → q10 (q13.run (q26.run (q55.run (q87.run i))))) (q89 : Rep q87.stage q86 q88) =>
        have q90 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q5.run (q13.run (q26.run (q55.run (q87.run i)))))) (@Transfer.Prog.models_empty q87.stage) (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q5) q13) q26) q55) q87) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type v) q12 _ J _ (fun i => q10 (q13.run (q26.run (q55.run (q87.run i))))) q90 (Rep.reidx q83 q87) :);
        have q92 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type (max u v)) (GermKit.U.standard (Type (max u v))) _ q20 _ (fun i => q2 (q5.run (q13.run (q26.run
        (q55.run (q87.run i))))) × q10 (q13.run (q26.run (q55.run (q87.run i))))) (@Transfer.Prog.models_empty q87.stage) q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q22 _ q23 _ (fun i => ℝ) q93
        (@Transfer.tr_std q87.stage Type ℝ) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q95 _ a _ (fun i => q27 (q55.run (q87.run i))) q94 (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a q27 q28 q55) q87) :);
        have q97 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q54 _ (fun i => q56 (q87.run i)) q91 (@Rep.reidx _ I _ q54 q56 q57 q87) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ q86 _ q88 q97 q89 :);
        have q99 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 I J q54 q86) _ q98 :); have q101 := (@Transfer.Prog.models_push q87.stage ((ρ : (_ : (_ : PUnit.{1}) × Type (max u v)) × Type) × (ρ.1.2 → ρ.2)) (fun ρ =>
        ρ.1.1.2) q20 q100 (ipair q54 q86) (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q13.run (q26.run (q55.run (q87.run i))))) × q10 (q13.run (q26.run (q55.run (q87.run i))))⟩, ℝ⟩, q27 (q55.run (q87.run i))⟩) (fun i => (q56
        (q87.run i), q88 i)) q96 q99 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q20 q23 a (ipair q54 q86)) _ q101 :) :); have q104 := (opackOn_rep _ _ (fun j => ieval a (ipair q54 j)) _ _ (fun i j => q27 (q55.run i)
        (q56 i, j)) q83 (@Transfer.tr_std q55.stage Type ℝ) q103 q71 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q70 _ q72 _ (fun i j => q27 (q55.run i) (q56 i, j)) q85 q104 :); (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q82) _ q105 :) :); have q108 := (opackOn_rep _ _ (fun i => heval ν fun j => ieval a (ipair i j)) _ _ (fun i i_1 => (q14 (q26.run i)).eval fun j => q27 i (i_1, j)) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q5) q13) q26) (@Transfer.tr_std q26.stage Type ℝ) q107 q42 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q5.run (q13.run (q26.run i)))) (@Transfer.Prog.models_empty q26.stage)
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q13) q26) :); have q110 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q8 _ μ _ (fun i => q6 (q13.run (q26.run i))) q109 (Rep.reidx (Rep.reidx q7 q13) q26) :);
        have q111 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q41 _ q43 _ (fun i i_1 => (q14 (q26.run i)).eval fun j => q27 i (i_1, j)) q110 q108 :); have q112 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q53) _ q111 :); have q187 := (fun (q136 : Obj.El J) (q137 : Reidx q26.stage) (q138 : (i : ShelfModel.Sample) → q10 (q13.run (q26.run (q137.run i)))) (q139 : Rep q137.stage q136 q138) =>
        let q152 := (opackOn q42 fun i => ieval a (ipair i q136) :); have q162 := (fun (q140 : ShelfModel.Stage) => have q160 := (fun (q141 : ShelfModel.Sample → Type u) (q142 : Rep q140 I q141) => have q158 := (fun (q143 : Reidx q140)
        (q144 : (i : ShelfModel.Sample) → FMeasure (q141 (q143.run i))) (q145 : Rep q143.stage μ q144) => have q146 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q141 (q143.run i))
        (@Transfer.Prog.models_empty q143.stage) (Rep.reidx q142 q143) :); have q147 := (Transfer.Prog.models_push _ (fun ρ => Type) q22 _ q23 _ (fun i => ℝ) q146 (@Transfer.tr_std q143.stage Type ℝ) :);
        have q148 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q147 :); have q157 := (fun (q149 : Reidx q143.stage) (q150 : (i : ShelfModel.Sample) → q141 (q143.run (q149.run i)) → ℝ) (q151 : Rep q149.stage q152 q150) =>
        have q153 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q141 (q143.run (q149.run i))) (@Transfer.Prog.models_empty q149.stage) (Rep.reidx (Rep.reidx q142 q143) q149) :);
        have q154 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q8 _ μ _ (fun i => q144 (q149.run i)) q153 (Rep.reidx q145 q149) :); have q155 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q41 _ q152 _ q150 q154 q151 :);
        have q156 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.1.2.eval ρ.2) _ q23 _ q155 (@Transfer.tr_std q149.stage Type ℝ) :); (Transfer.doneBase q149.stage _ q156 :) :); (Transfer.discharge _ _ q41 _ _ q148 q157 :) :);
        (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q140 _ _ _ _ (@Transfer.Prog.models_push q140 (PUnit.{1}) _ q4 _ I _ q141 (@Transfer.Prog.models_empty q140) q142)) q158 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q140 (Type (u + 1)) (Type u)) q160 :) :); have q163 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q13) q26) q137 :); have q168 := (Rep.reidx (Rep.reidx (Rep.reidx q11 q13) q26) q137 :); have q180 := (fun
        (q164 : Obj.El I) (q165 : Reidx q137.stage) (q166 : (i : ShelfModel.Sample) → q2 (q5.run (q13.run (q26.run (q137.run (q165.run i)))))) (q167 : Rep q165.stage q164 q166) => have q169 := (Transfer.Prog.models_push _ (fun ρ =>
        Type u) q4 _ I _ (fun i => q2 (q5.run (q13.run (q26.run (q137.run (q165.run i)))))) (@Transfer.Prog.models_empty q165.stage) (@Rep.reidx _ q4 _ I _ q163 q165) :); have q170 := (Transfer.Prog.models_push _ (fun ρ => Type v) q12 _ J _
        (fun i => q10 (q13.run (q26.run (q137.run (q165.run i))))) q169 (Rep.reidx q168 q165) :); have q171 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q170 :); have q172 := (Transfer.Prog.models_push _ (fun ρ => Type
        (max u v)) (GermKit.U.standard (Type (max u v))) _ q20 _ (fun i => q2 (q5.run (q13.run (q26.run (q137.run (q165.run i))))) × q10 (q13.run (q26.run (q137.run (q165.run i))))) (@Transfer.Prog.models_empty q165.stage) q171 :);
        have q173 := (Transfer.Prog.models_push _ (fun ρ => Type) q22 _ q23 _ (fun i => ℝ) q172 (@Transfer.tr_std q165.stage Type ℝ) :); have q174 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q95 _ a _ (fun i => q27 (q137.run
        (q165.run i))) q173 (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a q27 q28 q137) q165) :); have q175 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q164 _ q166 q170 q167 :); have q176 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2) J _ q136 _ (fun i => q138 (q165.run i)) q175 (Rep.reidx q139 q165) :); have q177 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 I J q164 q136) _ q176 :); have q178 := (@Transfer.Prog.models_push q165.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type (max u v)) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q20 q100 (ipair q164 q136) (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q13.run (q26.run (q137.run (q165.run i))))) × q10 (q13.run (q26.run (q137.run
        (q165.run i))))⟩, ℝ⟩, q27 (q137.run (q165.run i))⟩) (fun i => (q166 i, q138 (q165.run i))) q174 q177 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q20 q23 a (ipair q164 q136)) _ q178 :) :); have q181 := (opackOn_rep _ _
        (fun i => ieval a (ipair i q136)) _ _ (fun i i_1 => q27 (q137.run i) (i_1, q138 i)) q163 (@Transfer.tr_std q137.stage Type ℝ) q180 q42 :); have q182 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q5.run
        (q13.run (q26.run (q137.run i))))) (@Transfer.Prog.models_empty q137.stage) q163 :); have q183 := (Rep.reidx (Rep.reidx (Rep.reidx q7 q13) q26) q137 :); have q184 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q8 _ μ _
        (fun i => q6 (q13.run (q26.run (q137.run i)))) q182 q183 :); have q185 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q41 _ q152 _ (fun i i_1 => q27 (q137.run i) (i_1, q138 i)) q184 q181 :); (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q162) _ q185 :) :); have q188 := (opackOn_rep _ _ (fun j => heval μ fun i => ieval a (ipair i j)) _ _ (fun i j => (q6 (q13.run (q26.run i))).eval fun i_1 => q27 i (i_1, j)) (Rep.reidx (Rep.reidx q11 q13) q26)
        (@Transfer.tr_std q26.stage Type ℝ) q187 q71 :); have q189 := (Transfer.Prog.models_push _ (fun ρ => Type v) q12 _ J _ (fun i => q10 (q13.run (q26.run i))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx
        (Rep.reidx q11 q13) q26) :); have q190 := (Transfer.Prog.models_push _ (fun ρ => FMeasure ρ.2) q16 _ ν _ (fun i => q14 (q26.run i)) q189 (Rep.reidx q15 q26) :); have q191 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ℝ) q70 _ q125 _ (fun i j => (q6 (q13.run (q26.run i))).eval fun i_1 => q27 i (i_1, j)) q190 q188 :); have q192 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q135) _ q191 :); have q193 := (Transfer.tr_eq _ _
        (heval μ fun i => heval ν fun j => ieval a (ipair i j)) (heval ν fun j => heval μ fun i => ieval a (ipair i j)) _ _ q112 q192 :); have q196 := (fun (q194 : ShelfModel.Sample) => @q0 (q2 (q5.run (q13.run (q26.run q194)))) (q6
        (q13.run (q26.run q194))) (q10 (q13.run (q26.run q194))) (q14 (q26.run q194)) (q27 q194) :); (Transfer.doneBase q26.stage _ (Transfer.finish _ _ q193 q196) :) :); (Transfer.discharge _ _ (Arr q20 q23) _ _ q25 q198 :) :);
        (Transfer.discharge _ _ q16 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q12 _ J _ q10 (@Transfer.Prog.models_empty _) q11)) q200 :) :); (Transfer.dischargeFixed _ _ _ _ _ q9 q202 :) :);
        (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q203 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q205 :)
      exact Transfer.doneClose _ _ q207); rename_i qc1 qc0; clear I J heval_comm μ ν qc1 qc0 f hf a ha h; intro I μ J ν a); exact μ.eval_comm ν (fun i j => a (i,j))

end OAI.NumberTheory.RankCircuits.NSA
