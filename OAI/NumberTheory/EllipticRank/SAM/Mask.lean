-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.SAM.Rig

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}
variable {A I : NSA.Obj.{0}}
open IPred

namespace Mask
def cap (s t : IPred A) : IPred A := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → Prop)) × ((delta% (delta% ρ.1).2) → Prop)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → Prop) (fun ρ a =>
  (delta% (delta% ρ.1).2) a ∧ (delta% ρ.2) a) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → Prop)) (fun ρ => (delta% (delta% ρ.1).2) → Prop) (IPred A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
  (delta% ρ.2) → Prop) (IPred A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) s) t) (IPred A) (by
                                         (set_option backward.isDefEq.respectTransparency false in
                                          have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                            (GermKit.U.standard Type) _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q4
                                            (@Transfer.tr_std q1 Type Prop) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q23 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2
                                            (q7.run i) → Prop) (q9 : Rep q7.stage s q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q7.run i))
                                            (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q10
                                            (@Transfer.tr_std q7.stage Type Prop) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q22 := (fun (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → q2
                                            (q7.run (q13.run i)) → Prop) (q15 : Rep q13.stage t q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q7.run (q13.run i)))
                                            (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q7) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred A) _ s _ (fun i => q8 (q13.run i)) q16
                                            (Rep.reidx q9 q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred A) _ t _ q14 q17 q15 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                            (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q16 (@Transfer.tr_std q13.stage Type Prop) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :);
                                            have q21 := (@Transfer.Prog.fits q13.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ a => ρ.1.2 a ∧ ρ.2 a) (Transfer.Prog.push
                                            ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (IPred A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred A) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                            Type) (GermKit.U.standard Type) Transfer.Prog.empty A) s) t) (IPred A) (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run (q13.run i))⟩, q8 (q13.run i)⟩, q14 i⟩) q18 q20 :);
                                            (Transfer.doneBase q13.stage _ q21 :) :); (Transfer.discharge _ _ (IPred A) _ _ q12 q22 :) :); (Transfer.discharge _ _ (IPred A) _ _ q6 q23 :) :);
                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q24 :)
                                          exact Transfer.doneClose _ _ q26))
def cup (s t : IPred A) : IPred A := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → Prop)) × ((delta% (delta% ρ.1).2) → Prop)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → Prop) (fun ρ a =>
  (delta% (delta% ρ.1).2) a ∨ (delta% ρ.2) a) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → Prop)) (fun ρ => (delta% (delta% ρ.1).2) → Prop) (IPred A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
  (delta% ρ.2) → Prop) (IPred A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) s) t) (IPred A) (by
                                         (set_option backward.isDefEq.respectTransparency false in
                                          have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                            (GermKit.U.standard Type) _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q4
                                            (@Transfer.tr_std q1 Type Prop) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q23 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2
                                            (q7.run i) → Prop) (q9 : Rep q7.stage s q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q7.run i))
                                            (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q10
                                            (@Transfer.tr_std q7.stage Type Prop) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q22 := (fun (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → q2
                                            (q7.run (q13.run i)) → Prop) (q15 : Rep q13.stage t q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q7.run (q13.run i)))
                                            (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q7) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred A) _ s _ (fun i => q8 (q13.run i)) q16
                                            (Rep.reidx q9 q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred A) _ t _ q14 q17 q15 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                            (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q16 (@Transfer.tr_std q13.stage Type Prop) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :);
                                            have q21 := (@Transfer.Prog.fits q13.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ a => ρ.1.2 a ∨ ρ.2 a) (Transfer.Prog.push
                                            ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (IPred A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred A) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                            Type) (GermKit.U.standard Type) Transfer.Prog.empty A) s) t) (IPred A) (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run (q13.run i))⟩, q8 (q13.run i)⟩, q14 i⟩) q18 q20 :);
                                            (Transfer.doneBase q13.stage _ q21 :) :); (Transfer.discharge _ _ (IPred A) _ _ q12 q22 :) :); (Transfer.discharge _ _ (IPred A) _ _ q6 q23 :) :);
                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q24 :)
                                          exact Transfer.doneClose _ _ q26))
def inv (s : IPred A) : IPred A := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → Prop)) (fun ρ => (delta% (delta% ρ.1).2) → Prop) (fun ρ a => ¬(delta% ρ.2) a) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
  (delta% ρ.2) → Prop) (IPred A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) s) (IPred A) (by
                                       (set_option backward.isDefEq.respectTransparency false in
                                        have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                          (GermKit.U.standard Type) _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q4
                                          (@Transfer.tr_std q1 Type Prop) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q15 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → Prop)
                                          (q9 : Rep q7.stage s q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage)
                                          (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q10 (@Transfer.tr_std q7.stage Type Prop) :);
                                          have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred A) _ s _ q8 q10 q9 :);
                                          have q14 := (@Transfer.Prog.fits q7.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (fun ρ a => ¬ρ.2 a) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop)
                                          (IPred A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) s) (IPred A) (fun i => ⟨⟨PUnit.unit, q2 (q7.run i)⟩, q8 i⟩) q13 q12 :);
                                          (Transfer.doneBase q7.stage _ q14 :) :); (Transfer.discharge _ _ (IPred A) _ _ q6 q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q16 :)
                                        exact Transfer.doneClose _ _ q18))
def fiber (f : A ⟶ᵢ I) (i : I) : IPred A := Transfer.Prog.read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((delta% (delta% ρ.1).2) → (delta% ρ.2))) × (delta% (delta% ρ.1).2)) (fun ρ =>
  (delta% (delta% (delta% (delta% ρ.1).1).1).2) → Prop) (fun ρ a => (delta% (delta% ρ.1).2) a = (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((delta% (delta% ρ.1).2) → (delta% ρ.2))) (fun ρ =>
  (delta% (delta% ρ.1).2)) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => (delta% (delta% ρ.1).2) → (delta% ρ.2)) (Arr A I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
  (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) I) f) i) (IPred A) (by
                                                (set_option backward.isDefEq.respectTransparency false in
                                                 have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                   (GermKit.U.standard Type) _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q25 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 I q4) => have q7 := (Transfer.Prog.models_push _
                                                   (fun ρ => Type) (GermKit.U.standard Type) _ I _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q24 := (fun (q9 : Reidx q1)
                                                   (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → q4 (q9.run i)) (q11 : Rep q9.stage f q10) => have q22 := (fun (q12 : Reidx q9.stage) (q13 : (i : ShelfModel.Sample) → q4 (q9.run
                                                   (q12.run i))) (q14 : Rep q12.stage i q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q9.run (q12.run i)))
                                                   (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q9) q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q4 (q9.run
                                                   (q12.run i))) q15 (Rep.reidx (Rep.reidx q5 q9) q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr A I) _ f _ (fun i => q10 (q12.run i)) q16
                                                   (Rep.reidx q11 q12) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q13 q17 q14 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                   (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q15 (@Transfer.tr_std q12.stage Type Prop) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :);
                                                   have q21 := (@Transfer.Prog.fits q12.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.2) (fun ρ => ρ.1.1.1.2 → Prop) (fun ρ a => ρ.1.2 a = ρ.2)
                                                   (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr A I)
                                                   (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                   (GermKit.U.standard Type) Transfer.Prog.empty A) I) f) i) (IPred A) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q9.run (q12.run i))⟩, q4 (q9.run (q12.run i))⟩, q10 (q12.run i)⟩, q13 i⟩) q18 q20 :);
                                                   (Transfer.doneBase q12.stage _ q21 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q5 q9) q22 :) :); (Transfer.discharge _ _ (Arr A I) _ _ q8 q24 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                   (@Transfer.tr_std q1 (Type 1) Type) q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q27 :)
                                                 exact Transfer.doneClose _ _ q29))

scoped infixl:70 " ∩ₚ " => cap
scoped infixl:65 " ∪ₚ " => cup
scoped prefix:75 "¬ₚ" => inv

variable {s t : IPred A} {a : A}
@[simp] theorem mem_cap : a ∈ s ∩ₚ t ↔ a ∈ s ∧ a ∈ t := by (suffices q0 : ∀ {A : Type} {s t : A → Prop} {a : A}, (fun a => s a ∧ t a) a ↔ s a ∧ t a from (by
                                                               set_option backward.isDefEq.respectTransparency false in
                                                               let q5 := fixed Prop
                                                               have q45 := fun (q20 : ShelfModel.Stage) => have q43 := (fun (q21 : ShelfModel.Sample → Type) (q22 : Rep q20 A q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                 (GermKit.U.standard Type) _ A _ q21 (@Transfer.Prog.models_empty q20) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _
                                                                 (fun i => Prop) q23 (@Transfer.tr_std q20 Type Prop) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :); have q42 := (fun (q26 : Reidx q20)
                                                                 (q27 : (i : ShelfModel.Sample) → q21 (q26.run i) → Prop) (q28 : Rep q26.stage s q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                 (GermKit.U.standard Type) _ A _ (fun i => q21 (q26.run i)) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx q22 q26) :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                 Type) (GermKit.U.standard Type) _ q5 _ (fun i => Prop) q29 (@Transfer.tr_std q26.stage Type Prop) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                 ρ.1.2 → ρ.2) _ _ q30 :); have q41 := (fun (q32 : Reidx q26.stage) (q33 : (i : ShelfModel.Sample) → q21 (q26.run (q32.run i)) → Prop) (q34 : Rep q32.stage t q33) =>
                                                                 have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q21 (q26.run (q32.run i))) (@Transfer.Prog.models_empty q32.stage)
                                                                 (Rep.reidx (Rep.reidx q22 q26) q32) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred A) _ s _ (fun i => q27 (q32.run i)) q35 (Rep.reidx q28 q32) :);
                                                                 have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred A) _ t _ q33 q36 q34 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                 (GermKit.U.standard Type) _ q5 _ (fun i => Prop) q35 (@Transfer.tr_std q32.stage Type Prop) :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q38 :);
                                                                 have q40 := (@Transfer.Prog.fits q32.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ a => ρ.1.2 a ∧ ρ.2 a)
                                                                 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (IPred A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop)
                                                                 (IPred A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) s) t) (IPred A) (fun i => ⟨⟨⟨PUnit.unit, q21 (q26.run
                                                                 (q32.run i))⟩, q27 (q32.run i)⟩, q33 i⟩) q37 q39 :); (Transfer.doneBase q32.stage _ q40 :) :); (Transfer.discharge _ _ (IPred A) _ _ q31 q41 :) :); (Transfer.discharge _ _
                                                                 (IPred A) _ _ q25 q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 (Type 1) Type) q43 :)
                                                               have q77 := fun (q1 : ShelfModel.Stage) => have q75 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                 (GermKit.U.standard Type) _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i =>
                                                                 Prop) q4 (@Transfer.tr_std q1 Type Prop) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q74 := (fun (q8 : Reidx q1)
                                                                 (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → Prop) (q10 : Rep q8.stage s q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _
                                                                 (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _
                                                                 (fun i => Prop) q11 (@Transfer.tr_std q8.stage Type Prop) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q73 := (fun
                                                                 (q14 : Reidx q8.stage) (q15 : (i : ShelfModel.Sample) → q2 (q8.run (q14.run i)) → Prop) (q16 : Rep q14.stage t q15) => have q71 := (fun (q17 : Reidx q14.stage)
                                                                 (q18 : (i : ShelfModel.Sample) → q2 (q8.run (q14.run (q17.run i)))) (q19 : Rep q17.stage a q18) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                 (GermKit.U.standard Type) _ A _ (fun i => q2 (q8.run (q14.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q14) q17) :);
                                                                 have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred A) _ s _ (fun i => q9 (q14.run (q17.run i))) q46 (Rep.reidx (Rep.reidx q10 q14) q17) :);
                                                                 have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred A) _ t _ (fun i => q15 (q17.run i)) q47 (Rep.reidx q16 q17) :);
                                                                 have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q45) _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _
                                                                 (fun i => Prop) q46 (@Transfer.tr_std q17.stage Type Prop) :); have q51 := (@Transfer.Prog.models_push q17.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2)
                                                                 (Arr A q5) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                                 (GermKit.U.standard Type) Transfer.Prog.empty A) q5) (cap s t) (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q14.run (q17.run i)))⟩, Prop⟩) (fun i a => q9 (q14.run (q17.run i)) a ∧ q15
                                                                 (q17.run i) a) q50 q49 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ a _ q18 q51 q19 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                 (@ieval._proof_1 A q5 (cap s t) a) _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Prop) q5 _ (ieval (cap s t) a) _ (fun i => q9 (q14.run (q17.run i))
                                                                 (q18 i) ∧ q15 (q17.run i) (q18 i)) (@Transfer.Prog.models_empty q17.stage) q53 :); have q55 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q54 :);
                                                                 have q56 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr A q5) _ s _ (fun i => q9 (q14.run (q17.run i))) q50 (Rep.reidx (Rep.reidx q10 q14) q17) :);
                                                                 have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ a _ q18 q56 q19 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A q5 s a) _ q57 :);
                                                                 have q59 := (Transfer.Prog.models_push _ (fun ρ => Prop) q5 _ (ieval s a) _ (fun i => q9 (q14.run (q17.run i)) (q18 i)) (@Transfer.Prog.models_empty q17.stage) q58 :);
                                                                 have q60 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr A q5) _ t _ (fun i => q15
                                                                 (q17.run i)) q50 (Rep.reidx q16 q17) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ a _ q18 q61 q19 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                 (@ieval._proof_1 A q5 t a) _ q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Prop) q5 _ (ieval t a) _ (fun i => q15 (q17.run i) (q18 i))
                                                                 (@Transfer.Prog.models_empty q17.stage) q63 :); have q65 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q64 :); have q66 := (Transfer.tr_iff (a ∈ cap s t) _ _ _ q55
                                                                 (Transfer.tr_and (a ∈ s) (a ∈ t) _ _ q60 q65) :); have q69 := (fun (q67 : ShelfModel.Sample) => @q0 (q2 (q8.run (q14.run (q17.run q67)))) (q9 (q14.run (q17.run q67))) (q15
                                                                 (q17.run q67)) (q18 q67) :); (Transfer.doneBase q17.stage _ (Transfer.finish _ _ q66 q69) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q8) q14) q71 :) :);
                                                                 (Transfer.discharge _ _ (IPred A) _ _ q13 q73 :) :); (Transfer.discharge _ _ (IPred A) _ _ q7 q74 :) :);
                                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q75 :)
                                                               exact Transfer.doneClose _ _ q77); clear A s t a mem_cap; intro A s t a); rfl
@[simp] theorem mem_cup : a ∈ s ∪ₚ t ↔ a ∈ s ∨ a ∈ t := by (suffices q0 : ∀ {A : Type} {s t : A → Prop} {a : A}, (fun a => s a ∨ t a) a ↔ s a ∨ t a from (by
                                                               set_option backward.isDefEq.respectTransparency false in
                                                               let q5 := fixed Prop
                                                               have q45 := fun (q20 : ShelfModel.Stage) => have q43 := (fun (q21 : ShelfModel.Sample → Type) (q22 : Rep q20 A q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                 (GermKit.U.standard Type) _ A _ q21 (@Transfer.Prog.models_empty q20) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _
                                                                 (fun i => Prop) q23 (@Transfer.tr_std q20 Type Prop) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :); have q42 := (fun (q26 : Reidx q20)
                                                                 (q27 : (i : ShelfModel.Sample) → q21 (q26.run i) → Prop) (q28 : Rep q26.stage s q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                 (GermKit.U.standard Type) _ A _ (fun i => q21 (q26.run i)) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx q22 q26) :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                 Type) (GermKit.U.standard Type) _ q5 _ (fun i => Prop) q29 (@Transfer.tr_std q26.stage Type Prop) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                 ρ.1.2 → ρ.2) _ _ q30 :); have q41 := (fun (q32 : Reidx q26.stage) (q33 : (i : ShelfModel.Sample) → q21 (q26.run (q32.run i)) → Prop) (q34 : Rep q32.stage t q33) =>
                                                                 have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q21 (q26.run (q32.run i))) (@Transfer.Prog.models_empty q32.stage)
                                                                 (Rep.reidx (Rep.reidx q22 q26) q32) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred A) _ s _ (fun i => q27 (q32.run i)) q35 (Rep.reidx q28 q32) :);
                                                                 have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred A) _ t _ q33 q36 q34 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                 (GermKit.U.standard Type) _ q5 _ (fun i => Prop) q35 (@Transfer.tr_std q32.stage Type Prop) :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q38 :);
                                                                 have q40 := (@Transfer.Prog.fits q32.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ a => ρ.1.2 a ∨ ρ.2 a)
                                                                 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (IPred A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop)
                                                                 (IPred A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) s) t) (IPred A) (fun i => ⟨⟨⟨PUnit.unit, q21 (q26.run
                                                                 (q32.run i))⟩, q27 (q32.run i)⟩, q33 i⟩) q37 q39 :); (Transfer.doneBase q32.stage _ q40 :) :); (Transfer.discharge _ _ (IPred A) _ _ q31 q41 :) :); (Transfer.discharge _ _
                                                                 (IPred A) _ _ q25 q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 (Type 1) Type) q43 :)
                                                               have q77 := fun (q1 : ShelfModel.Stage) => have q75 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                 (GermKit.U.standard Type) _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i =>
                                                                 Prop) q4 (@Transfer.tr_std q1 Type Prop) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q74 := (fun (q8 : Reidx q1)
                                                                 (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → Prop) (q10 : Rep q8.stage s q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _
                                                                 (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _
                                                                 (fun i => Prop) q11 (@Transfer.tr_std q8.stage Type Prop) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q73 := (fun
                                                                 (q14 : Reidx q8.stage) (q15 : (i : ShelfModel.Sample) → q2 (q8.run (q14.run i)) → Prop) (q16 : Rep q14.stage t q15) => have q71 := (fun (q17 : Reidx q14.stage)
                                                                 (q18 : (i : ShelfModel.Sample) → q2 (q8.run (q14.run (q17.run i)))) (q19 : Rep q17.stage a q18) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                 (GermKit.U.standard Type) _ A _ (fun i => q2 (q8.run (q14.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q14) q17) :);
                                                                 have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred A) _ s _ (fun i => q9 (q14.run (q17.run i))) q46 (Rep.reidx (Rep.reidx q10 q14) q17) :);
                                                                 have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred A) _ t _ (fun i => q15 (q17.run i)) q47 (Rep.reidx q16 q17) :);
                                                                 have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q45) _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _
                                                                 (fun i => Prop) q46 (@Transfer.tr_std q17.stage Type Prop) :); have q51 := (@Transfer.Prog.models_push q17.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2)
                                                                 (Arr A q5) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                                 (GermKit.U.standard Type) Transfer.Prog.empty A) q5) (cup s t) (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q14.run (q17.run i)))⟩, Prop⟩) (fun i a => q9 (q14.run (q17.run i)) a ∨ q15
                                                                 (q17.run i) a) q50 q49 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ a _ q18 q51 q19 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                 (@ieval._proof_1 A q5 (cup s t) a) _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Prop) q5 _ (ieval (cup s t) a) _ (fun i => q9 (q14.run (q17.run i))
                                                                 (q18 i) ∨ q15 (q17.run i) (q18 i)) (@Transfer.Prog.models_empty q17.stage) q53 :); have q55 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q54 :);
                                                                 have q56 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr A q5) _ s _ (fun i => q9 (q14.run (q17.run i))) q50 (Rep.reidx (Rep.reidx q10 q14) q17) :);
                                                                 have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ a _ q18 q56 q19 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A q5 s a) _ q57 :);
                                                                 have q59 := (Transfer.Prog.models_push _ (fun ρ => Prop) q5 _ (ieval s a) _ (fun i => q9 (q14.run (q17.run i)) (q18 i)) (@Transfer.Prog.models_empty q17.stage) q58 :);
                                                                 have q60 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr A q5) _ t _ (fun i => q15
                                                                 (q17.run i)) q50 (Rep.reidx q16 q17) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ a _ q18 q61 q19 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                 (@ieval._proof_1 A q5 t a) _ q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Prop) q5 _ (ieval t a) _ (fun i => q15 (q17.run i) (q18 i))
                                                                 (@Transfer.Prog.models_empty q17.stage) q63 :); have q65 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q64 :); have q66 := (Transfer.tr_iff (a ∈ cup s t) _ _ _ q55
                                                                 (Transfer.tr_or (a ∈ s) (a ∈ t) _ _ q60 q65) :); have q69 := (fun (q67 : ShelfModel.Sample) => @q0 (q2 (q8.run (q14.run (q17.run q67)))) (q9 (q14.run (q17.run q67))) (q15
                                                                 (q17.run q67)) (q18 q67) :); (Transfer.doneBase q17.stage _ (Transfer.finish _ _ q66 q69) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q8) q14) q71 :) :);
                                                                 (Transfer.discharge _ _ (IPred A) _ _ q13 q73 :) :); (Transfer.discharge _ _ (IPred A) _ _ q7 q74 :) :);
                                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q75 :)
                                                               exact Transfer.doneClose _ _ q77); clear A s t a mem_cup; intro A s t a); rfl
@[simp] theorem mem_inv : a ∈ ¬ₚs ↔ a ∉ s := by (suffices q0 : ∀ {A : Type} {s : A → Prop} {a : A}, (fun a => ¬s a) a ↔ ¬s a from (by
                                                    set_option backward.isDefEq.respectTransparency false in
                                                    have q30 := fun (q13 : ShelfModel.Stage) => have q28 := (fun (q14 : ShelfModel.Sample → Type) (q15 : Rep q13 A q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                      (GermKit.U.standard Type) _ A _ q14 (@Transfer.Prog.models_empty q13) q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _
                                                      (fun i => Prop) q16 (@Transfer.tr_std q13 Type Prop) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q17 :); have q27 := (fun (q19 : Reidx q13)
                                                      (q20 : (i : ShelfModel.Sample) → q14 (q19.run i) → Prop) (q21 : Rep q19.stage s q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i =>
                                                      q14 (q19.run i)) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx q15 q19) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _
                                                      (fun i => Prop) q22 (@Transfer.tr_std q19.stage Type Prop) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _
                                                      (fun ρ => ρ.2 → Prop) (IPred A) _ s _ q20 q22 q21 :); have q26 := (@Transfer.Prog.fits q19.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (fun ρ a => ¬ρ.2 a)
                                                      (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) s) (IPred A)
                                                      (fun i => ⟨⟨PUnit.unit, q14 (q19.run i)⟩, q20 i⟩) q25 q24 :); (Transfer.doneBase q19.stage _ q26 :) :); (Transfer.discharge _ _ (IPred A) _ _ q18 q27 :) :);
                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 (Type 1) Type) q28 :)
                                                    have q54 := fun (q1 : ShelfModel.Stage) => have q52 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                      (GermKit.U.standard Type) _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i =>
                                                      Prop) q4 (@Transfer.tr_std q1 Type Prop) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q51 := (fun (q7 : Reidx q1)
                                                      (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → Prop) (q9 : Rep q7.stage s q8) => have q49 := (fun (q10 : Reidx q7.stage) (q11 : (i : ShelfModel.Sample) → q2 (q7.run (q10.run i)))
                                                      (q12 : Rep q10.stage a q11) => have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q30) _ (@Transfer.Prog.models_push _ _ _ _ _ s _ _ (@Transfer.Prog.models_push _
                                                      (PUnit.{1}) _ _ _ A _ _ (@Transfer.Prog.models_empty q10.stage) (@Rep.reidx _ _ _ A _ (Rep.reidx q3 q7) q10)) (@Rep.reidx _ _ _ s q8 q9 q10)) :); have q32 := (Transfer.Prog.models_push _
                                                      (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q7.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q7) q10) :);
                                                      have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q32 (@Transfer.tr_std q10.stage Type Prop) :);
                                                      have q34 := (@Transfer.Prog.models_push q10.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr A (fixed Prop)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
                                                      Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) (fixed Prop)) (inv s) (fun i => ⟨⟨PUnit.unit, q2 (q7.run
                                                      (q10.run i))⟩, Prop⟩) (fun i a => ¬q8 (q10.run i) a) q33 q31 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ a _ q11 q34 q12 :);
                                                      have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A (fixed Prop) (inv s) a) _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval
                                                      (inv s) a) _ (fun i => ¬q8 (q10.run i) (q11 i)) (@Transfer.Prog.models_empty q10.stage) q36 :); have q38 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q37 :);
                                                      have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr A (fixed Prop)) _ s _ (fun i => q8 (q10.run i)) q33 (Rep.reidx q9 q10) :); have q40 := (Transfer.Prog.models_push _
                                                      (fun ρ => ρ.1.1.2) A _ a _ q11 q39 q12 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A (fixed Prop) s a) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ =>
                                                      Prop) (fixed Prop) _ (ieval s a) _ (fun i => q8 (q10.run i) (q11 i)) (@Transfer.Prog.models_empty q10.stage) q41 :); have q43 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q42 :);
                                                      have q44 := (Transfer.tr_iff (a ∈ inv s) _ _ _ q38 (Transfer.tr_not (a ∈ s) _ q43) :); have q47 := (fun (q45 : ShelfModel.Sample) => @q0 (q2 (q7.run (q10.run q45))) (q8 (q10.run q45))
                                                      (q11 q45) :); (Transfer.doneBase q10.stage _ (Transfer.finish _ _ q44 q47) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q7) q49 :) :); (Transfer.discharge _ _
                                                      (IPred A) _ _ q6 q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q52 :)
                                                    exact Transfer.doneClose _ _ q54); clear A s a mem_inv; intro A s a); rfl
@[simp] theorem mem_fiber {f : A ⟶ᵢ I} {i : I} : a ∈ fiber f i ↔ f a = i := by (suffices q0 : ∀ {A I : Type} {f : A → I} {i : I} {a : A}, (fun a => f a = i) a ↔ f a = i from (by
                                                                                   set_option backward.isDefEq.respectTransparency false in
                                                                                   have q46 := fun (q18 : ShelfModel.Stage) => have q44 := (fun (q19 : ShelfModel.Sample → Type) (q20 : Rep q18 A q19) =>
                                                                                     have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ q19 (@Transfer.Prog.models_empty q18) q20 :); have q42 := (fun
                                                                                     (q21 : ShelfModel.Sample → Type) (q22 : Rep q18 I q21) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                                     (GermKit.U.standard Type) _ I _ q21 q23 q22 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :); have q41 := (fun
                                                                                     (q26 : Reidx q18) (q27 : (i : ShelfModel.Sample) → q19 (q26.run i) → q21 (q26.run i)) (q28 : Rep q26.stage f q27) => have q39 := (fun
                                                                                     (q29 : Reidx q26.stage) (q30 : (i : ShelfModel.Sample) → q21 (q26.run (q29.run i))) (q31 : Rep q29.stage i q30) => have q32 := (Transfer.Prog.models_push _
                                                                                     (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q19 (q26.run (q29.run i))) (@Transfer.Prog.models_empty q29.stage) (Rep.reidx
                                                                                     (Rep.reidx q20 q26) q29) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q21 (q26.run
                                                                                     (q29.run i))) q32 (Rep.reidx (Rep.reidx q22 q26) q29) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr A I) _ f _ (fun i => q27
                                                                                     (q29.run i)) q33 (Rep.reidx q28 q29) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q30 q34 q31 :);
                                                                                     have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q32
                                                                                     (@Transfer.tr_std q29.stage Type Prop) :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q36 :);
                                                                                     have q38 := (@Transfer.Prog.fits q29.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.2) (fun ρ => ρ.1.1.1.2 → Prop)
                                                                                     (fun ρ a => ρ.1.2 a = ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.2) I (Transfer.Prog.push
                                                                                     ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr A I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                                                                                     (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) I) f) i) (IPred A) (fun i =>
                                                                                     ⟨⟨⟨⟨PUnit.unit, q19 (q26.run (q29.run i))⟩, q21 (q26.run (q29.run i))⟩, q27 (q29.run i)⟩, q30 i⟩) q35 q37 :); (Transfer.doneBase q29.stage _ q38 :) :);
                                                                                     (Transfer.discharge _ _ _ _ _ (Rep.reidx q22 q26) q39 :) :); (Transfer.discharge _ _ (Arr A I) _ _ q25 q41 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                                     (@Transfer.tr_std q18 (Type 1) Type) q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 (Type 1) Type) q44 :)
                                                                                   have q74 := fun (q1 : ShelfModel.Stage) => have q72 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q6 := (Transfer.Prog.models_push _
                                                                                     (fun ρ => Type) (GermKit.U.standard Type) _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q70 := (fun (q4 : ShelfModel.Sample → Type)
                                                                                     (q5 : Rep q1 I q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q4 q6 q5 :);
                                                                                     have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q69 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2
                                                                                     (q9.run i) → q4 (q9.run i)) (q11 : Rep q9.stage f q10) => have q67 := (fun (q12 : Reidx q9.stage) (q13 : (i : ShelfModel.Sample) → q4 (q9.run (q12.run i)))
                                                                                     (q14 : Rep q12.stage i q13) => have q65 := (fun (q15 : Reidx q12.stage) (q16 : (i : ShelfModel.Sample) → q2 (q9.run (q12.run (q15.run i))))
                                                                                     (q17 : Rep q15.stage a q16) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q9.run (q12.run
                                                                                     (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q12) q15) :); have q48 := (Transfer.Prog.models_push _
                                                                                     (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q4 (q9.run (q12.run (q15.run i)))) q47 (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q12) q15) :);
                                                                                     have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr A I) _ f _ (fun i => q10 (q12.run (q15.run i))) q48 (Rep.reidx
                                                                                     (Rep.reidx q11 q12) q15) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ (fun i => q13 (q15.run i)) q49 (Rep.reidx q14 q15) :);
                                                                                     have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q46) _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                                     (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q47 (@Transfer.tr_std q15.stage Type Prop) :); have q53 := (@Transfer.Prog.models_push q15.stage
                                                                                     ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr A (fixed Prop)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                                                                                     (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) (fixed Prop)) (fiber f i)
                                                                                     (fun i => ⟨⟨PUnit.unit, q2 (q9.run (q12.run (q15.run i)))⟩, Prop⟩) (fun i a => q10 (q12.run (q15.run i)) a = q13 (q15.run i)) q52 q51 :);
                                                                                     have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ a _ q16 q53 q17 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A
                                                                                     (fixed Prop) (fiber f i) a) _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval (fiber f i) a) _ (fun i => q10
                                                                                     (q12.run (q15.run i)) (q16 i) = q13 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) q55 :); have q57 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                                                     ρ.2) _ _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ a _ q16 q49 q17 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                     (@ieval._proof_1 A I f a) _ q58 :); have q60 := (Transfer.tr_eq _ _ (ieval f a) _ _ _ q59 (Rep.reidx q14 q15) :); have q63 := (fun
                                                                                     (q61 : ShelfModel.Sample) => @q0 (q2 (q9.run (q12.run (q15.run q61)))) (q4 (q9.run (q12.run (q15.run q61)))) (q10 (q12.run (q15.run q61))) (q13
                                                                                     (q15.run q61)) (q16 q61) :); have q64 := (Transfer.finish _ _ (Transfer.tr_iff (a ∈ fiber f i) _ _ _ q57 q60) q63 :);
                                                                                     (Transfer.doneBase q15.stage _ q64 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q9) q12) q65 :) :); (Transfer.discharge _ _ _ _ _
                                                                                     (Rep.reidx q5 q9) q67 :) :); (Transfer.discharge _ _ (Arr A I) _ _ q8 q69 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
                                                                                     (Type 1) Type) q70 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q72 :)
                                                                                   exact Transfer.doneClose _ _ q74); clear A I a mem_fiber f i; intro A I f i a); rfl

def someOf (f : I ⟶ᵢ IPred A) (s : IPred I) : IPred A :=
  Transfer.Prog.read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((delta% ρ.2) → Prop)) × ((delta% (delta% ρ.1).2) → (delta% (delta% (delta% ρ.1).1).2) → Prop)) (fun ρ => (delta% (delta% (delta% (delta% ρ.1).1).1).2) → Prop)
    (fun ρ a => ∃ i, (delta% (delta% ρ.1).2) i ∧ (delta% ρ.2) i a) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((delta% ρ.2) → Prop)) (fun ρ => (delta% (delta% ρ.1).2) → (delta% (delta% (delta% ρ.1).1).2) → Prop) (Arr I
    (IPred A)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => (delta% ρ.2) → Prop) (IPred I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ =>
    Type) (GermKit.U.standard Type) Transfer.Prog.empty A) I) s) f) (IPred A) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q35 := fun (q1 : ShelfModel.Stage) => have q33 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q31 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 I q4) => have q6 := (Transfer.Prog.models_push _
         (fun ρ => Type) (GermKit.U.standard Type) _ I _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q6
         (@Transfer.tr_std q1 Type Prop) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q30 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q4 (q9.run i) → Prop) (q11 : Rep q9.stage s q10) =>
         have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q4 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ A _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i =>
         Prop) q13 (@Transfer.tr_std q9.stage Type Prop) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (IPred A) _
         (fun i => q2 (q9.run i) → Prop) q12 q15 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :); have q28 := (fun (q18 : Reidx q9.stage) (q19 : (i : ShelfModel.Sample) → q4 (q9.run (q18.run i)) → q2 (q9.run
         (q18.run i)) → Prop) (q20 : Rep q18.stage f q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q9.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx
         (Rep.reidx q3 q9) q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q4 (q9.run (q18.run i))) q21 (Rep.reidx (Rep.reidx q5 q9) q18) :);
         have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ s _ (fun i => q10 (q18.run i)) q22 (Rep.reidx q11 q18) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 → Prop) (Arr I
         (IPred A)) _ f _ q19 q23 q20 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q21 (@Transfer.tr_std q18.stage Type Prop) :);
         have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q25 :); have q27 := (@Transfer.Prog.fits q18.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → ρ.1.1.2 → Prop)) (fun ρ =>
         ρ.1.1.1.2 → Prop) (fun ρ a => ∃ i, ρ.1.2 i ∧ ρ.2 i a) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → ρ.1.1.2 → Prop) (Arr I (IPred A)) (Transfer.Prog.push
         ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
         (GermKit.U.standard Type) Transfer.Prog.empty A) I) s) f) (IPred A) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q9.run (q18.run i))⟩, q4 (q9.run (q18.run i))⟩, q10 (q18.run i)⟩, q19 i⟩) q24 q26 :); (Transfer.doneBase q18.stage _ q27 :) :);
         (Transfer.discharge _ _ (Arr I (IPred A)) _ _ q17 q28 :) :); (Transfer.discharge _ _ (IPred I) _ _ q8 q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q31 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q33 :)
       exact Transfer.doneClose _ _ q35))
@[simp] theorem mem_someOf {f : I ⟶ᵢ IPred A} {s : IPred I} :
    a ∈ someOf f s ↔ ∃ i, i ∈ s ∧ a ∈ f i := by (suffices q0 : ∀ {A I : Type} {s : I → Prop} {f : I → A → Prop} {a : A}, (fun a => ∃ i, s i ∧ f i a) a ↔ ∃ i, s i ∧ f i a from (by
                                                    set_option backward.isDefEq.respectTransparency false in
                                                    let q7 := fixed Prop
                                                    let q22 := Arr I (IPred A)
                                                    have q59 := fun (q26 : ShelfModel.Stage) => have q57 := (fun (q27 : ShelfModel.Sample → Type) (q28 : Rep q26 A q27) => have q55 := (fun (q29 : ShelfModel.Sample → Type)
                                                      (q30 : Rep q26 I q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q29 (@Transfer.Prog.models_empty q26) q30 :);
                                                      have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => Prop) q31 (@Transfer.tr_std q26 Type Prop) :);
                                                      have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q32 :); have q54 := (fun (q34 : Reidx q26) (q35 : (i : ShelfModel.Sample) → q29 (q34.run i) → Prop)
                                                      (q36 : Rep q34.stage s q35) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q29 (q34.run i)) (@Transfer.Prog.models_empty q34.stage)
                                                      (Rep.reidx q30 q34) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q27 (q34.run i)) (@Transfer.Prog.models_empty q34.stage)
                                                      (Rep.reidx q28 q34) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => Prop) q38 (@Transfer.tr_std q34.stage Type Prop) :);
                                                      have q40 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (IPred A) _ (fun i =>
                                                      q27 (q34.run i) → Prop) q37 q40 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q41 :); have q53 := (fun (q43 : Reidx q34.stage)
                                                      (q44 : (i : ShelfModel.Sample) → q29 (q34.run (q43.run i)) → q27 (q34.run (q43.run i)) → Prop) (q45 : Rep q43.stage f q44) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                      (GermKit.U.standard Type) _ A _ (fun i => q27 (q34.run (q43.run i))) (@Transfer.Prog.models_empty q43.stage) (Rep.reidx (Rep.reidx q28 q34) q43) :);
                                                      have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q29 (q34.run (q43.run i))) q46 (Rep.reidx (Rep.reidx q30 q34) q43) :);
                                                      have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ s _ (fun i => q35 (q43.run i)) q47 (Rep.reidx q36 q43) :); have q49 := (Transfer.Prog.models_push _ (fun ρ =>
                                                      ρ.1.2 → ρ.1.1.2 → Prop) q22 _ f _ q44 q48 q45 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => Prop) q46
                                                      (@Transfer.tr_std q43.stage Type Prop) :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q50 :); have q52 := (@Transfer.Prog.fits q43.stage
                                                      ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → ρ.1.1.2 → Prop)) (fun ρ => ρ.1.1.1.2 → Prop) (fun ρ a => ∃ i, ρ.1.2 i ∧ ρ.2 i a) (Transfer.Prog.push
                                                      ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → ρ.1.1.2 → Prop) q22 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → Prop) (IPred I)
                                                      (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                      (GermKit.U.standard Type) Transfer.Prog.empty A) I) s) f) (IPred A) (fun i => ⟨⟨⟨⟨PUnit.unit, q27 (q34.run (q43.run i))⟩, q29 (q34.run (q43.run i))⟩, q35
                                                      (q43.run i)⟩, q44 i⟩) q49 q51 :); (Transfer.doneBase q43.stage _ q52 :) :); (Transfer.discharge _ _ q22 _ _ q42 q53 :) :); (Transfer.discharge _ _ (IPred I) _ _ q33 q54 :) :);
                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 (Type 1) Type) q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 (Type 1) Type) q57 :)
                                                    have q112 := fun (q1 : ShelfModel.Stage) => have q110 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q108 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 I q4) =>
                                                      have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                      (GermKit.U.standard Type) _ q7 _ (fun i => Prop) q6 (@Transfer.tr_std q1 Type Prop) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q107 := (fun
                                                      (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → q4 (q10.run i) → Prop) (q12 : Rep q10.stage s q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                      (GermKit.U.standard Type) _ I _ (fun i => q4 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q5 q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                      (GermKit.U.standard Type) _ A _ (fun i => q2 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                      (GermKit.U.standard Type) _ q7 _ (fun i => Prop) q14 (@Transfer.tr_std q10.stage Type Prop) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :);
                                                      have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (IPred A) _ (fun i => q2 (q10.run i) → Prop) q13 q16 :); have q18 := (Transfer.Prog.rep_readType _
                                                      (fun ρ => ρ.1.2 → ρ.2) _ _ q17 :); have q106 := (fun (q19 : Reidx q10.stage) (q20 : (i : ShelfModel.Sample) → q4 (q10.run (q19.run i)) → q2 (q10.run (q19.run i)) → Prop)
                                                      (q21 : Rep q19.stage f q20) => have q104 := (fun (q23 : Reidx q19.stage) (q24 : (i : ShelfModel.Sample) → q2 (q10.run (q19.run (q23.run i)))) (q25 : Rep q23.stage a q24) =>
                                                      have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q10.run (q19.run (q23.run i)))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx
                                                      (Rep.reidx (Rep.reidx q3 q10) q19) q23) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q4 (q10.run (q19.run (q23.run i)))) q60
                                                      (Rep.reidx (Rep.reidx (Rep.reidx q5 q10) q19) q23) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ s _ (fun i => q11 (q19.run (q23.run i))) q61 (Rep.reidx
                                                      (Rep.reidx q12 q19) q23) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.2 → Prop) q22 _ f _ (fun i => q20 (q23.run i)) q62 (@Rep.reidx _ q22 _ f q20 q21 q23) :);
                                                      have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q59) _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i =>
                                                      Prop) q60 (@Transfer.tr_std q23.stage Type Prop) :); have q66 := (@Transfer.Prog.models_push q23.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr A q7)
                                                      (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) q7)
                                                      (someOf f s) (fun i => ⟨⟨PUnit.unit, q2 (q10.run (q19.run (q23.run i)))⟩, Prop⟩) (fun i a => ∃ i_1, q11 (q19.run (q23.run i)) i_1 ∧ q20 (q23.run i) i_1 a) q65 q64 :);
                                                      have q67 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ a _ q24 q66 q25 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A q7 (someOf f s) a) _ q67 :);
                                                      have q69 := (Transfer.Prog.models_push _ (fun ρ => Prop) q7 _ (ieval (someOf f s) a) _ (fun i => ∃ i_1, q11 (q19.run (q23.run i)) i_1 ∧ q20 (q23.run i) i_1 (q24 i))
                                                      (@Transfer.Prog.models_empty q23.stage) q68 :); have q70 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q69 :); have q98 := (fun (q71 : NSA.Obj.El I) (q72 : Reidx q23.stage)
                                                      (q73 : (i : ShelfModel.Sample) → q4 (q10.run (q19.run (q23.run (q72.run i))))) (q74 : Rep q72.stage q71 q73) => have q75 := (Rep.reidx (Rep.reidx (Rep.reidx
                                                      (Rep.reidx q5 q10) q19) q23) q72 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q4 (q10.run (q19.run (q23.run (q72.run i)))))
                                                      (@Transfer.Prog.models_empty q72.stage) q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => Prop) q76
                                                      (@Transfer.tr_std q72.stage Type Prop) :); have q78 := (Rep.reidx (Rep.reidx (Rep.reidx q12 q19) q23) q72 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
                                                      (Arr I q7) _ s _ (fun i => q11 (q19.run (q23.run (q72.run i)))) q77 q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q71 _ q73 q79 q74 :);
                                                      have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q7 s q71) _ q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Prop) q7 _ (ieval s q71) _ (fun i => q11 (q19.run
                                                      (q23.run (q72.run i))) (q73 i)) (@Transfer.Prog.models_empty q72.stage) q81 :); have q83 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q82 :); have q84 := (Rep.reidx (Rep.reidx
                                                      (Rep.reidx (Rep.reidx q3 q10) q19) q23) q72 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q10.run (q19.run (q23.run
                                                      (q72.run i))))) (@Transfer.Prog.models_empty q72.stage) q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => Prop) q85
                                                      (@Transfer.tr_std q72.stage Type Prop) :); have q87 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                      (GermKit.U.standard Type) _ (IPred A) _ (fun i => q2 (q10.run (q19.run (q23.run (q72.run i)))) → Prop) q76 q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ =>
                                                      ρ.1.2 → ρ.2) q22 _ f _ (fun i => q20 (q23.run (q72.run i))) q88 (@Rep.reidx _ q22 _ f _ (@Rep.reidx _ q22 _ f q20 q21 q23) q72) :); have q90 := (Transfer.Prog.models_push _ (fun ρ =>
                                                      ρ.1.1.2) I _ q71 _ q73 q89 q74 :); have q91 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (IPred A) f q71) _ q90 :); have q92 := (@Transfer.Prog.models_push q72.stage
                                                      ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr A q7) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                                      (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) q7) (ieval f q71) (fun i => ⟨⟨PUnit.unit, q2 (q10.run (q19.run (q23.run
                                                      (q72.run i))))⟩, Prop⟩) (fun i => q20 (q23.run (q72.run i)) (q73 i)) q86 q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ a _ (fun i => q24 (q72.run i)) q92
                                                      (Rep.reidx q25 q72) :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A q7 (ieval f q71) a) _ q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Prop) q7 _
                                                      (ieval (ieval f q71) a) _ (fun i => q20 (q23.run (q72.run i)) (q73 i) (q24 (q72.run i))) (@Transfer.Prog.models_empty q72.stage) q94 :); have q96 := (Transfer.Prog.tr_readProp _
                                                      (fun ρ => ρ.2) _ _ q95 :); (Transfer.tr_and (q71 ∈ s) (a ∈ ieval f q71) _ _ q83 q96 :) :); have q99 := (@Transfer.tr_ex q23.stage I (fun i => q4 (q10.run (q19.run (q23.run i))))
                                                      (fun i => i ∈ s ∧ a ∈ ieval f i) (fun i i_1 => q11 (q19.run (q23.run i)) i_1 ∧ q20 (q23.run i) i_1 (q24 i)) (Rep.reidx (Rep.reidx (Rep.reidx q5 q10) q19) q23) q98 :); have q102 := (fun
                                                      (q100 : ShelfModel.Sample) => @q0 (q2 (q10.run (q19.run (q23.run q100)))) (q4 (q10.run (q19.run (q23.run q100)))) (q11 (q19.run (q23.run q100))) (q20 (q23.run q100)) (q24 q100) :);
                                                      have q103 := (Transfer.finish _ _ (Transfer.tr_iff (a ∈ someOf f s) _ _ _ q70 q99) q102 :); (Transfer.doneBase q23.stage _ q103 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx
                                                      (Rep.reidx q3 q10) q19) q104 :) :); (Transfer.discharge _ _ q22 _ _ q18 q106 :) :); (Transfer.discharge _ _ (IPred I) _ _ q9 q107 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                      (@Transfer.tr_std q1 (Type 1) Type) q108 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q110 :)
                                                    exact Transfer.doneClose _ _ q112); clear A I a mem_someOf f s; intro A I s f a); rfl

end Mask
open Mask

namespace Screen

variable (s : Screen A V)
variable {p q : IPred A}

theorem mono (h : ∀ a, a ∈ p → a ∈ q) : s.atSet p ≤ s.atSet q :=
  inf_eq_left.mp (s.cap (t:=p) (fun a => (and_iff_left_of_imp (h a)).symm)).symm

theorem all (h : ∀ a, a ∈ p) : s.atSet p = ⊤ :=
  top_unique ((le_of_eq s.full.symm).trans (s.mono fun a _ => h a))

theorem none (h : ∀ a, a ∉ p) : s.atSet p = ⊥ :=
  bot_unique ((s.mono fun a hp => (h a hp).elim).trans (le_of_eq s.empty))

/-- Small covers suffice for subobject inequalities. -/
theorem cover [G.Small I] (f : I ⟶ᵢ IPred A) (cov : ∀ a, a ∈ p → ∃ i, a ∈ f i)
    {U : V.Sub} (h : ∀ i, s.atSet (f i) ≤ U) : s.atSet p ≤ U := by
  have e := ipred_telescope (hμ := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Sub.legal_dim J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (Sub.legal_sup J) (legal_auto V J)) (legal_auto U J)) (Plot.app
    (s.legal_atSet J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → ρ.1.1.2 → Prop)) (fun ρ => ρ.1.1.1.2 → Prop) (fun ρ a => ∃ i, ρ.1.2 i ∧ ρ.2 i a) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → ρ.1.1.2 → Prop) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 → Prop) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
    (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) I) J) ‹Plot x›) (legal_auto f J)))))) (fun t => (U ⊔ s.atSet (someOf f t)).dim)
    (fun t i _ => by
      rw [s.cup (u:=f i) (v:=someOf f t) (t:=someOf f (plus i t)) (by simp)]
      rw [←sup_assoc,sup_eq_left.mpr (h i)])
  rw [s.none (p:=someOf f emptyP) (by simp),sup_bot_eq] at e
  have a := Sub.eq_of_le_of_dim_ge le_sup_left e
  apply (s.mono (q:=someOf f fullP) (fun a ha => by simpa using cov a ha)).trans
  rw [a]; exact le_sup_right

end Screen
end OAI.NumberTheory.EllipticRank.SAM
