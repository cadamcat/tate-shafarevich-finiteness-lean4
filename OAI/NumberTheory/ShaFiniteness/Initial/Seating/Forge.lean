-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.ShaFiniteness.Initial.Seating.Filter
public import OAI.NumberTheory.ShaFiniteness.Initial.Seating.Palette
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Mute

/-!
# Selector Palette on FQ ambient

Extends Kiln.Collect.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Forge

open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine Classical
set_option synthInstance.maxSize 4096

variable {z : Input} {a b : z.sig.Wire}

variable {I : Type} (τ : z.loc ⟶ᵢ fixed I)

/-- External choice splitting ambient zones by local selector. -/
def pickMask (s : IPred z.loc) (U : (H z).Zone a) :=
  (ambient z).zone (((ambient z).rep U).choose.filter s)

lemma pick_eq (s : IPred z.loc) (E : Plan a) :
    pickMask s ((ambient z).zone E) = (ambient z).zone (E.filter s) :=
  let h := ((ambient z).rep ((ambient z).zone E)).choose_spec
  le_antisymm (Plan.filter_mono s h.ge) (Plan.filter_mono s h.le)

def part (s : Set I) : IPred z.loc := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Frame) × ((delta% ρ.2).K.V → I)) (fun ρ => (delta% (delta% ρ.1).2).K.V → Prop) (fun ρ v => (delta% ρ.2) v ∈ s) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
  (fun ρ => (delta% ρ.2).K.V → I) (Arr (Input.loc z) (fixed I)) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) τ) (IPred (Input.loc z)) (by
                                          (set_option backward.isDefEq.respectTransparency false in
                                           have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                             (fixed Frame) _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                             (GermKit.U.standard Type) _ (Input.loc z) _ (fun i => (q2 i).K.V) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                             (fixed I) _ (fun i => I) q6 (@Transfer.tr_std q1 Type I) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q18 := (fun (q9 : Reidx q1)
                                             (q10 : (i : ShelfModel.Sample) → (q2 (q9.run i)).K.V → I) (q11 : Rep q9.stage τ q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Input.loc z) _
                                             (fun i => (q2 (q9.run i)).K.V) (@Transfer.Prog.models_empty q9.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
                                             (@Transfer.Prog.models_empty q9.stage) (@Rep.reidx q1 _ _ z.f q2 q3 q9))) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i =>
                                             Prop) q12 (@Transfer.tr_std q9.stage Type Prop) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                             (fixed Frame) _ z.f _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.K.V → I) (Arr (Input.loc z)
                                             (fixed I)) _ τ _ q10 q15 q11 :); have q17 := (@Transfer.Prog.fits q9.stage ((ρ : (_ : PUnit.{1}) × Frame) × (ρ.2.K.V → I)) (fun ρ => ρ.1.2.K.V → Prop) (fun ρ v => ρ.2 v ∈ s) (Transfer.Prog.push
                                             ((_ : PUnit.{1}) × Frame) (fun ρ => ρ.2.K.V → I) (Arr (Input.loc z) (fixed I)) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) τ) (IPred (Input.loc z))
                                             (fun i => ⟨⟨PUnit.unit, q2 (q9.run i)⟩, q10 i⟩) q16 q14 :); (Transfer.doneBase q9.stage _ q17 :) :); (Transfer.discharge _ _ (Arr (Input.loc z) (fixed I)) _ _ q8 q18 :) :);
                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q20 :)
                                           exact Transfer.doneClose _ _ q22))

abbrev colors : HX.Palette (H z) I where
  pick s _ := pickMask (part τ s)
  union s t _ U := by
    obtain ⟨E, rfl⟩ := (ambient z).rep U
    rw [pick_eq,pick_eq,pick_eq, ← Lab.zone_either]
    apply ambient_eq; intro v
    have f : v ∈ part τ (s ∪ t) ↔ v ∈ part τ s ∨ v ∈ part τ t := by (suffices q0 : ∀ (capture : Frame) (τ : capture.K.V → I) (v : capture.K.V), (fun v => τ v ∈ s ∪ t) v ↔ (fun v => τ v ∈ s) v ∨ (fun v => τ v ∈ t) v from (by
                                                                        set_option backward.isDefEq.respectTransparency false in
                                                                        let q4 := fixed Frame
                                                                        let q7 := GermKit.U.standard Type
                                                                        let q14 := Arr (Input.loc z) (fixed I)
                                                                        let q18 := fixed Prop
                                                                        let q19 := part τ (s ∪ t)
                                                                        let q40 := Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => ρ.2.K.V → I) q14 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) τ
                                                                        have q45 := fun (q24 : ShelfModel.Stage) => have q43 := (fun (q25 : ShelfModel.Sample → Frame) (q26 : Rep q24 z.f q25) => have q27 := (Transfer.Prog.models_push _
                                                                          (fun ρ => Frame) q4 _ z.f _ q25 (@Transfer.Prog.models_empty q24) q26 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q27 :);
                                                                          have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (Input.loc z) _ (fun i => (q25 i).K.V) (@Transfer.Prog.models_empty q24) q28 :);
                                                                          have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (fixed I) _ (fun i => I) q29 (@Transfer.tr_std q24 Type I) :); have q31 := (Transfer.Prog.rep_readType _
                                                                          (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :); have q42 := (fun (q32 : Reidx q24) (q33 : (i : ShelfModel.Sample) → (q25 (q32.run i)).K.V → I) (q34 : Rep q32.stage τ q33) =>
                                                                          have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (Input.loc z) _ (fun i => (q25 (q32.run i)).K.V) (@Transfer.Prog.models_empty q32.stage)
                                                                          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty q32.stage)
                                                                          (@Rep.reidx q24 q4 _ z.f q25 q26 q32))) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q18 _ (fun i => Prop) q35
                                                                          (@Transfer.tr_std q32.stage Type Prop) :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q36 :); have q38 := (Transfer.Prog.models_push _
                                                                          (fun ρ => Frame) q4 _ z.f _ (fun i => q25 (q32.run i)) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx q26 q32) :); have q39 := (Transfer.Prog.models_push _
                                                                          (fun ρ => ρ.2.K.V → I) q14 _ τ _ q33 q38 q34 :); have q41 := (@Transfer.Prog.fits q32.stage ((ρ : (_ : PUnit.{1}) × Frame) × (ρ.2.K.V → I)) (fun ρ =>
                                                                          ρ.1.2.K.V → Prop) (fun ρ v => ρ.2 v ∈ s ∪ t) q40 (IPred (Input.loc z)) (fun i => ⟨⟨PUnit.unit, q25 (q32.run i)⟩, q33 i⟩) q39 q37 :);
                                                                          (Transfer.doneBase q32.stage _ q41 :) :); (Transfer.discharge _ _ q14 _ _ q31 q42 :) :);
                                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 (Type 2) Frame) q43 :)
                                                                        let q47 := Arr (Input.loc z) q18
                                                                        let q48 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q7 Transfer.Prog.empty (Input.loc z)) q18
                                                                        have q74 := fun (q54 : ShelfModel.Stage) => have q72 := (fun (q55 : ShelfModel.Sample → Frame) (q56 : Rep q54 z.f q55) => have q57 := (Transfer.Prog.models_push _
                                                                          (fun ρ => Frame) q4 _ z.f _ q55 (@Transfer.Prog.models_empty q54) q56 :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q57 :);
                                                                          have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (Input.loc z) _ (fun i => (q55 i).K.V) (@Transfer.Prog.models_empty q54) q58 :);
                                                                          have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (fixed I) _ (fun i => I) q59 (@Transfer.tr_std q54 Type I) :); have q61 := (Transfer.Prog.rep_readType _
                                                                          (fun ρ => ρ.1.2 → ρ.2) _ _ q60 :); have q71 := (fun (q62 : Reidx q54) (q63 : (i : ShelfModel.Sample) → (q55 (q62.run i)).K.V → I) (q64 : Rep q62.stage τ q63) =>
                                                                          have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (Input.loc z) _ (fun i => (q55 (q62.run i)).K.V) (@Transfer.Prog.models_empty q62.stage)
                                                                          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty q62.stage)
                                                                          (@Rep.reidx q54 q4 _ z.f q55 q56 q62))) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q18 _ (fun i => Prop) q65
                                                                          (@Transfer.tr_std q62.stage Type Prop) :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q66 :); have q68 := (Transfer.Prog.models_push _
                                                                          (fun ρ => Frame) q4 _ z.f _ (fun i => q55 (q62.run i)) (@Transfer.Prog.models_empty q62.stage) (Rep.reidx q56 q62) :); have q69 := (Transfer.Prog.models_push _
                                                                          (fun ρ => ρ.2.K.V → I) q14 _ τ _ q63 q68 q64 :); have q70 := (@Transfer.Prog.fits q62.stage ((ρ : (_ : PUnit.{1}) × Frame) × (ρ.2.K.V → I)) (fun ρ =>
                                                                          ρ.1.2.K.V → Prop) (fun ρ v => ρ.2 v ∈ s) q40 (IPred (Input.loc z)) (fun i => ⟨⟨PUnit.unit, q55 (q62.run i)⟩, q63 i⟩) q69 q67 :);
                                                                          (Transfer.doneBase q62.stage _ q70 :) :); (Transfer.discharge _ _ q14 _ _ q61 q71 :) :);
                                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q54 (Type 2) Frame) q72 :)
                                                                        have q101 := fun (q81 : ShelfModel.Stage) => have q99 := (fun (q82 : ShelfModel.Sample → Frame) (q83 : Rep q81 z.f q82) => have q84 := (Transfer.Prog.models_push _
                                                                          (fun ρ => Frame) q4 _ z.f _ q82 (@Transfer.Prog.models_empty q81) q83 :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q84 :);
                                                                          have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (Input.loc z) _ (fun i => (q82 i).K.V) (@Transfer.Prog.models_empty q81) q85 :);
                                                                          have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (fixed I) _ (fun i => I) q86 (@Transfer.tr_std q81 Type I) :); have q88 := (Transfer.Prog.rep_readType _
                                                                          (fun ρ => ρ.1.2 → ρ.2) _ _ q87 :); have q98 := (fun (q89 : Reidx q81) (q90 : (i : ShelfModel.Sample) → (q82 (q89.run i)).K.V → I) (q91 : Rep q89.stage τ q90) =>
                                                                          have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (Input.loc z) _ (fun i => (q82 (q89.run i)).K.V) (@Transfer.Prog.models_empty q89.stage)
                                                                          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty q89.stage)
                                                                          (@Rep.reidx q81 q4 _ z.f q82 q83 q89))) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q18 _ (fun i => Prop) q92
                                                                          (@Transfer.tr_std q89.stage Type Prop) :); have q94 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q93 :); have q95 := (Transfer.Prog.models_push _
                                                                          (fun ρ => Frame) q4 _ z.f _ (fun i => q82 (q89.run i)) (@Transfer.Prog.models_empty q89.stage) (Rep.reidx q83 q89) :); have q96 := (Transfer.Prog.models_push _
                                                                          (fun ρ => ρ.2.K.V → I) q14 _ τ _ q90 q95 q91 :); have q97 := (@Transfer.Prog.fits q89.stage ((ρ : (_ : PUnit.{1}) × Frame) × (ρ.2.K.V → I)) (fun ρ =>
                                                                          ρ.1.2.K.V → Prop) (fun ρ v => ρ.2 v ∈ t) q40 (IPred (Input.loc z)) (fun i => ⟨⟨PUnit.unit, q82 (q89.run i)⟩, q90 i⟩) q96 q94 :);
                                                                          (Transfer.doneBase q89.stage _ q97 :) :); (Transfer.discharge _ _ q14 _ _ q88 q98 :) :);
                                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q81 (Type 2) Frame) q99 :)
                                                                        have q118 := fun (q1 : ShelfModel.Stage) => have q116 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                          Frame) q4 _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q5 :);
                                                                          have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (Input.loc z) _ (fun i => (q2 i).K.V) (@Transfer.Prog.models_empty q1) q6 :);
                                                                          have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (fixed I) _ (fun i => I) q8 (@Transfer.tr_std q1 Type I) :); have q10 := (Transfer.Prog.rep_readType _
                                                                          (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q115 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → (q2 (q11.run i)).K.V → I) (q13 : Rep q11.stage τ q12) =>
                                                                          have q113 := (fun (q15 : Reidx q11.stage) (q16 : (i : ShelfModel.Sample) → (q2 (q11.run (q15.run i))).K.V) (q17 : Rep q15.stage v q16) =>
                                                                          have q20 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q11.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx
                                                                          (Rep.reidx q3 q11) q15) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _
                                                                          (Input.loc z) _ (fun i => (q2 (q11.run (q15.run i))).K.V) (@Transfer.Prog.models_empty q15.stage) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                          Type) q7 _ q18 _ (fun i => Prop) q22 (@Transfer.tr_std q15.stage Type Prop) :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q45) _
                                                                          (@Transfer.Prog.models_push _ _ _ q14 _ τ _ _ q20 (@Rep.reidx _ q14 _ τ q12 q13 q15)) :); have q49 := (@Transfer.Prog.models_push q15.stage
                                                                          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q47 q48 q19 (fun i => ⟨⟨PUnit.unit, (q2 (q11.run (q15.run i))).K.V⟩, Prop⟩) (fun i v => q12
                                                                          (q15.run i) v ∈ s ∪ t) q23 q46 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Input.loc z) _ v _ q16 q49 q17 :);
                                                                          have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Input.loc z) q18 q19 v) _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Prop) q18 _
                                                                          (ieval q19 v) _ (fun i => q12 (q15.run i) (q16 i) ∈ s ∪ t) (@Transfer.Prog.models_empty q15.stage) q51 :); have q53 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                                          ρ.2) _ _ q52 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q74) _ (@Transfer.Prog.models_push _ _ _ q14 _ τ _ _ q20
                                                                          (@Rep.reidx _ q14 _ τ q12 q13 q15)) :); have q76 := (@Transfer.Prog.models_push q15.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q47 q48
                                                                          (part τ s) (fun i => ⟨⟨PUnit.unit, (q2 (q11.run (q15.run i))).K.V⟩, Prop⟩) (fun i v => q12 (q15.run i) v ∈ s) q23 q75 :); have q77 := (Transfer.Prog.models_push _
                                                                          (fun ρ => ρ.1.1.2) (Input.loc z) _ v _ q16 q76 q17 :); have q78 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Input.loc z) q18 (part τ s) v) _ q77 :);
                                                                          have q79 := (Transfer.Prog.models_push _ (fun ρ => Prop) q18 _ (ieval (part τ s) v) _ (fun i => q12 (q15.run i) (q16 i) ∈ s)
                                                                          (@Transfer.Prog.models_empty q15.stage) q78 :); have q80 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q79 :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                          (Transfer.doneClose _ _ q101) _ (@Transfer.Prog.models_push _ _ _ q14 _ τ _ _ q20 (@Rep.reidx _ q14 _ τ q12 q13 q15)) :);
                                                                          have q103 := (@Transfer.Prog.models_push q15.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q47 q48 (part τ t) (fun i => ⟨⟨PUnit.unit, (q2
                                                                          (q11.run (q15.run i))).K.V⟩, Prop⟩) (fun i v => q12 (q15.run i) v ∈ t) q23 q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2)
                                                                          (Input.loc z) _ v _ q16 q103 q17 :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Input.loc z) q18 (part τ t) v) _ q104 :);
                                                                          have q106 := (Transfer.Prog.models_push _ (fun ρ => Prop) q18 _ (ieval (part τ t) v) _ (fun i => q12 (q15.run i) (q16 i) ∈ t)
                                                                          (@Transfer.Prog.models_empty q15.stage) q105 :); have q107 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q106 :); have q108 := (Transfer.tr_or (v ∈ part τ s)
                                                                          (v ∈ part τ t) _ _ q80 q107 :); have q111 := (fun (q109 : ShelfModel.Sample) => q0 (q2 (q11.run (q15.run q109))) (q12 (q15.run q109)) (q16 q109) :);
                                                                          have q112 := (Transfer.finish _ _ (Transfer.tr_iff (v ∈ q19) _ _ _ q53 q108) q111 :); (Transfer.doneBase q15.stage _ q112 :) :); (Transfer.discharge _ _
                                                                          (Input.loc z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _)
                                                                          (@Rep.reidx q1 q4 _ z.f q2 q3 q11))) q113 :) :); (Transfer.discharge _ _ q14 _ _ q10 q115 :) :);
                                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q116 :)
                                                                        exact Transfer.doneClose _ _ q118); clear τ v; intro capture τ v); rfl
    rw [Lab.zone_either,Plan.zone_filter,Plan.zone_filter,Plan.zone_filter,f]
    by_cases h : v ∈ part τ s <;> by_cases k : v ∈ part τ t <;> simp [h,k]
  univ U := by
    obtain ⟨E, rfl⟩ := (ambient z).rep U
    rw [pick_eq]
    apply ambient_eq; intro v
    rw [Plan.zone_filter, if_pos (by (suffices q0 : ∀ (capture : Frame) (τ : capture.K.V → I) (v : capture.K.V), τ v ∈ Set.univ from (by
                                         set_option backward.isDefEq.respectTransparency false in
                                         let q6 := GermKit.U.standard Type
                                         let q13 := Arr (Input.loc z) (fixed I)
                                         have q17 := @ieval._proof_1 (Input.loc z) (fixed Prop) (part τ Set.univ) v
                                         have q42 := fun (q22 : ShelfModel.Stage) => have q40 := (fun (q23 : ShelfModel.Sample → Frame) (q24 : Rep q22 z.f q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                           (fixed Frame) _ z.f _ q23 (@Transfer.Prog.models_empty q22) q24 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
                                           Type) q6 _ (Input.loc z) _ (fun i => (q23 i).K.V) (@Transfer.Prog.models_empty q22) q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed I) _ (fun i => I) q27
                                           (@Transfer.tr_std q22 Type I) :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q28 :); have q39 := (fun (q30 : Reidx q22) (q31 : (i : ShelfModel.Sample) → (q23
                                           (q30.run i)).K.V → I) (q32 : Rep q30.stage τ q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Input.loc z) _ (fun i => (q23 (q30.run i)).K.V)
                                           (@Transfer.Prog.models_empty q30.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q30.stage)
                                           (@Rep.reidx q22 _ _ z.f q23 q24 q30))) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed Prop) _ (fun i => Prop) q33 (@Transfer.tr_std q30.stage Type Prop) :);
                                           have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q23 (q30.run i))
                                           (@Transfer.Prog.models_empty q30.stage) (Rep.reidx q24 q30) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.K.V → I) q13 _ τ _ q31 q36 q32 :); have q38 := (@Transfer.Prog.fits q30.stage
                                           ((ρ : (_ : PUnit.{1}) × Frame) × (ρ.2.K.V → I)) (fun ρ => ρ.1.2.K.V → Prop) (fun ρ v => ρ.2 v ∈ Set.univ) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => ρ.2.K.V → I) q13
                                           (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) τ) (IPred (Input.loc z)) (fun i => ⟨⟨PUnit.unit, q23 (q30.run i)⟩, q31 i⟩) q37 q35 :);
                                           (Transfer.doneBase q30.stage _ q38 :) :); (Transfer.discharge _ _ q13 _ _ q29 q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 (Type 2) Frame) q40 :)
                                         have q57 := fun (q1 : ShelfModel.Stage) => have q55 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q2
                                           (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q4 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Input.loc z) _ (fun i =>
                                           (q2 i).K.V) (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed I) _ (fun i => I) q7 (@Transfer.tr_std q1 Type I) :);
                                           have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q54 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → (q2 (q10.run i)).K.V → I)
                                           (q12 : Rep q10.stage τ q11) => have q52 := (fun (q14 : Reidx q10.stage) (q15 : (i : ShelfModel.Sample) → (q2 (q10.run (q14.run i))).K.V) (q16 : Rep q14.stage v q15) =>
                                           have q18 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q10.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q3 q10) q14) :);
                                           have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Input.loc z) _ (fun i => (q2 (q10.run (q14.run i))).K.V)
                                           (@Transfer.Prog.models_empty q14.stage) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed Prop) _ (fun i => Prop) q20 (@Transfer.tr_std q14.stage Type Prop) :);
                                           have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q42) _ (@Transfer.Prog.models_push _ _ _ q13 _ τ _ _ q18 (@Rep.reidx _ q13 _ τ q11 q12 q14)) :);
                                           have q44 := (@Transfer.Prog.models_push q14.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (Input.loc z) (fixed Prop)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                                           (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty (Input.loc z)) (fixed Prop)) (part τ Set.univ) (fun i => ⟨⟨PUnit.unit, (q2 (q10.run
                                           (q14.run i))).K.V⟩, Prop⟩) (fun i v => q11 (q14.run i) v ∈ Set.univ) q21 q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Input.loc z) _ v _ q15 q44 q16 :);
                                           have q46 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval (part τ Set.univ) v) _ (fun i => q11 (q14.run i) (q15 i) ∈ Set.univ) (@Transfer.Prog.models_empty q14.stage)
                                           (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q45) :); have q47 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q46 :); have q50 := (fun (q48 : ShelfModel.Sample) => q0 (q2 (q10.run (q14.run q48)))
                                           (q11 (q14.run q48)) (q15 q48) :); (Transfer.doneBase q14.stage _ (Transfer.finish (v ∈ part τ Set.univ) _ q47 q50) :) :); (Transfer.discharge _ _ (Input.loc z) _ _
                                           (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q10))) q52 :) :);
                                           (Transfer.discharge _ _ q13 _ _ q9 q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q55 :)
                                         exact Transfer.doneClose _ _ q57); clear τ v; intro capture τ v); trivial)]
  disjoint s _ U := by
    obtain ⟨E, rfl⟩ := (ambient z).rep U
    rw [pick_eq,pick_eq, ← Lab.zone_both, ← Lab.zone_nil]
    apply ambient_eq; intro v
    have f : v ∈ part τ sᶜ ↔ ¬ v ∈ part τ s := by (suffices q0 : ∀ (capture : Frame) (τ : capture.K.V → I) (v : capture.K.V), (fun v => τ v ∈ sᶜ) v ↔ ¬(fun v => τ v ∈ s) v from (by
                                                      set_option backward.isDefEq.respectTransparency false in
                                                      let q4 := fixed Frame
                                                      let q7 := GermKit.U.standard Type
                                                      let q14 := Arr (Input.loc z) (fixed I)
                                                      let q18 := fixed Prop
                                                      let q19 := part τ sᶜ
                                                      let q40 := Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => ρ.2.K.V → I) q14 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) τ
                                                      have q45 := fun (q24 : ShelfModel.Stage) => have q43 := (fun (q25 : ShelfModel.Sample → Frame) (q26 : Rep q24 z.f q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ =>
                                                        Frame) q4 _ z.f _ q25 (@Transfer.Prog.models_empty q24) q26 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q27 :); have q29 := (Transfer.Prog.models_push _
                                                        (fun ρ => Type) q7 _ (Input.loc z) _ (fun i => (q25 i).K.V) (@Transfer.Prog.models_empty q24) q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (fixed I) _
                                                        (fun i => I) q29 (@Transfer.tr_std q24 Type I) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :); have q42 := (fun (q32 : Reidx q24)
                                                        (q33 : (i : ShelfModel.Sample) → (q25 (q32.run i)).K.V → I) (q34 : Rep q32.stage τ q33) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (Input.loc z) _ (fun i => (q25
                                                        (q32.run i)).K.V) (@Transfer.Prog.models_empty q32.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _
                                                        (@Transfer.Prog.models_empty q32.stage) (@Rep.reidx q24 q4 _ z.f q25 q26 q32))) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q18 _ (fun i => Prop) q35
                                                        (@Transfer.tr_std q32.stage Type Prop) :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
                                                        Frame) q4 _ z.f _ (fun i => q25 (q32.run i)) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx q26 q32) :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
                                                        ρ.2.K.V → I) q14 _ τ _ q33 q38 q34 :); have q41 := (@Transfer.Prog.fits q32.stage ((ρ : (_ : PUnit.{1}) × Frame) × (ρ.2.K.V → I)) (fun ρ => ρ.1.2.K.V → Prop) (fun ρ v =>
                                                        ρ.2 v ∈ sᶜ) q40 (IPred (Input.loc z)) (fun i => ⟨⟨PUnit.unit, q25 (q32.run i)⟩, q33 i⟩) q39 q37 :); (Transfer.doneBase q32.stage _ q41 :) :);
                                                        (Transfer.discharge _ _ q14 _ _ q31 q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 (Type 2) Frame) q43 :)
                                                      let q47 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q7 Transfer.Prog.empty (Input.loc z)) q18
                                                      have q73 := fun (q53 : ShelfModel.Stage) => have q71 := (fun (q54 : ShelfModel.Sample → Frame) (q55 : Rep q53 z.f q54) => have q56 := (Transfer.Prog.models_push _ (fun ρ =>
                                                        Frame) q4 _ z.f _ q54 (@Transfer.Prog.models_empty q53) q55 :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q56 :); have q58 := (Transfer.Prog.models_push _
                                                        (fun ρ => Type) q7 _ (Input.loc z) _ (fun i => (q54 i).K.V) (@Transfer.Prog.models_empty q53) q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (fixed I) _
                                                        (fun i => I) q58 (@Transfer.tr_std q53 Type I) :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q59 :); have q70 := (fun (q61 : Reidx q53)
                                                        (q62 : (i : ShelfModel.Sample) → (q54 (q61.run i)).K.V → I) (q63 : Rep q61.stage τ q62) => have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (Input.loc z) _ (fun i => (q54
                                                        (q61.run i)).K.V) (@Transfer.Prog.models_empty q61.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _
                                                        (@Transfer.Prog.models_empty q61.stage) (@Rep.reidx q53 q4 _ z.f q54 q55 q61))) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q18 _ (fun i => Prop) q64
                                                        (@Transfer.tr_std q61.stage Type Prop) :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ =>
                                                        Frame) q4 _ z.f _ (fun i => q54 (q61.run i)) (@Transfer.Prog.models_empty q61.stage) (Rep.reidx q55 q61) :); have q68 := (Transfer.Prog.models_push _ (fun ρ =>
                                                        ρ.2.K.V → I) q14 _ τ _ q62 q67 q63 :); have q69 := (@Transfer.Prog.fits q61.stage ((ρ : (_ : PUnit.{1}) × Frame) × (ρ.2.K.V → I)) (fun ρ => ρ.1.2.K.V → Prop) (fun ρ v => ρ.2 v ∈ s) q40
                                                        (IPred (Input.loc z)) (fun i => ⟨⟨PUnit.unit, q54 (q61.run i)⟩, q62 i⟩) q68 q66 :); (Transfer.doneBase q61.stage _ q69 :) :); (Transfer.discharge _ _ q14 _ _ q60 q70 :) :);
                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q53 (Type 2) Frame) q71 :)
                                                      have q90 := fun (q1 : ShelfModel.Stage) => have q88 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ =>
                                                        Frame) q4 _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q5 :); have q8 := (Transfer.Prog.models_push _ (fun ρ =>
                                                        Type) q7 _ (Input.loc z) _ (fun i => (q2 i).K.V) (@Transfer.Prog.models_empty q1) q6 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (fixed I) _ (fun i => I) q8
                                                        (@Transfer.tr_std q1 Type I) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q87 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → (q2
                                                        (q11.run i)).K.V → I) (q13 : Rep q11.stage τ q12) => have q85 := (fun (q15 : Reidx q11.stage) (q16 : (i : ShelfModel.Sample) → (q2 (q11.run (q15.run i))).K.V)
                                                        (q17 : Rep q15.stage v q16) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q11.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage)
                                                        (Rep.reidx (Rep.reidx q3 q11) q15) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _
                                                        (Input.loc z) _ (fun i => (q2 (q11.run (q15.run i))).K.V) (@Transfer.Prog.models_empty q15.stage) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q18 _ (fun i =>
                                                        Prop) q22 (@Transfer.tr_std q15.stage Type Prop) :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q45) _ (@Transfer.Prog.models_push _ _ _ q14 _ τ _ _ q20
                                                        (@Rep.reidx _ q14 _ τ q12 q13 q15)) :); have q48 := (@Transfer.Prog.models_push q15.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (Input.loc z) q18) q47 q19
                                                        (fun i => ⟨⟨PUnit.unit, (q2 (q11.run (q15.run i))).K.V⟩, Prop⟩) (fun i v => q12 (q15.run i) v ∈ sᶜ) q23 q46 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2)
                                                        (Input.loc z) _ v _ q16 q48 q17 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Input.loc z) q18 q19 v) _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
                                                        Prop) q18 _ (ieval q19 v) _ (fun i => q12 (q15.run i) (q16 i) ∈ sᶜ) (@Transfer.Prog.models_empty q15.stage) q50 :); have q52 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q51 :);
                                                        have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q73) _ (@Transfer.Prog.models_push _ _ _ q14 _ τ _ _ q20 (@Rep.reidx _ q14 _ τ q12 q13 q15)) :);
                                                        have q75 := (@Transfer.Prog.models_push q15.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (Input.loc z) q18) q47 (part τ s) (fun i => ⟨⟨PUnit.unit, (q2
                                                        (q11.run (q15.run i))).K.V⟩, Prop⟩) (fun i v => q12 (q15.run i) v ∈ s) q23 q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Input.loc z) _ v _ q16 q75 q17 :);
                                                        have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Input.loc z) q18 (part τ s) v) _ q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Prop) q18 _ (ieval
                                                        (part τ s) v) _ (fun i => q12 (q15.run i) (q16 i) ∈ s) (@Transfer.Prog.models_empty q15.stage) q77 :); have q79 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q78 :);
                                                        have q80 := (Transfer.tr_iff (v ∈ q19) _ _ _ q52 (Transfer.tr_not (v ∈ part τ s) _ q79) :); have q83 := (fun (q81 : ShelfModel.Sample) => q0 (q2 (q11.run (q15.run q81))) (q12
                                                        (q15.run q81)) (q16 q81) :); (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q80 q83) :) :); (Transfer.discharge _ _ (Input.loc z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
                                                        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ z.f q2 q3 q11))) q85 :) :); (Transfer.discharge _ _ q14 _ _ q10 q87 :) :);
                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q88 :)
                                                      exact Transfer.doneClose _ _ q90); clear τ v; intro capture τ v); rfl
    rw [Lab.zone_nil, Lab.zone_both, Plan.zone_filter, Plan.zone_filter,f]; split <;> simp_all
  mono s _ U V h := by
    obtain ⟨E, rfl⟩ := (ambient z).rep U
    obtain ⟨F, rfl⟩ := (ambient z).rep V
    rw [pick_eq,pick_eq]; exact Plan.filter_mono _ h
  sends s _ _ U f := by
    obtain ⟨E, rfl⟩ := (ambient z).rep U
    rw [pick_eq, ← Lab.zone_map, ← Lab.zone_map,pick_eq]
    apply ambient_le; intro v
    rw [Lab.zone_map,Plan.zone_filter,Plan.zone_filter,Lab.zone_map]
    split <;> simp

set_option maxHeartbeats 4000000 in
/-- Weight of a unit mask with normalized total. -/
lemma gate (s : IPred z.loc) {p : z.P} (hp : p ∈ z.marks) (n : ℕ)
    (he : (@Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × ((delta% ρ.2).K.V → Prop)) × (delta% (delta% ρ.1).2).Label) (fun
      (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × ((delta% ρ.2).K.V → Prop)) × (delta% (delta% ρ.1).2).Label) => @Eq ℝ (@HMul.hMul ℝ ℝ ℝ _ (@Finset.sum (delta% (delta% (delta% ρ.1).1).2).K.V ℝ _ (Finset.filter (delta% (delta% ρ.1).2)
      ((delta% (delta% (delta% ρ.1).1).2).group (delta% ρ.2))) (fun v => (delta% (delta% (delta% ρ.1).1).2).K.wt v)) (Nat.cast n)) 1) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × ((delta% ρ.2).K.V → Prop)) (fun ρ =>
      (delta% (delta% ρ.1).2).Label) (Input.P z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => (delta% ρ.2).K.V → Prop) (IPred (Input.loc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty
      (delta% z.2)) s) p)))
    (x : z.G.R) :
    reval (cloud z) (fun i => if Inside p i ∧ i ∈ s then x else 0) * n = x := by
  let f := opack fun i => if Inside p i ∧ i ∈ s then x.val else 0
  have k := reval_approx (cloud z) (g := f) (by exact fun I => legal_ieval_const f I)
    (f := fun i => if Inside p i ∧ i ∈ s then x else 0) (fun i => by
      rw [show f i = if Inside p i ∧ i ∈ s then x.val else 0 from by (suffices q0 : ∀ (capture : Frame), ∀ {x11 : capture.Label}, ∀ (x12 : capture.K.V → Prop), ∀ (x13 : ℝ), ∀ (x14 : capture.K.V), @Eq ℝ ((fun (i : capture.K.V) => @ite Real
                                                                        (And (And (@Membership.mem capture.Label (Finset capture.Label) (@SetLike.instMembership (Finset capture.Label) capture.Label
                                                                        (@Finset.instSetLike capture.Label)) capture.labels x11) (@Membership.mem capture.K.V (Finset capture.K.V) (@SetLike.instMembership (Finset capture.K.V) capture.K.V
                                                                        (@Finset.instSetLike capture.K.V)) (capture.group x11) i)) (x12 i)) (propDecidable (And (And (@Membership.mem capture.Label (Finset capture.Label)
                                                                        (@SetLike.instMembership (Finset capture.Label) capture.Label (@Finset.instSetLike capture.Label)) capture.labels x11) (@Membership.mem capture.K.V (Finset capture.K.V)
                                                                        (@SetLike.instMembership (Finset capture.K.V) capture.K.V (@Finset.instSetLike capture.K.V)) (capture.group x11) i)) (x12 i))) x13 (@OfNat.ofNat Real (nat_lit 0)
                                                                        (@Zero.toOfNat0 Real Real.instZero))) x14) (@ite ℝ ((x11 ∈ capture.labels ∧ x14 ∈ capture.group x11) ∧ x12 x14) (propDecidable
                                                                        ((x11 ∈ capture.labels ∧ x14 ∈ capture.group x11) ∧ x12 x14)) x13 0) from (by
                                                                         set_option backward.isDefEq.respectTransparency false in
                                                                         let q7 := GermKit.U.standard Type
                                                                         let q9 := fixed Prop
                                                                         let q17 := fixed ℝ
                                                                         have q54 := @ite_internal q17 (Inside p i ∧ i ∈ s) instDecidableAnd (Scale.R.val x) 0
                                                                         have q55 := @icond._proof_1 q17 (truthData (Inside p i ∧ i ∈ s)) (Scale.R.val x) 0
                                                                         have q85 := fun (q1 : ShelfModel.Stage) => have q83 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q81 := (fun (q4 : Reidx q1)
                                                                           (q5 : (i : ShelfModel.Sample) → (q2 (q4.run i)).Label) (q6 : Rep q4.stage p q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (Input.loc z) _
                                                                           (fun i => (q2 (q4.run i)).K.V) (@Transfer.Prog.models_empty q4.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
                                                                           (@Transfer.Prog.models_empty q4.stage) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q9 _ (fun i => Prop) q8
                                                                           (@Transfer.tr_std q4.stage Type Prop) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q79 := (fun (q12 : Reidx q4.stage)
                                                                           (q13 : (i : ShelfModel.Sample) → (q2 (q4.run (q12.run i))).K.V → Prop) (q14 : Rep q12.stage s q13) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                                                           (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q4) q12) :);
                                                                           have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q18 :); have q77 := (fun (q15 : ShelfModel.Sample → ℝ) (q16 : Rep q12.stage (Scale.R.val x) q15) =>
                                                                           have q76 := (fun (q20 : Reidx q12.stage) (q21 : (i : ShelfModel.Sample) → (q2 (q4.run (q12.run (q20.run i)))).K.V) (q22 : Rep q20.stage i q21) =>
                                                                           have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (Input.loc z) _ (fun i => (q2 (q4.run (q12.run (q20.run i)))).K.V)
                                                                           (@Transfer.Prog.models_empty q20.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
                                                                           (@Transfer.Prog.models_empty q20.stage) (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx q3 q4) q12) q20))) :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                           Type) q7 _ q17 _ (fun i => ℝ) q23 (@Transfer.tr_std q20.stage Type ℝ) :); have q49 := (fun (q25 : Obj.El (Input.loc z)) (q26 : Reidx q20.stage)
                                                                           (q27 : (i : ShelfModel.Sample) → (q2 (q4.run (q12.run (q20.run (q26.run i))))).K.V) (q28 : Rep q26.stage q25 q27) => have q29 := (@ite_internal q17
                                                                           (Inside p q25 ∧ q25 ∈ s) instDecidableAnd (Scale.R.val x) 0 :); have q30 := (@icond._proof_1 q17 (truthData (Inside p q25 ∧ q25 ∈ s)) (Scale.R.val x) 0 :);
                                                                           have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q17 _ (fun i => ℝ) (@Transfer.Prog.models_empty q26.stage) (@Transfer.tr_std q26.stage Type ℝ) :);
                                                                           have q32 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q12) q20) q26 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _
                                                                           (fun i => q2 (q4.run (q12.run (q20.run (q26.run i))))) (@Transfer.Prog.models_empty q26.stage) q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Label)
                                                                           (Input.P z) _ p _ (fun i => q5 (q12.run (q20.run (q26.run i)))) q33 (Rep.reidx (Rep.reidx (Rep.reidx q6 q12) q20) q26) :); have q35 := (Transfer.Prog.models_push _
                                                                           (fun ρ => ρ.1.2.K.V) (Input.loc z) _ q25 _ q27 q34 q28 :); have q36 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                                           ρ.1.2 ∈ ρ.1.1.2.labels ∧ ρ.2 ∈ ρ.1.1.2.group ρ.1.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (Input.loc z) _ (fun i => (q2 (q4.run
                                                                           (q12.run (q20.run (q26.run i))))).K.V) (@Transfer.Prog.models_empty q26.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q33) :);
                                                                           have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q9 _ (fun i => Prop) q37 (@Transfer.tr_std q26.stage Type Prop) :);
                                                                           have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (Input.loc z) q9) _ s _ (fun i => q13 (q20.run (q26.run i))) q38 (Rep.reidx
                                                                           (@Rep.reidx _ _ _ s q13 q14 q20) q26) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Input.loc z) _ q25 _ q27 q39 q28 :);
                                                                           have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Input.loc z) q9 s q25) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Prop) q9 _
                                                                           (ieval s q25) _ (fun i => q13 (q20.run (q26.run i)) (q27 i)) (@Transfer.Prog.models_empty q26.stage) q41 :); have q43 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                                           ρ.2) _ _ q42 :); have q44 := (Transfer.tr_and (Inside p q25) (q25 ∈ s) _ _ q36 q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Prop) q9 _ (truthData
                                                                           (Inside p q25 ∧ q25 ∈ s)) _ (fun i => (q5 (q12.run (q20.run (q26.run i))) ∈ (q2 (q4.run (q12.run (q20.run (q26.run i))))).labels ∧ q27 i ∈ (q2 (q4.run (q12.run
                                                                           (q20.run (q26.run i))))).group (q5 (q12.run (q20.run (q26.run i))))) ∧ q13 (q20.run (q26.run i)) (q27 i)) q31 (Transfer.rep_truthData _ _ q44) :);
                                                                           have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q17 _ (Scale.R.val x) _ (fun i => q15 (q20.run (q26.run i))) q45 (Rep.reidx (Rep.reidx q16 q20) q26) :);
                                                                           have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q17 _ 0 _ (fun i => 0) q46 (@Transfer.tr_std q26.stage ℝ 0) :); (Transfer.rep_rewrite _ _ _ q29 _ _
                                                                           (Transfer.Prog.rep_read _ _ _ _ _ q30 _ q47) :) :); have q50 := (opack_rep (Input.loc z) _ (fun i => if Inside p i ∧ i ∈ s then Scale.R.val x else 0) _ _ (fun
                                                                           (x36 : ShelfModel.Sample) => fun (x37 : (q2 (q4.run (q12.run (q20.run x36)))).K.V) => @ite ℝ ((q5 (q12.run (q20.run x36)) ∈ (q2 (q4.run (q12.run
                                                                           (q20.run x36)))).labels ∧ x37 ∈ (q2 (q4.run (q12.run (q20.run x36)))).group (q5 (q12.run (q20.run x36)))) ∧ q13 (q20.run x36) x37) (propDecidable ((q5 (q12.run
                                                                           (q20.run x36)) ∈ (q2 (q4.run (q12.run (q20.run x36)))).labels ∧ x37 ∈ (q2 (q4.run (q12.run (q20.run x36)))).group (q5 (q12.run (q20.run x36)))) ∧ q13
                                                                           (q20.run x36) x37)) (q15 (q20.run x36)) 0) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
                                                                           (@Transfer.Prog.models_empty q20.stage) (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx q3 q4) q12) q20))) (@Transfer.tr_std q20.stage Type ℝ) q49 :);
                                                                           have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (Input.loc z) q17) _ f _ (fun (x36 : ShelfModel.Sample) => fun (x37 : (q2 (q4.run (q12.run
                                                                           (q20.run x36)))).K.V) => @ite ℝ ((q5 (q12.run (q20.run x36)) ∈ (q2 (q4.run (q12.run (q20.run x36)))).labels ∧ x37 ∈ (q2 (q4.run (q12.run (q20.run x36)))).group (q5
                                                                           (q12.run (q20.run x36)))) ∧ q13 (q20.run x36) x37) (propDecidable ((q5 (q12.run (q20.run x36)) ∈ (q2 (q4.run (q12.run (q20.run x36)))).labels ∧ x37 ∈ (q2 (q4.run
                                                                           (q12.run (q20.run x36)))).group (q5 (q12.run (q20.run x36)))) ∧ q13 (q20.run x36) x37)) (q15 (q20.run x36)) 0) q24 q50 :); have q52 := (Transfer.Prog.models_push _
                                                                           (fun ρ => ρ.1.1.2) (Input.loc z) _ i _ q21 q51 q22 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Input.loc z) q17 f i) _ q52 :);
                                                                           have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q17 _ (fun i => ℝ) (@Transfer.Prog.models_empty q20.stage) (@Transfer.tr_std q20.stage Type ℝ) :);
                                                                           have q57 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q12.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage)
                                                                           (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q12) q20) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Label) (Input.P z) _ p _ (fun i => q5 (q12.run
                                                                           (q20.run i))) q57 (Rep.reidx (Rep.reidx q6 q12) q20) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.K.V) (Input.loc z) _ i _ q21 q58 q22 :);
                                                                           have q60 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ∈ ρ.1.1.2.labels ∧ ρ.2 ∈ ρ.1.1.2.group ρ.1.2) _ _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                           Type) q7 _ q9 _ (fun i => Prop) q23 (@Transfer.tr_std q20.stage Type Prop) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr
                                                                           (Input.loc z) q9) _ s _ (fun i => q13 (q20.run i)) q61 (Rep.reidx q14 q20) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2)
                                                                           (Input.loc z) _ i _ q21 q62 q22 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Input.loc z) q9 s i) _ q63 :);
                                                                           have q65 := (Transfer.Prog.models_push _ (fun ρ => Prop) q9 _ (ieval s i) _ (fun i => q13 (q20.run i) (q21 i)) (@Transfer.Prog.models_empty q20.stage) q64 :);
                                                                           have q66 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q65 :); have q67 := (Transfer.rep_truthData _ _ (Transfer.tr_and (Inside p i) (i ∈ s) _ _ q60 q66) :);
                                                                           have q68 := (Transfer.Prog.models_push _ (fun ρ => Prop) q9 _ (truthData (Inside p i ∧ i ∈ s)) _ (fun i => (q5 (q12.run (q20.run i)) ∈ (q2 (q4.run (q12.run
                                                                           (q20.run i)))).labels ∧ q21 i ∈ (q2 (q4.run (q12.run (q20.run i)))).group (q5 (q12.run (q20.run i)))) ∧ q13 (q20.run i) (q21 i)) q56 q67 :);
                                                                           have q69 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q17 _ (Scale.R.val x) _ (fun i => q15 (q20.run i)) q68 (Rep.reidx q16 q20) :);
                                                                           have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q17 _ 0 _ (fun i => 0) q69 (@Transfer.tr_std q20.stage ℝ 0) :);
                                                                           have q71 := (Transfer.rep_rewrite _ _ _ q54 _ _ (Transfer.Prog.rep_read _ _ _ _ _ q55 _ q70) :); have q74 := (fun (q72 : ShelfModel.Sample) => @q0 (q2 (q4.run
                                                                           (q12.run (q20.run q72)))) (q5 (q12.run (q20.run q72))) (q13 (q20.run q72)) (q15 (q20.run q72)) (q21 q72) :); have q75 := (Transfer.finish _ _ (Transfer.tr_eq _ _
                                                                           (ieval f i) _ _ _ q53 q71) q74 :); (Transfer.doneBase q20.stage _ q75 :) :); (Transfer.discharge _ _ (Input.loc z) _ _ q19 q76 :) :);
                                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage Type ℝ) q77 :) :); (Transfer.discharge _ _ (IPred (Input.loc z)) _ _ q11 q79 :) :);
                                                                           (Transfer.discharge _ _ (Input.P z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
                                                                           (@Transfer.Prog.models_empty q1) q3)) q81 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q83 :)
                                                                         exact Transfer.doneClose _ _ q85); clear s p hp he f i; intro capture p s capture i); rfl]
      split_ifs <;> (first
                     | (set_option backward.isDefEq.respectTransparency false in
                        have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                        have q4 := Tropic.Op.subRow q3 (Scale.R.val x) (Scale.R.val x)
                        have q5 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => Scale.R.val x - Scale.R.val x) fun h => Scale.R.val x }) 0 (Scale.R.val x - Scale.R.val x) 5 rfl rfl
                        have q6 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => Scale.R.val x - Scale.R.val x) fun h => Scale.R.val x }) 1 (Scale.R.val x) 5 rfl rfl
                        have q7 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q6 q4)
                        have q8 := Tropic.Lin.ofZero _ _ false (Scale.R.val x - Scale.R.val x) _ q7
                        let q10 := Tropic.Step.one q3
                        have q14 := fun (q12 : Tropic.Good q3 false false q10) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q12)
                        have q17 := fun (q1 : ¬AlmostEq (Scale.v z.G) (Scale.R.val x) (Scale.R.val x)) => have q11 := (fun (q9 : ¬Tropic.Cmp q3 (Scale.v z.G) q10 (Scale.R.val x - Scale.R.val x)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q9) :);
                          have q15 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q11) q14 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ q8 0 (@Tropic.checked q3 _ _ 5 rfl rfl) q15 :)
                        exact byContradiction q17)
                     | (set_option backward.isDefEq.respectTransparency false in
                        have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                        have q4 := Tropic.Op.subRow q3 (Tropic.Step.zero q3) (Tropic.Step.zero q3)
                        have q5 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 (nat_lit 5) (@Tropic.fork q3 (nat_lit 0) (fun (h : ℕ) => @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 0 (@Scale.R.val z.G 0)) (fun h =>
                          Tropic.Step.zero q3))) 0 (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 0 (@Scale.R.val z.G 0)) 5 rfl rfl
                        have q6 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 (nat_lit 5) (@Tropic.fork q3 (nat_lit 0) (fun (h : ℕ) => @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 0 (@Scale.R.val z.G 0)) (fun h =>
                          Tropic.Step.zero q3))) 1 (Tropic.Step.zero q3) 5 rfl rfl
                        have q7 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q6 q4)
                        have q8 := Tropic.Lin.ofZero _ _ false (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 0 (@Scale.R.val z.G 0)) _ q7
                        let q10 := Tropic.Step.one q3
                        have q14 := fun (q12 : Tropic.Good q3 false false q10) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q12)
                        have q17 := fun (q1 : @Not (@AlmostEq (Obj.El (fixed ℝ)) _ _ (Scale.v z.G) 0 (@Scale.R.val z.G 0))) => have q11 := (fun (q9 : @Not (@Tropic.Cmp q3 (Scale.v z.G) q10 (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ))
                          (Obj.El (fixed ℝ)) _ 0 (@Scale.R.val z.G 0)))) => q1 (@Iff.mpr _ _ (@Iff.refl _) q9) :); have q15 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q11) q14 :);
                          (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ q8 0 (@Tropic.checked q3 _ _ 5 rfl rfl) q15 :)
                        exact byContradiction q17)))
  have e : heval (cloud z) f * (n : z.G.R).val = x.val := by
    rw [Scale.R.val_natCast]
    (suffices q0 : ∀ (F : Frame), ∀ {x11 : F.Label}, (x11 ∈ F.labels) → ∀ (x13 : F.K.V → Prop), (@Eq ℝ (@HMul.hMul ℝ ℝ ℝ _ (@Finset.sum F.K.V ℝ _ (Finset.filter x13 (F.group x11)) (fun v => F.K.wt v))
       (Nat.cast n)) 1) → ∀ (capture : ℝ), @Eq ℝ (@HMul.hMul ℝ ℝ ℝ _ (@FMeasure.eval F.K.V (rain F) (fun (x16 : F.K.V) => (fun (i : F.K.V) => @ite Real (And (And (@Membership.mem F.Label (Finset F.Label) (@SetLike.instMembership
       (Finset F.Label) F.Label (@Finset.instSetLike F.Label)) F.labels x11) (@Membership.mem F.K.V (Finset F.K.V) (@SetLike.instMembership (Finset F.K.V) F.K.V (@Finset.instSetLike F.K.V)) (F.group x11) i)) (x13 i)) (propDecidable (And
       (And (@Membership.mem F.Label (Finset F.Label) (@SetLike.instMembership (Finset F.Label) F.Label (@Finset.instSetLike F.Label)) F.labels x11) (@Membership.mem F.K.V (Finset F.K.V) (@SetLike.instMembership (Finset F.K.V) F.K.V
       (@Finset.instSetLike F.K.V)) (F.group x11) i)) (x13 i))) capture (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) x16)) (Nat.cast n)) capture from (by
        set_option backward.isDefEq.respectTransparency false in
        let q11 := GermKit.U.standard Type
        let q34 := fixed ℝ
        have q35 := @instMulHy._proof_1 ℝ Real.instMul (heval (cloud z) (ieval f)) (Nat.cast n)
        let q36 := HFinset.pred (HMeasure.supp (cloud z))
        have q37 := @HMeasure.eval._proof_1 (Input.loc z) (cloud z) (opackOn q36 (ieval f))
        have q101 := fun (q1 : ShelfModel.Stage) => have q99 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q97 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
          have q95 := (fun (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → (q2 (q4.run (q6.run i))).Label) (q8 : Rep q6.stage p q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run
          (q6.run i))) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx (Rep.reidx q3 q4) q6) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.Label) _ _ q9 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _
          (Input.P z) _ (fun i => (q2 (q4.run (q6.run i))).Label) (@Transfer.Prog.models_empty q6.stage) q10 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.marks._proof_1 z) _ q9 :);
          have q14 := (@Transfer.Prog.models_push q6.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset (Input.P z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q11 Transfer.Prog.empty (Input.P z)) (Input.marks z) (fun i =>
          ⟨PUnit.unit, (q2 (q4.run (q6.run i))).Label⟩) (fun i => (q2 (q4.run (q6.run i))).labels) q12 q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (Input.P z) _ p _ q7 q14 q8 :);
          have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q15 :); have q94 := (fun (q17 : Reidx q6.stage) (q18 : ∀ (i : ShelfModel.Sample), q7 (q17.run i) ∈ (q2 (q4.run (q6.run (q17.run i)))).labels) =>
          have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ (Input.loc z) _ (fun i => (q2 (q4.run (q6.run (q17.run i)))).K.V) (@Transfer.Prog.models_empty q17.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q17.stage) (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx q3 q4) q6) q17))) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _
          (fixed Prop) _ (fun i => Prop) q19 (@Transfer.tr_std q17.stage Type Prop) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q92 := (fun (q22 : Reidx q17.stage)
          (q23 : (i : ShelfModel.Sample) → (q2 (q4.run (q6.run (q17.run (q22.run i))))).K.V → Prop) (q24 : Rep q22.stage s q23) => have q25 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q17) q22 :);
          have q26 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q17.run (q22.run i))))) (@Transfer.Prog.models_empty q22.stage) q25 :); have q27 := (Transfer.Prog.models_push _
          (fun ρ => ρ.2.K.V → Prop) (IPred (Input.loc z)) _ s _ q23 q26 q24 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.Label) (Input.P z) _ p _ (fun i => q7 (q17.run (q22.run i))) q27 (@Rep.reidx _ _ _ p _
          (@Rep.reidx _ _ _ p q7 q8 q17) q22) :); have q29 := (Transfer.Prog.tr_readProp _ (fun ρ => (∑ v ∈ ρ.1.1.2.group ρ.2 with ρ.1.2 v, ρ.1.1.2.K.wt v) * Nat.cast n = 1) _ _ q28 :); have q91 := (fun (q30 : Reidx q22.stage)
          (q31 : ∀ (i : ShelfModel.Sample), (∑ v ∈ (q2 (q4.run (q6.run (q17.run (q22.run (q30.run i)))))).group (q7 (q17.run (q22.run
          (q30.run i)))) with (q23 (q30.run i)) v, (q2 (q4.run (q6.run (q17.run (q22.run (q30.run i)))))).K.wt v) * Nat.cast n = 1) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ (Input.loc z) _ (fun i => (q2 (q4.run
          (q6.run (q17.run (q22.run (q30.run i)))))).K.V) (@Transfer.Prog.models_empty q30.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q30.stage)
          (@Rep.reidx _ _ _ z.f _ q25 q30))) :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (cloud._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q30.stage)
          (@Rep.reidx _ _ _ z.f _ q25 q30)) :); have q40 := (@Transfer.Prog.models_push q30.stage ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure (Input.loc z)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q11 Transfer.Prog.empty (Input.loc z)) (cloud z) (fun i => ⟨PUnit.unit, (q2 (q4.run (q6.run (q17.run (q22.run (q30.run i)))))).K.V⟩) (fun i => rain (q2 (q4.run (q6.run (q17.run (q22.run (q30.run i))))))) q38 q39 :);
          have q89 := (fun (q32 : ShelfModel.Sample → ℝ) (q33 : Rep q30.stage (Scale.R.val x) q32) => have q79 := (fun (q41 : Obj.El (Input.loc z)) (q42 : Reidx q30.stage) (q43 : (i : ShelfModel.Sample) → (q2 (q4.run (q6.run (q17.run
          (q22.run (q30.run (q42.run i))))))).K.V) (q44 : Rep q42.stage q41 q43) => have q45 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q17.run (q22.run (q30.run (q42.run i)))))))
          (@Transfer.Prog.models_empty q42.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ q25 q30) q42) :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q11 _ (Input.loc z) _ (fun i => (q2 (q4.run (q6.run (q17.run (q22.run (q30.run (q42.run i))))))).K.V) (@Transfer.Prog.models_empty q42.stage) q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q34 _
          (fun i => ℝ) q47 (@Transfer.tr_std q42.stage Type ℝ) :); have q57 := (Rep.reidx (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p q7 q8 q17) q22) q30) q42 :); have q74 := (fun (q49 : Obj.El (Input.loc z))
          (q50 : Reidx q42.stage) (q51 : (i : ShelfModel.Sample) → (q2 (q4.run (q6.run (q17.run (q22.run (q30.run (q42.run (q50.run i)))))))).K.V) (q52 : Rep q50.stage q49 q51) => have q53 := (@ite_internal q34
          (Inside p q49 ∧ q49 ∈ s) instDecidableAnd (Scale.R.val x) 0 :); have q54 := (@icond._proof_1 q34 (truthData (Inside p q49 ∧ q49 ∈ s)) (Scale.R.val x) 0 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q34 _
          (fun i => ℝ) (@Transfer.Prog.models_empty q50.stage) (@Transfer.tr_std q50.stage Type ℝ) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q17.run (q22.run (q30.run
          (q42.run (q50.run i)))))))) (@Transfer.Prog.models_empty q50.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ q25 q30) q42) q50) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Label)
          (Input.P z) _ p _ (fun i => q7 (q17.run (q22.run (q30.run (q42.run (q50.run i)))))) q56 (Rep.reidx q57 q50) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.K.V) (Input.loc z) _ q49 _ q51 q58 q52 :);
          have q60 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ∈ ρ.1.1.2.labels ∧ ρ.2 ∈ ρ.1.1.2.group ρ.1.2) _ _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ (Input.loc z) _ (fun i => (q2 (q4.run (q6.run
          (q17.run (q22.run (q30.run (q42.run (q50.run i)))))))).K.V) (@Transfer.Prog.models_empty q50.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q56) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ (fixed Prop) _
          (fun i => Prop) q61 (@Transfer.tr_std q50.stage Type Prop) :); have q63 := (Rep.reidx (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s q23 q24 q30) q42) q50 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr
          (Input.loc z) (fixed Prop)) _ s _ (fun i => q23 (q30.run (q42.run (q50.run i)))) q62 q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Input.loc z) _ q49 _ q51 q64 q52 :);
          have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Input.loc z) (fixed Prop) s q49) _ q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval s q49) _ (fun i => q23 (q30.run (q42.run
          (q50.run i))) (q51 i)) (@Transfer.Prog.models_empty q50.stage) q66 :); have q68 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q67 :); have q69 := (Transfer.tr_and (Inside p q49) (q49 ∈ s) _ _ q60 q68 :);
          have q70 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (truthData (Inside p q49 ∧ q49 ∈ s)) _ (fun i => (q7 (q17.run (q22.run (q30.run (q42.run (q50.run i))))) ∈ (q2 (q4.run (q6.run (q17.run (q22.run (q30.run
          (q42.run (q50.run i)))))))).labels ∧ q51 i ∈ (q2 (q4.run (q6.run (q17.run (q22.run (q30.run (q42.run (q50.run i)))))))).group (q7 (q17.run (q22.run (q30.run (q42.run (q50.run i))))))) ∧ q23 (q30.run (q42.run (q50.run i)))
          (q51 i)) q55 (Transfer.rep_truthData _ _ q69) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q34 _ (Scale.R.val x) _ (fun i => q32 (q42.run (q50.run i))) q70 (Rep.reidx (Rep.reidx q33 q42) q50) :);
          have q72 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q34 _ 0 _ (fun i => 0) q71 (@Transfer.tr_std q50.stage ℝ 0) :); (Transfer.rep_rewrite _ _ _ q53 _ _ (Transfer.Prog.rep_read _ _ _ _ _ q54 _ q72) :) :);
          have q75 := (opack_rep (Input.loc z) _ (fun i => if Inside p i ∧ i ∈ s then Scale.R.val x else 0) _ _ (fun (i : ShelfModel.Sample) => fun (x62 : (q2 (q4.run (q6.run (q17.run (q22.run (q30.run (q42.run i))))))).K.V) => @ite ℝ ((q7
          (q17.run (q22.run (q30.run (q42.run i)))) ∈ (q2 (q4.run (q6.run (q17.run (q22.run (q30.run (q42.run i))))))).labels ∧ x62 ∈ (q2 (q4.run (q6.run (q17.run (q22.run (q30.run (q42.run i))))))).group (q7 (q17.run (q22.run (q30.run
          (q42.run i)))))) ∧ q23 (q30.run (q42.run i)) x62) (propDecidable ((q7 (q17.run (q22.run (q30.run (q42.run i)))) ∈ (q2 (q4.run (q6.run (q17.run (q22.run (q30.run (q42.run i))))))).labels ∧ x62 ∈ (q2 (q4.run (q6.run (q17.run
          (q22.run (q30.run (q42.run i))))))).group (q7 (q17.run (q22.run (q30.run (q42.run i)))))) ∧ q23 (q30.run (q42.run i)) x62)) (q32 (q42.run i)) 0) q46 (@Transfer.tr_std q42.stage Type ℝ) q74 :);
          have q76 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (Input.loc z) q34) _ f _ (fun (i : ShelfModel.Sample) => fun (x62 : (q2 (q4.run (q6.run (q17.run (q22.run (q30.run (q42.run i))))))).K.V) => @ite ℝ ((q7 (q17.run
          (q22.run (q30.run (q42.run i)))) ∈ (q2 (q4.run (q6.run (q17.run (q22.run (q30.run (q42.run i))))))).labels ∧ x62 ∈ (q2 (q4.run (q6.run (q17.run (q22.run (q30.run (q42.run i))))))).group (q7 (q17.run (q22.run (q30.run
          (q42.run i)))))) ∧ q23 (q30.run (q42.run i)) x62) (propDecidable ((q7 (q17.run (q22.run (q30.run (q42.run i)))) ∈ (q2 (q4.run (q6.run (q17.run (q22.run (q30.run (q42.run i))))))).labels ∧ x62 ∈ (q2 (q4.run (q6.run (q17.run
          (q22.run (q30.run (q42.run i))))))).group (q7 (q17.run (q22.run (q30.run (q42.run i)))))) ∧ q23 (q30.run (q42.run i)) x62)) (q32 (q42.run i)) 0) q48 q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2)
          (Input.loc z) _ q41 _ q43 q76 q44 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Input.loc z) q34 f q41) _ q77 :) :); have q80 := (opackOn_rep (Input.loc z) _ (ieval f) _ _ (fun (i : ShelfModel.Sample) => fun (x53 : (q2
          (q4.run (q6.run (q17.run (q22.run (q30.run i)))))).K.V) => @ite ℝ ((q7 (q17.run (q22.run (q30.run i))) ∈ (q2 (q4.run (q6.run (q17.run (q22.run (q30.run i)))))).labels ∧ x53 ∈ (q2 (q4.run (q6.run (q17.run (q22.run
          (q30.run i)))))).group (q7 (q17.run (q22.run (q30.run i))))) ∧ q23 (q30.run i) x53) (propDecidable ((q7 (q17.run (q22.run (q30.run i))) ∈ (q2 (q4.run (q6.run (q17.run (q22.run (q30.run i)))))).labels ∧ x53 ∈ (q2 (q4.run (q6.run
          (q17.run (q22.run (q30.run i)))))).group (q7 (q17.run (q22.run (q30.run i))))) ∧ q23 (q30.run i) x53)) (q32 i) 0) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
          (@Transfer.Prog.models_empty q30.stage) (@Rep.reidx _ _ _ z.f _ q25 q30))) (@Transfer.tr_std q30.stage Type ℝ) q79 q36 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr (Input.loc z) q34) _ (opackOn q36
          (ieval f)) _ (fun (i : ShelfModel.Sample) => fun (x53 : (q2 (q4.run (q6.run (q17.run (q22.run (q30.run i)))))).K.V) => @ite ℝ ((q7 (q17.run (q22.run (q30.run i))) ∈ (q2 (q4.run (q6.run (q17.run (q22.run
          (q30.run i)))))).labels ∧ x53 ∈ (q2 (q4.run (q6.run (q17.run (q22.run (q30.run i)))))).group (q7 (q17.run (q22.run (q30.run i))))) ∧ q23 (q30.run i) x53) (propDecidable ((q7 (q17.run (q22.run (q30.run i))) ∈ (q2 (q4.run (q6.run
          (q17.run (q22.run (q30.run i)))))).labels ∧ x53 ∈ (q2 (q4.run (q6.run (q17.run (q22.run (q30.run i)))))).group (q7 (q17.run (q22.run (q30.run i))))) ∧ q23 (q30.run i) x53)) (q32 i) 0) q40 q80 :);
          have q82 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _ (heval (cloud z) (ieval f)) _ (fun (i : ShelfModel.Sample) => @FMeasure.eval ((q2 (q4.run (q6.run (q17.run (q22.run (q30.run i)))))).K.V) (rain (q2 (q4.run (q6.run
          (q17.run (q22.run (q30.run i))))))) (fun (x55 : (q2 (q4.run (q6.run (q17.run (q22.run (q30.run i)))))).K.V) => @ite ℝ ((q7 (q17.run (q22.run (q30.run i))) ∈ (q2 (q4.run (q6.run (q17.run (q22.run (q30.run i)))))).labels ∧ x55 ∈ (q2
          (q4.run (q6.run (q17.run (q22.run (q30.run i)))))).group (q7 (q17.run (q22.run (q30.run i))))) ∧ q23 (q30.run i) x55) (propDecidable ((q7 (q17.run (q22.run (q30.run i))) ∈ (q2 (q4.run (q6.run (q17.run (q22.run
          (q30.run i)))))).labels ∧ x55 ∈ (q2 (q4.run (q6.run (q17.run (q22.run (q30.run i)))))).group (q7 (q17.run (q22.run (q30.run i))))) ∧ q23 (q30.run i) x55)) (q32 i) 0)) (@Transfer.Prog.models_empty q30.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q37 _ q81) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _ (Nat.cast n) _ (fun i => Nat.cast n) q82 (@Transfer.tr_std q30.stage ℝ (Nat.cast n)) :);
          have q84 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q35 _ q83) q33 :); have q87 := (fun (q85 : ShelfModel.Sample) => q0 _ (q18 (q22.run (q30.run q85))) _ (q31 q85) (q32 q85) :); (Transfer.doneBase q30.stage _
          (Transfer.finish _ _ q84 q87) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30.stage Type ℝ) q89 :) :); (Transfer.dischargeProof _ _ _ he _ q29 q91 :) :); (Transfer.discharge _ _ (IPred
          (Input.loc z)) _ _ q21 q92 :) :); (Transfer.dischargeProof _ _ _ hp _ q16 q94 :) :); (Transfer.discharge _ _ (Input.P z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
          (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q95 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q97 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q99 :)
        exact Transfer.doneClose _ _ q101); clear s p hp he f k; intro F p hp s he capture)
    simp [hp,mul_ite]
    rw [← Finset.sum_filter, ← Finset.sum_mul,
      show Finset.univ.filter (fun x => x ∈ F.group p ∧ s x) = (F.group p).filter s from
        by ext; simp, mul_right_comm, he, one_mul]
  apply Scale.R.eq_iff.mpr
  rw [Scale.R.val_mul, ← e]
  exact k.symm.mul (by (set_option backward.isDefEq.respectTransparency false in
                        let q2 := Scale.R.val (G := z.G) (Nat.cast n)
                        have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                        have q5 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => q2 - q2) fun h => q2 }) 0 (q2 - q2) 5 rfl rfl
                        have q6 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => q2 - q2) fun h => q2 }) 1 q2 5 rfl rfl
                        have q7 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q6 (Tropic.Op.subRow q4 q2 q2)
                        have q8 := Tropic.Lin.ofZero _ _ false (q2 - q2) _ (Tropic.Lin.rzNeg _ _ _ q7)
                        have q13 := fun (q1 : ¬AlmostEq (Scale.v z.G) q2 q2) => have q10 := (fun (q9 : ¬Tropic.Cmp q4 (Scale.v z.G) (Tropic.Step.one q4) (q2 - q2)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q9) :);
                          have q11 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q10) (@Tropic.Step.cmp_z q4 _ _ _ (@Iff.mp _ _ (@Iff.refl _) k)) :);
                          (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ q8 0 (@Tropic.checked q4 _ _ 5 rfl rfl) q11 :)
                        exact byContradiction q13)) (by (set_option backward.isDefEq.respectTransparency false in
                                                         have q2 := @instModMassGCloud z
                                                         have q3 := fun (q1 : ¬Grow (Scale.v z.G) (Scale.R.val (reval (cloud z) fun i => if Inside p i ∧ i ∈ s then x else 0)) 1) => q1 (@Scale.R.mod _ _)
                                                         exact byContradiction q3)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                         have q2 := fun (q1 : ¬Grow (Scale.v z.G) (Scale.R.val (G := z.G) (Nat.cast n)) (OfNat.ofNat (nat_lit 1))) => q1 (@Scale.R.mod z.G (Nat.cast n))
                                                                                         exact byContradiction q2))

lemma gate_dim (s : IPred z.loc) {p : z.P} (hp : p ∈ z.marks) (n : ℕ)
    (he : (@Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × ((delta% ρ.2).K.V → Prop)) × (delta% (delta% ρ.1).2).Label) (fun
      (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × ((delta% ρ.2).K.V → Prop)) × (delta% (delta% ρ.1).2).Label) => @Eq ℝ (@HMul.hMul ℝ ℝ ℝ _ (@Finset.sum (delta% (delta% (delta% ρ.1).1).2).K.V ℝ _ (Finset.filter (delta% (delta% ρ.1).2)
      ((delta% (delta% (delta% ρ.1).1).2).group (delta% ρ.2))) (fun v => (delta% (delta% (delta% ρ.1).1).2).K.wt v)) (Nat.cast n)) 1) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × ((delta% ρ.2).K.V → Prop)) (fun ρ =>
      (delta% (delta% ρ.1).2).Label) (Input.P z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => (delta% ρ.2).K.V → Prop) (IPred (Input.loc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty
      (delta% z.2)) s) p))) (U : (C z).Zone a) :
    (pickMask s (red p U)).dim * n = (red p U).dim := by
  obtain ⟨x,h,rfl⟩ := rep U
  rw [Batch.red_eq,pick_eq,ambient_dim,ambient_dim]
  let d := z.G.res z.D * x.rate Oracle.master
  have h1 (i : z.loc) : ((localAt i).zone (x.pan p h)).dim =
      if Inside p i then d else 0 := by
    rw [Batch.pan_local]; split <;> simp [Batch.pane_dim,d]
  have h2 (i : z.loc) : ((localAt i).zone ((x.pan p h).filter s)).dim =
      if Inside p i ∧ i ∈ s then d else 0 := by
    rw [Plan.zone_filter]; split <;> simp_all
  unfold Lab.length; change reval _ (fun i => ((localAt i).zone _).dim) * _ =
    reval _ (fun i => ((localAt i).zone _).dim)
  simp_rw [h2, h1, ingress hp, gate s hp n he]

lemma pick_mute (s : IPred z.loc) (p : z.P) {x : z.Ore a} {r : z.Voices a}
    (h : z.Clear x r) {m : IPred z.loc}
    (e : ∀ i, Inside p i → (i ∈ m ↔ ¬ i ∈ s)) :
    pickMask s (red p (ingot x)) = mute p x (z.blind r m) := by
  rw [mute_eq p h (Input.valid_blind _),ingot_eq h.1,Batch.red_eq,pick_eq]
  apply ambient_eq; intro i
  rw [Plan.zone_filter, Batch.pan_local, Batch.cloak_local,
    Batch.molten_blind _ _ _ (stock_clear.mp h)]
  by_cases hi : Inside p i
  · rw [e i hi]; split <;> simp_all
  · simp [hi]

end OAI.NumberTheory.EllipticRank.Forge
