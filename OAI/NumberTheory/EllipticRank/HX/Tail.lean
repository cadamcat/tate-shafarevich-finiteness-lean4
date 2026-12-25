-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.HX.Splice
public import OAI.NumberTheory.RankCircuits.NSA.IPredTelescope

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX

open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {I J K : NSA.Obj.{0}}

open IPred

def before₀ (ι : Type) (i : ι) (j : ι) : Prop :=
  letI : LinearOrder ι := WellOrderingRel.isWellOrder.linearOrder
  j < i

/-- Strict initial segment in a fixed internal linear order. -/
def before (i : I) : IPred I := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (delta% ρ.2)) (fun ρ => (delta% (delta% ρ.1).2) → Prop) (fun ρ => before₀ (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
  (fun ρ => (delta% ρ.2)) I (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) i) (IPred I) (by
                                    (set_option backward.isDefEq.respectTransparency false in
                                     have q15 := fun (q1 : ShelfModel.Stage) => have q13 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q12 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2 (q4.run i))
                                       (q6 : Rep q4.stage i q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                                       have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q7 (@Transfer.tr_std q4.stage Type Prop) :); have q9 := (Transfer.Prog.rep_readType _
                                       (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) I _ i _ q5 q7 q6 :); have q11 := (@Transfer.Prog.fits q4.stage ((ρ : (_ : PUnit.{1}) × Type) × ρ.2) (fun ρ =>
                                       ρ.1.2 → Prop) (fun ρ => before₀ ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2) I (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                       (GermKit.U.standard Type) Transfer.Prog.empty I) i) (IPred I) (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) q10 q9 :); (Transfer.doneBase q4.stage _ q11 :) :);
                                       (Transfer.discharge _ _ _ _ _ q3 q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q13 :)
                                     exact Transfer.doneClose _ _ q15))

@[simp] theorem not_before (i : I) : i ∉ before i := by
  (suffices q0 : ∀ {I : Type} (i : I), ¬before₀ I i i from (by
      set_option backward.isDefEq.respectTransparency false in
      have q21 := fun (q7 : ShelfModel.Stage) => have q19 := (fun (q8 : ShelfModel.Sample → Type) (q9 : Rep q7 I q8) => have q18 := (fun (q10 : Reidx q7) (q11 : (i : ShelfModel.Sample) → q8 (q10.run i)) (q12 : Rep q10.stage i q11) =>
        have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q8 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q9 q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q13 (@Transfer.tr_std q10.stage Type Prop) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2) I _ i _ q11 q13 q12 :); have q17 := (@Transfer.Prog.fits q10.stage ((ρ : (_ : PUnit.{1}) × Type) × ρ.2) (fun ρ => ρ.1.2 → Prop) (fun ρ => before₀ ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        ρ.2) I (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) i) (IPred I) (fun i => ⟨⟨PUnit.unit, q8 (q10.run i)⟩, q11 i⟩) q16 q15 :); (Transfer.doneBase q10.stage _ q17 :) :);
        (Transfer.discharge _ _ _ _ _ q9 q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 (Type 1) Type) q19 :)
      have q37 := fun (q1 : ShelfModel.Stage) => have q35 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q34 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2 (q4.run i)) (q6 : Rep q4.stage i q5) =>
        have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q23 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.2) I _ i _ q5 q22 q6 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q21) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q22
        (@Transfer.tr_std q4.stage Type Prop) :); have q26 := (@Transfer.Prog.models_push q4.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed Prop)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (fixed Prop)) (before i) (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, Prop⟩) (fun i => before₀ (q2 (q4.run i))
        (q5 i)) q25 q24 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q5 q26 q6 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed Prop) (before i) i) _ q27 :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval (before i) i) _ (fun i => before₀ (q2 (q4.run i)) (q5 i) (q5 i)) (@Transfer.Prog.models_empty q4.stage) q28 :); have q30 := (Transfer.Prog.tr_readProp _
        (fun ρ => ρ.2) _ _ q29 :); have q32 := (fun (q31 : ShelfModel.Sample) => @q0 (q2 (q4.run q31)) (q5 q31) :); have q33 := (Transfer.finish _ _ (Transfer.tr_not (i ∈ before i) _ q30) q32 :); (Transfer.doneBase q4.stage _ q33 :) :);
        (Transfer.discharge _ _ _ _ _ q3 q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q35 :)
      exact Transfer.doneClose _ _ q37); clear! I not_before i; intro I i)
  let : LinearOrder I := WellOrderingRel.isWellOrder.linearOrder
  unfold before₀
  exact lt_irrefl _

variable [G.Small I]

theorem sum_before (f : IPred I → G.R) (hf : Legal f) :
    Scale.sum (fun i => f (before i) - f (plus i (before i))) =
      f emptyP - f fullP := by
  have t := sum_chain (lp := by exact fun I_1 => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type) × ρ.2) (fun ρ => ρ.1.2 → Prop) (fun ρ => before₀ ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type)
    (fun ρ => ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) J) a)) (lf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Scale.legal_neg J) (Plot.app
    (hf J) a)) before not_before
    (by
      (suffices q0 : ∀ {I : Type} (i j k : I), before₀ I j i → before₀ I k j → before₀ I k i from (by
          set_option backward.isDefEq.respectTransparency false in
          let q16 := fixed Prop
          have q76 := fun (q1 : ShelfModel.Stage) => have q74 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q70 := (fun (q4 : NSA.Obj.El I) (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → q2 (q5.run i))
            (q7 : Rep q5.stage q4 q6) => have q68 := (fun (q8 : NSA.Obj.El I) (q9 : Reidx q5.stage) (q10 : (i : ShelfModel.Sample) → q2 (q5.run (q9.run i))) (q11 : Rep q9.stage q8 q10) => have q31 := (fun (q17 : ShelfModel.Stage) =>
            have q29 := (fun (q18 : ShelfModel.Sample → Type) (q19 : Rep q17 I q18) => have q28 := (fun (q20 : Reidx q17) (q21 : (i : ShelfModel.Sample) → q18 (q20.run i)) (q22 : Rep q20.stage q8 q21) =>
            have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q18 (q20.run i)) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx q19 q20) :); have q24 := (Transfer.Prog.models_push _
            (fun ρ => Type) (GermKit.U.standard Type) _ q16 _ (fun i => Prop) q23 (@Transfer.tr_std q20.stage Type Prop) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :);
            have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) I _ q8 _ q21 q23 q22 :); have q27 := (@Transfer.Prog.fits q20.stage ((ρ : (_ : PUnit.{1}) × Type) × ρ.2) (fun ρ => ρ.1.2 → Prop) (fun ρ => before₀ ρ.1.2 ρ.2)
            (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2) I (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) q8) (IPred I) (fun i => ⟨⟨PUnit.unit, q18
            (q20.run i)⟩, q21 i⟩) q26 q25 :); (Transfer.doneBase q20.stage _ q27 :) :); (Transfer.discharge _ _ _ _ _ q19 q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 (Type 1) Type) q29 :) :); have q66 := (fun
            (q12 : NSA.Obj.El I) (q13 : Reidx q9.stage) (q14 : (i : ShelfModel.Sample) → q2 (q5.run (q9.run (q13.run i)))) (q15 : Rep q13.stage q12 q14) => have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q31) _
            (@Transfer.Prog.models_push _ _ _ I _ q8 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty q13.stage) (@Rep.reidx _ _ _ I _ (Rep.reidx (Rep.reidx q3 q5) q9) q13))
            (@Rep.reidx _ I _ q8 q10 q11 q13)) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q9.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx
            (Rep.reidx (Rep.reidx q3 q5) q9) q13) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q16 _ (fun i => Prop) q33 (@Transfer.tr_std q13.stage Type Prop) :);
            have q35 := (@Transfer.Prog.models_push q13.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I q16) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
            (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) q16) (before q8) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q9.run (q13.run i)))⟩, Prop⟩) (fun i => before₀ (q2 (q5.run (q9.run
            (q13.run i)))) (q10 (q13.run i))) q34 q32 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q4 _ (fun i => q6 (q9.run (q13.run i))) q35 (Rep.reidx (Rep.reidx q7 q9) q13) :);
            have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q16 (before q8) q4) _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Prop) q16 _ (ieval (before q8) q4) _ (fun i => before₀ (q2 (q5.run (q9.run
            (q13.run i)))) (q10 (q13.run i)) (q6 (q9.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) q37 :); have q39 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q38 :); have q54 := (fun (q40 : ShelfModel.Stage) =>
            have q52 := (fun (q41 : ShelfModel.Sample → Type) (q42 : Rep q40 I q41) => have q51 := (fun (q43 : Reidx q40) (q44 : (i : ShelfModel.Sample) → q41 (q43.run i)) (q45 : Rep q43.stage q12 q44) =>
            have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q41 (q43.run i)) (@Transfer.Prog.models_empty q43.stage) (Rep.reidx q42 q43) :); have q47 := (Transfer.Prog.models_push _
            (fun ρ => Type) (GermKit.U.standard Type) _ q16 _ (fun i => Prop) q46 (@Transfer.tr_std q43.stage Type Prop) :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q47 :);
            have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) I _ q12 _ q44 q46 q45 :); have q50 := (@Transfer.Prog.fits q43.stage ((ρ : (_ : PUnit.{1}) × Type) × ρ.2) (fun ρ => ρ.1.2 → Prop) (fun ρ => before₀ ρ.1.2 ρ.2)
            (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2) I (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) q12) (IPred I) (fun i => ⟨⟨PUnit.unit, q41
            (q43.run i)⟩, q44 i⟩) q49 q48 :); (Transfer.doneBase q43.stage _ q50 :) :); (Transfer.discharge _ _ _ _ _ q42 q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q40 (Type 1) Type) q52 :) :);
            have q55 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) I _ q12 _ q14 q33 q15 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q54) _ q55 :); have q57 := (@Transfer.Prog.models_push q13.stage
            ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I q16) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
            (GermKit.U.standard Type) Transfer.Prog.empty I) q16) (before q12) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q9.run (q13.run i)))⟩, Prop⟩) (fun i => before₀ (q2 (q5.run (q9.run (q13.run i)))) (q14 i)) q34 q56 :);
            have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q8 _ (fun i => q10 (q13.run i)) q57 (Rep.reidx q11 q13) :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q16 (before q12) q8) _ q58 :);
            have q60 := (Transfer.Prog.models_push _ (fun ρ => Prop) q16 _ (ieval (before q12) q8) _ (fun i => before₀ (q2 (q5.run (q9.run (q13.run i)))) (q14 i) (q10 (q13.run i))) (@Transfer.Prog.models_empty q13.stage) q59 :);
            have q61 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q60 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q16 (before q12) q4) _ (@Transfer.Prog.models_push _ _ _ I _ q4 _ _ q57 (Rep.reidx
            (Rep.reidx q7 q9) q13)) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Prop) q16 _ (ieval (before q12) q4) _ (fun i => before₀ (q2 (q5.run (q9.run (q13.run i)))) (q14 i) (q6 (q9.run (q13.run i))))
            (@Transfer.Prog.models_empty q13.stage) q62 :); have q64 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q63 :); have q65 := (Transfer.tr_arrow (q8 ∈ before q12) (q4 ∈ before q12) _ _ q61 q64 :); (Transfer.tr_arrow
            (q4 ∈ before q8) _ _ _ q39 q65 :) :); (Transfer.tr_all _ _ (fun k => q4 ∈ before q8 → q8 ∈ before k → q4 ∈ before k) (fun i k => before₀ (q2 (q5.run (q9.run i))) (q10 i) (q6 (q9.run i)) → before₀ (q2 (q5.run (q9.run i))) k
            (q10 i) → before₀ (q2 (q5.run (q9.run i))) k (q6 (q9.run i))) (Rep.reidx (Rep.reidx q3 q5) q9) q66 :) :); (Transfer.tr_all _ _ (fun j => ∀ (k : NSA.Obj.El I), q4 ∈ before j → j ∈ before k → q4 ∈ before k) (fun i j => ∀ (k : q2
            (q5.run i)), before₀ (q2 (q5.run i)) j (q6 i) → before₀ (q2 (q5.run i)) k j → before₀ (q2 (q5.run i)) k (q6 i)) (Rep.reidx q3 q5) q68 :) :); have q71 := (Transfer.tr_all _ _ (fun i =>
            ∀ (j k : NSA.Obj.El I), i ∈ before j → j ∈ before k → i ∈ before k) (fun i i_1 => ∀ (j k : q2 i), before₀ (q2 i) j i_1 → before₀ (q2 i) k j → before₀ (q2 i) k i_1) q3 q70 :); have q73 := (Transfer.finish _ _ q71 (fun
            (q72 : ShelfModel.Sample) => @q0 (q2 q72)) :); (Transfer.doneBase q1 _ q73 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q74 :)
          exact Transfer.doneClose _ _ q76); rename_i qc0; clear! I qc0 sum_before f hf; intro I)
      let : LinearOrder I := WellOrderingRel.isWellOrder.linearOrder
      unfold before₀
      exact fun _ _ _ => lt_trans)
    (by
      (suffices q0 : ∀ {I : Type} (i j : I), ¬before₀ I j i → ¬before₀ I i j → i = j from (by
          set_option backward.isDefEq.respectTransparency false in
          have q67 := fun (q1 : ShelfModel.Stage) => have q65 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q61 := (fun (q4 : NSA.Obj.El I) (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → q2 (q5.run i))
            (q7 : Rep q5.stage q4 q6) => have q50 := (fun (q36 : ShelfModel.Stage) => have q48 := (fun (q37 : ShelfModel.Sample → Type) (q38 : Rep q36 I q37) => have q47 := (fun (q39 : Reidx q36) (q40 : (i : ShelfModel.Sample) → q37
            (q39.run i)) (q41 : Rep q39.stage q4 q40) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q37 (q39.run i)) (@Transfer.Prog.models_empty q39.stage) (Rep.reidx q38 q39) :);
            have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q42 (@Transfer.tr_std q39.stage Type Prop) :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ =>
            ρ.1.2 → ρ.2) _ _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) I _ q4 _ q40 q42 q41 :); have q46 := (@Transfer.Prog.fits q39.stage ((ρ : (_ : PUnit.{1}) × Type) × ρ.2) (fun ρ => ρ.1.2 → Prop) (fun ρ =>
            before₀ ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2) I (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) q4) (IPred I) (fun i => ⟨⟨PUnit.unit, q37
            (q39.run i)⟩, q40 i⟩) q45 q44 :); (Transfer.doneBase q39.stage _ q46 :) :); (Transfer.discharge _ _ _ _ _ q38 q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36 (Type 1) Type) q48 :) :); have q59 := (fun
            (q8 : NSA.Obj.El I) (q9 : Reidx q5.stage) (q10 : (i : ShelfModel.Sample) → q2 (q5.run (q9.run i))) (q11 : Rep q9.stage q8 q10) => have q26 := (fun (q12 : ShelfModel.Stage) => have q24 := (fun (q13 : ShelfModel.Sample → Type)
            (q14 : Rep q12 I q13) => have q23 := (fun (q15 : Reidx q12) (q16 : (i : ShelfModel.Sample) → q13 (q15.run i)) (q17 : Rep q15.stage q8 q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type)
            (GermKit.U.standard Type) _ I _ (fun i => q13 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q14 q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _
            (fun i => Prop) q18 (@Transfer.tr_std q15.stage Type Prop) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) I _ q8 _ q16 q18 q17 :);
            have q22 := (@Transfer.Prog.fits q15.stage ((ρ : (_ : PUnit.{1}) × Type) × ρ.2) (fun ρ => ρ.1.2 → Prop) (fun ρ => before₀ ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2) I
            (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) q8) (IPred I) (fun i => ⟨⟨PUnit.unit, q13 (q15.run i)⟩, q16 i⟩) q21 q20 :); (Transfer.doneBase q15.stage _ q22 :) :);
            (Transfer.discharge _ _ _ _ _ q14 q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 (Type 1) Type) q24 :) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i =>
            q2 (q5.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q5) q9) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) I _ q8 _ q10 q27 q11 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _
            (Transfer.doneClose _ _ q26) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q27 (@Transfer.tr_std q9.stage Type Prop) :);
            have q31 := (@Transfer.Prog.models_push q9.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed Prop)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
            (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (fixed Prop)) (before q8) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q9.run i))⟩, Prop⟩) (fun i => before₀ (q2 (q5.run (q9.run i)))
            (q10 i)) q30 q29 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q4 _ (fun i => q6 (q9.run i)) q31 (Rep.reidx q7 q9) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed Prop)
            (before q8) q4) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval (before q8) q4) _ (fun i => before₀ (q2 (q5.run (q9.run i))) (q10 i) (q6 (q9.run i)))
            (@Transfer.Prog.models_empty q9.stage) q33 :); have q35 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q34 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q50) _
            (@Transfer.Prog.models_push _ _ _ I _ q4 _ _ q27 (Rep.reidx q7 q9)) :); have q52 := (@Transfer.Prog.models_push q9.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed Prop)) (Transfer.Prog.push
            ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (fixed Prop)) (before q4) (fun i => ⟨⟨PUnit.unit, q2 (q5.run
            (q9.run i))⟩, Prop⟩) (fun i => before₀ (q2 (q5.run (q9.run i))) (q6 (q9.run i))) q30 q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q8 _ q10 q52 q11 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _
            (@ieval._proof_1 I (fixed Prop) (before q4) q8) _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval (before q4) q8) _ (fun i => before₀ (q2 (q5.run (q9.run i))) (q6 (q9.run i)) (q10 i))
            (@Transfer.Prog.models_empty q9.stage) q54 :); have q56 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q55 :); have q57 := (Transfer.tr_arrow _ _ _ _ (Transfer.tr_not (q8 ∈ before q4) _ q56) (Transfer.tr_eq _ _ _ _ _ _
            (Rep.reidx q7 q9) q11) :); (Transfer.tr_arrow _ _ _ _ (Transfer.tr_not (q4 ∈ before q8) _ q35) q57 :) :); (Transfer.tr_all _ _ (fun j => q4 ∉ before j → j ∉ before q4 → q4 = j) (fun i j => ¬before₀ (q2 (q5.run i)) j
            (q6 i) → ¬before₀ (q2 (q5.run i)) (q6 i) j → q6 i = j) (Rep.reidx q3 q5) q59 :) :); have q62 := (Transfer.tr_all _ _ (fun i => ∀ (j : NSA.Obj.El I), i ∉ before j → j ∉ before i → i = j) (fun i i_1 => ∀ (j : q2 i), ¬before₀
            (q2 i) j i_1 → ¬before₀ (q2 i) i_1 j → i_1 = j) q3 q61 :); have q64 := (Transfer.finish _ _ q62 (fun (q63 : ShelfModel.Sample) => @q0 (q2 q63)) :); (Transfer.doneBase q1 _ q64 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q65 :)
          exact Transfer.doneClose _ _ q67); rename_i qc0; clear! I qc0 sum_before f hf; intro I)
      let : LinearOrder I := WellOrderingRel.isWellOrder.linearOrder
      unfold before₀
      exact fun _ _ a b => le_antisymm (le_of_not_gt b) (le_of_not_gt a))
    (fun p => -f p)
  simpa only [neg_sub_neg] using t

namespace Obj.Sub

variable {A : I → C.Obj} (T : (Πₕ i, A i).Sub)

open Classical in
/-- Inside a product, the part of `T` vanishing on `p` (legal product, top precision). -/
def tail (p : IPred I) := T ⊓ pi (fun i => if i ∈ p then ⊥ else ⊤)

/-- Possible leading slot at `i` when all preceding slots are zero
  (legal product, top precision). -/
def fragment (i : I) : (A i).Sub :=
  (Hom.eval _ i).image (T.tail (before i))

theorem legal_tail : Legal (@tail G kx C) := by unfold tail; exact fun I => plot_fun (α := fun i => Obj) (β := fun i x => [inst : Scale.Small G x] → {A : NSA.Obj.El x → HX.Obj C} → Obj.Sub (G := G) (kx := kx) (C := C) (Obj.pi (I := x)
                                                  fun i => A i) → NSA.Obj.El (IPred x) → Obj.Sub (G := G) (kx := kx) (C := C) (Obj.pi (I := x) fun i => A i)) fun J r x a => plot_fun (α := fun i => Scale.Small G (x i)) (β := fun i x_1 =>
                                                  {A : NSA.Obj.El (x i) → HX.Obj C} → Obj.Sub (G := G) (kx := kx) (C := C) (Obj.pi (I := x i) fun i => A i) → NSA.Obj.El (IPred (x i)) → Obj.Sub (G := G) (kx := kx) (C := C) (Obj.pi (I := x i)
                                                  fun i => A i)) fun J_1 r x_1 a_1 => plot_fun (α := fun i => NSA.Obj.El (x (ieval r i)) → HX.Obj C) (β := fun i x_2 => Obj.Sub (G := G) (kx := kx) (C := C) (Obj.pi (I := x (ieval r i))
                                                  fun i => x_2 i) → NSA.Obj.El (IPred (x (ieval r i))) → Obj.Sub (G := G) (kx := kx) (C := C) (Obj.pi (I := x (ieval r i)) fun i => x_2 i)) fun J_2 r_1 x_2 a_2 => plot_fun (α := fun i =>
                                                  Obj.Sub (G := G) (kx := kx) (C := C) (Obj.pi (I := x (ieval r (ieval r_1 i))) fun i_1 => x_2 i i_1)) (β := fun i x_3 => NSA.Obj.El (IPred (x (ieval r (ieval r_1 i)))) → Obj.Sub (G := G)
                                                  (kx := kx) (C := C) (Obj.pi (I := x (ieval r (ieval r_1 i))) fun i_1 => x_2 i i_1)) fun J_3 r_2 x_3 a_3 => plot_fun (α := fun i => NSA.Obj.El (IPred (x (ieval r (ieval r_1 (ieval r_2 i))))))
                                                  (β := fun i x_4 => Obj.Sub (G := G) (kx := kx) (C := C) (Obj.pi (I := x (ieval r (ieval r_1 (ieval r_2 i)))) fun i_1 => x_2 (ieval r_2 i) i_1)) fun J_4 r_3 x_4 a_4 => Plot.app (α := fun i =>
                                                  Obj.Sub (G := G) (kx := kx) (C := C) (Obj.pi (I := x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) fun i_1 => x_2 (ieval r_2 (ieval r_3 i)) i_1)) (β := fun i x_5 => Obj.Sub (G := G)
                                                  (kx := kx) (C := C) (Obj.pi (I := x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) fun i_1 => x_2 (ieval r_2 (ieval r_3 i)) i_1)) (Plot.app (α := fun i => Obj.Sub (G := G) (kx := kx)
  (C := C) (Obj.pi (I := x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) fun i_1 => x_2 (ieval r_2 (ieval r_3 i)) i_1)) (β := fun i x_5 => Obj.Sub (G := G) (kx := kx) (C := C) (Obj.pi (I := x (ieval r (ieval r_1 (ieval r_2
  (ieval r_3 i))))) fun i_1 => x_2 (ieval r_2 (ieval r_3 i)) i_1) → Obj.Sub (G := G) (kx := kx) (C := C) (Obj.pi (I := x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) fun i_1 => x_2 (ieval r_2 (ieval r_3 i)) i_1)) (Plot.app
  (α := fun i => HX.Obj C) (β := fun i x => Obj.Sub x → Obj.Sub x → Obj.Sub x) (legal_inf J_4) (x := fun i => Obj.pi (I := x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) fun i_1 => x_2 (ieval r_2 (ieval r_3 i)) i_1) (Plot.app
  (α := fun i => NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) → HX.Obj C) (β := fun i x => HX.Obj C) (f := fun i => Obj.pi) (Plot.app (α := fun i => Scale.Small G (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))))
  (β := fun i x_5 => (NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) → HX.Obj C) → HX.Obj C) (Plot.app (α := fun i => Obj) (β := fun i x =>
                                                           [Scale.Small G x] → (NSA.Obj.El x → HX.Obj C) → HX.Obj C) (Obj.legal_pi J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J) (β := fun i x => Obj) (Plot.asLegal (α := fun i => Obj) a J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => NSA.Obj.El ↑J) (legal_ieval_const r J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x => NSA.Obj.El ↑J_1) (legal_ieval_const r_1 J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_3) (β := fun i x => NSA.Obj.El ↑J_2) (legal_ieval_const r_2 J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_4) (β := fun i x => NSA.Obj.El ↑J_3) (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (x := fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))) (plot_proof (p := fun i => Scale.Small G (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i)))))) fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (x := fun i i_1 => x_2 (ieval r_2 (ieval r_3 i)) i_1) (plot_fun (α := fun i => NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i)))))) (β := fun i x => HX.Obj C) fun J_5 r_4 x_5 a => Plot.app (α := fun i => NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i))))))) (β := fun i x => HX.Obj C) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x_6 => NSA.Obj.El (x (ieval r (ieval r_1 x_6))) → HX.Obj C) (Plot.asLegal (α := fun i => NSA.Obj.El (x (ieval r (ieval r_1 i))) → HX.Obj C) a_2 J_5) (Plot.app (α := fun i => NSA.Obj.El ↑J_3) (β := fun i x => NSA.Obj.El ↑J_2) (legal_ieval_const r_2 J_5) (Plot.app (α := fun i => NSA.Obj.El ↑J_4) (β := fun i x => NSA.Obj.El ↑J_3) (legal_ieval_const r_3 J_5) (Plot.app (α := fun i => NSA.Obj.El ↑J_5) (β := fun i x => NSA.Obj.El ↑J_4) (legal_ieval_const r_4 J_5) (plot_id J_5))))) a))) (Plot.app (α := fun i => NSA.Obj.El ↑J_3) (β := fun i x_5 => Obj.Sub (G := G) (kx := kx) (C := C) (Obj.pi (I := x (ieval r (ieval r_1 (ieval r_2 x_5)))) fun i => x_2 (ieval r_2 x_5) i)) (Plot.asLegal (α := fun i => Obj.Sub (G := G) (kx := kx) (C := C) (Obj.pi (I := x (ieval r (ieval r_1 (ieval r_2 i)))) fun i_1 => x_2 (ieval r_2 i) i_1)) a_3 J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_4) (β := fun i x => NSA.Obj.El ↑J_3) (legal_ieval_const r_3 J_4) (plot_id J_4)))) (x := fun i => pi fun i_1 => ite (i_1 ∈ x_4 i) (h := Classical.propDecidable (i_1 ∈ x_4 i)) ⊥ ⊤) (Plot.app (α := fun i => (i_1 : NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i)))))) → Obj.Sub (x_2 (ieval r_2 (ieval r_3 i)) i_1)) (β := fun i x_5 => Obj.Sub (G := G) (kx := kx) (C := C) (Obj.pi (I := x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) fun i_1 => x_2 (ieval r_2 (ieval r_3 i)) i_1)) (Plot.app (α := fun i => NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) → HX.Obj C) (β := fun i x_5 => ((i : NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i)))))) → Obj.Sub (x_5 i)) → Obj.Sub (G := G) (kx := kx) (C := C) (Obj.pi (I := x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) fun i => x_5 i)) (Plot.app (α := fun i => Scale.Small G (x (ieval r (ieval r_1
  (ieval r_2 (ieval r_3 i)))))) (β := fun i x_5 => {A : NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) → HX.Obj C} → ((i : NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i)))))) → Obj.Sub (A i)) → Obj.Sub (G := G) (kx := kx) (C := C) (Obj.pi (I := x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) fun i => A i)) (Plot.app (α := fun i => Obj) (β := fun i x => [inst : Scale.Small G x] → {A : NSA.Obj.El x → HX.Obj C} → ((i : NSA.Obj.El x) → Obj.Sub (A i)) → Obj.Sub (G := G) (kx := kx) (C := C) (Obj.pi (I := x) fun i => A i)) (legal_pi J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J) (β := fun i x => Obj) (Plot.asLegal (α := fun i => Obj) a J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => NSA.Obj.El ↑J) (legal_ieval_const r J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x => NSA.Obj.El ↑J_1) (legal_ieval_const r_1 J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_3) (β := fun i x => NSA.Obj.El ↑J_2) (legal_ieval_const r_2 J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_4) (β := fun i x => NSA.Obj.El ↑J_3) (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (x := fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))) (plot_proof (p := fun i => Scale.Small G (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i)))))) fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x_5 => NSA.Obj.El (x (ieval r (ieval r_1 x_5))) → HX.Obj C) (Plot.asLegal (α := fun i => NSA.Obj.El (x (ieval r (ieval r_1 i))) → HX.Obj C) a_2 J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_3) (β := fun i x => NSA.Obj.El ↑J_2) (legal_ieval_const r_2 J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_4) (β := fun i x => NSA.Obj.El ↑J_3) (legal_ieval_const r_3 J_4) (plot_id J_4))))) (x := fun i i_1 => ite (i_1 ∈ x_4 i) (h := Classical.propDecidable (i_1 ∈ x_4 i)) ⊥ ⊤) (plot_fun (α := fun i => NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i)))))) (β := fun i x => Obj.Sub (x_2 (ieval r_2 (ieval r_3 i)) x)) fun J_5 r_4 x_5 a_5 => @plot_ite _ (fun i => Obj.Sub (x_2 (ieval r_2 (ieval r_3 (ieval r_4 i))) (x_5 i))) _ _ (fun i => Membership.mem (γ := NSA.Obj.El (IPred (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))))) (x_4 (ieval r_4 i)) (x_5 i)) (fun i => Classical.propDecidable (Membership.mem (γ := NSA.Obj.El (IPred (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))))) (x_4 (ieval r_4 i)) (x_5 i))) _ _ (Plot.app (α := fun i => Hy Prop) (β := fun i x => Prop) (f := fun x => Truth) (legal_truth J_5) (Plot.app (α := fun i => NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i))))))) (β := fun i x => NSA.Obj.El (fixed Prop)) (Plot.app (α := fun i => NSA.Obj.El (Arr (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) (fixed Prop))) (β := fun i x_6 => NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) → NSA.Obj.El (fixed Prop)) (Plot.app (α := fun i => Obj) (β := fun i x_6 => NSA.Obj.El (Arr (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3
  (ieval r_4 i)))))) x_6) → NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) → NSA.Obj.El x_6) (Plot.app (α := fun i => Obj) (β := fun i x => (B : Obj.{0}) → NSA.Obj.El (Arr x B) → NSA.Obj.El x → NSA.Obj.El B) (legal_ieval J_5) (Plot.app (α := fun i => NSA.Obj.El ↑J) (β := fun i x => Obj) (Plot.asLegal (α := fun i => Obj) a J_5) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => NSA.Obj.El ↑J) (legal_ieval_const r J_5) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x => NSA.Obj.El ↑J_1) (legal_ieval_const r_1 J_5) (Plot.app (α := fun i => NSA.Obj.El ↑J_3) (β := fun i x => NSA.Obj.El ↑J_2) (legal_ieval_const r_2 J_5) (Plot.app (α := fun i => NSA.Obj.El ↑J_4) (β := fun i x => NSA.Obj.El ↑J_3) (legal_ieval_const r_3 J_5) (Plot.app (α := fun i => NSA.Obj.El ↑J_5) (β := fun i x => NSA.Obj.El ↑J_4) (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (legal_auto (fixed Prop) J_5)) (Plot.app (α := fun i => NSA.Obj.El ↑J_4) (β := fun i x_6 => NSA.Obj.El (IPred (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 x_6))))))) (Plot.asLegal (α := fun i => NSA.Obj.El (IPred (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))))) a_4 J_5) (Plot.app (α := fun i => NSA.Obj.El ↑J_5) (β := fun i x => NSA.Obj.El ↑J_4) (legal_ieval_const r_4 J_5) (plot_id J_5)))) a_5)) (Plot.app (α := fun i => HX.Obj C) (β := fun i => Obj.Sub) (legal_bot J_5) (Plot.app (α := fun i => NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i))))))) (β := fun i x => HX.Obj C) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x_6 => NSA.Obj.El (x (ieval r (ieval r_1 x_6))) → HX.Obj C) (Plot.asLegal (α := fun i => NSA.Obj.El (x (ieval r (ieval r_1 i))) → HX.Obj C) a_2 J_5) (Plot.app (α := fun i => NSA.Obj.El ↑J_3) (β := fun i x => NSA.Obj.El ↑J_2) (legal_ieval_const r_2 J_5) (Plot.app (α := fun i => NSA.Obj.El ↑J_4) (β := fun i x => NSA.Obj.El ↑J_3) (legal_ieval_const r_3 J_5) (Plot.app (α := fun i => NSA.Obj.El ↑J_5) (β := fun i x => NSA.Obj.El ↑J_4) (legal_ieval_const r_4 J_5) (plot_id J_5))))) a_5)) (Plot.app (α := fun i => HX.Obj C) (β := fun i => Obj.Sub) (legal_top J_5) (Plot.app (α := fun i => NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i))))))) (β := fun i x => HX.Obj C) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x_6 => NSA.Obj.El (x (ieval r (ieval r_1 x_6))) → HX.Obj C) (Plot.asLegal (α := fun i => NSA.Obj.El (x (ieval r (ieval r_1 i))) → HX.Obj C) a_2 J_5) (Plot.app (α := fun i => NSA.Obj.El ↑J_3) (β := fun i x => NSA.Obj.El ↑J_2) (legal_ieval_const r_2 J_5) (Plot.app (α := fun i => NSA.Obj.El ↑J_4) (β := fun i x => NSA.Obj.El ↑J_3) (legal_ieval_const r_3 J_5) (Plot.app (α := fun i => NSA.Obj.El ↑J_5) (β := fun i x => NSA.Obj.El ↑J_4) (legal_ieval_const r_4 J_5) (plot_id J_5))))) a_5))))
theorem legal_fragment : Legal (@fragment G kx C) := by unfold fragment; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 =>
                                                          Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J_4) (Plot.app (Plot.app (Plot.app (Obj.legal_pi J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4)
                                                          (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2
                                                          (ieval r_3 i))))) (plot_fun fun J_5 r_4 x_5 a => Plot.app (Plot.app (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app
                                                          (legal_ieval_const r_4 J_5) (plot_id J_5))))) a))) (Plot.app (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                          (plot_id J_4)))) a_4)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_eval J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app
                                                          (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2
                                                          (ieval r_3 i))))) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) a_4)) (Plot.app (Plot.app (Plot.app
  (Plot.app (Plot.app (legal_tail J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))))
  (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) (Plot.app (Plot.asLegal a_3 J_4) (Plot.app
  (legal_ieval_const r_3 J_4) (plot_id J_4)))) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type) × ρ.2) (fun ρ => ρ.1.2 → Prop) (fun ρ => before₀ ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2)
  (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type) (legal_auto Transfer.Prog.empty J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4)
  (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) a_4)))

theorem tail_fullP : T.tail fullP = ⊥ := by simp [tail]
theorem tail_emptyP (hA : Legal A) : T.tail emptyP = T := by
  simp [tail,pi_top hA]

theorem tail_le (p : IPred I) : T.tail p ≤ T := inf_le_left

theorem fragment_mono {T W : (Πₕ i, A i).Sub} (h : T ≤ W) (i : I) :
    T.fragment i ≤ W.fragment i :=
  (Hom.eval _ i).image_mono (inf_le_inf h le_rfl)

theorem mem_tail {p : IPred I} {x : (Πₕ i, A i).El ⊤} (hA : Legal A) :
    x ∈ₕ T.tail p ↔ x ∈ₕ T ∧ ∀ i ∈ p, x.eval i = 0 := by
  open Classical in have p4hU : Legal (fun i => if i ∈ p then (⊥ : (A i).Sub) else ⊤) := fun I_1 => plot_fun fun J r x a => plot_ite (Plot.app (legal_truth J) (Plot.app (legal_ieval_const p J) a :) :) (Plot.app (legal_bot J) (Plot.app
                      (hA J) a :) :) (Plot.app (legal_top J) (Plot.app (hA J) a :) :)
  simp (disch := (try unfold autoParam); with_unfolding_all first | apply hA | apply p4hU) [tail]
  congr! with i
  split <;> simp [*]

theorem tail_plus (i : I) (p : IPred I) (hA : Legal A) :
    T.tail (plus i p) = T.tail p ⊓ (Hom.eval _ i).ker := by
  ext
  have p4l_1 : Legal A := id fun I => hA I
  simp (disch := assumption) [mem_tail,or_imp,forall_and]
  tauto

theorem inject_tail_pi (U : ∀ i, (A i).Sub) (i : I)
    (hA : Legal A) (hU : Legal U) :
    (Hom.single A i).image (U i) ≤ (pi U).tail (before i) := by
  rw [Hom.image_le_iff]
  intro x hx
  exact (mem_tail (hA := by exact fun I => hA I) ..).mpr ⟨(Hom.single_mem_pi (hA := by exact fun I => hA I) (hU := by exact fun I => hU I) ..).mpr hx,
    fun j hj => Hom.eval_single_of_ne (hA := by exact fun I => hA I) (by rintro rfl; simp at hj)⟩

theorem fragment_pi (U : ∀ i, (A i).Sub) (i : I)
    (hA : Legal A) (hU : Legal U) :
    (pi U).fragment i = U i := by
  apply le_antisymm
  · exact le_trans ((Hom.eval _ i).image_mono (tail_le ..)) (Hom.image_eval_pi (hA := by exact fun I => hA I) (hU := by exact fun I => hU I) ..).le
  · have h := (Hom.eval _ i).image_mono (inject_tail_pi (hA := by exact fun I => hA I) (hU := by exact fun I => hU I) U i)
    have e : (Hom.eval A i).comp (Hom.single A i) = Hom.id _ := by
      ext; (rename_i p4_1 p4_2; exact of_eq_true (Eq.trans (congr (congrArg Eq (Eq.trans (Hom.comp_apply (Hom.eval A i) (Hom.single A i) p4_2) (Hom.eval_single_self (id fun I => hA I)))) (Hom.id_apply p4_2)) (eq_self p4_2)))
    rwa [←Hom.image_comp,e,Hom.id_image] at h
