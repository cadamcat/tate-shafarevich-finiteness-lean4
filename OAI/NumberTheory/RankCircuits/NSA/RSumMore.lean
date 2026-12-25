-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.RSum

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

open HMeasure Growth Classical

/-!
# Splitting and reindexing residue sums
-/

variable {I : Obj.{u}} {J : Obj.{v}} {G : Scale}

namespace HFinset

def filter (p : IPred I) (s : HFinset I) : HFinset I := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × ((delta% ρ.2) → Prop)) × Finset (delta% (delta% ρ.1).2)) (fun ρ => Finset (delta% (delta% (delta% ρ.1).1).2)) (fun ρ =>
  Finset.filter (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u) × ((delta% ρ.2) → Prop)) (fun ρ => Finset (delta% (delta% ρ.1).2)) (HFinset I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u)
  (fun ρ => (delta% ρ.2) → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) p) s) (HFinset I) (by
                                                            (set_option backward.isDefEq.respectTransparency false in
                                                             have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q19 := (fun (q4 : Reidx q1)
                                                               (q5 : (i : ShelfModel.Sample) → Finset (q2 (q4.run i))) (q6 : Rep q4.stage s q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _
                                                               (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                                               (fixed Prop) _ (fun i => Prop) q7 (@Transfer.tr_std q4.stage Type Prop) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q18 := (fun
                                                               (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → q2 (q4.run (q10.run i)) → Prop) (q12 : Rep q10.stage p q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type u)
                                                               (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :);
                                                               have q14 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ p _ q11 q13 q12 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) (HFinset I) _ s _
                                                               (fun i => q5 (q10.run i)) q14 (Rep.reidx q6 q10) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q13 :); have q17 := (@Transfer.Prog.fits q10.stage
                                                               ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Prop)) × Finset ρ.1.2) (fun ρ => Finset ρ.1.1.2) (fun ρ => Finset.filter ρ.1.2 ρ.2) (Transfer.Prog.push
                                                               ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Prop)) (fun ρ => Finset ρ.1.2) (HFinset I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Prop) (IPred I)
                                                               (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) p) s) (HFinset I) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run
                                                               (q10.run i))⟩, q11 i⟩, q5 (q10.run i)⟩) q15 q16 :); (Transfer.doneBase q10.stage _ q17 :) :); (Transfer.discharge _ _ (IPred I) _ _ q9 q18 :) :); (Transfer.discharge _ _
                                                               (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q19 :) :);
                                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q21 :)
                                                             exact Transfer.doneClose _ _ q23))

def ofPred (p : IPred I) [h : HFinite (ISub p)] : HFinset I :=
  Transfer.Prog.read { ρ : (ρ : (_ : PUnit.{1}) × Type u) × ((delta% ρ.2) → Prop) // Finite (Subtype (delta% ρ.2)) } (fun (ρ : { ρ : (ρ : (_ : PUnit.{1}) × Type u) × ((delta% ρ.2) → Prop) // Finite (Subtype (delta% ρ.2)) }) => Finset
    (delta% (delta% (delta% ρ.1).1).2)) (fun (ρ : { ρ : (ρ : (_ : PUnit.{1}) × Type u) × ((delta% ρ.2) → Prop) // Finite (Subtype (delta% ρ.2)) }) => Set.Finite.toFinset (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact @Subtype.property ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Prop)) (fun ρ => Finite
         (Subtype ρ.2)) hpb0))) : ∀ (ρ : { ρ : (ρ : (_ : PUnit.{1}) × Type u) × ((delta% ρ.2) → Prop) // Finite (Subtype (delta% ρ.2)) }), Set.Finite {i : (delta% (delta% (delta% ρ.1).1).2) | (delta% (delta% ρ.1).2) i}) ρ)) (Transfer.Prog.assumeProof ((ρ : (_ : PUnit.{1}) × Type u) × ((delta% ρ.2) → Prop)) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type u) × ((delta% ρ.2) → Prop)) => Finite (Subtype (delta% ρ.2))) (HFinite (ISub p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun (ρ : (_ : PUnit.{1}) × Type u) => (delta% ρ.2) → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) p) h) (HFinset I) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q4 (@Transfer.tr_std q1 Type Prop) :);
         have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q21 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → Prop) (q9 : Rep q7.stage p q8) => have q10 := (Transfer.Prog.models_push _
         (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop)
         (IPred I) _ p _ q8 q10 q9 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ (ISub p) _ (fun i => Subtype
         (q8 i)) (@Transfer.Prog.models_empty q7.stage) q12 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q13 :); have q19 := (fun (q15 : Reidx q7.stage) (q16 : ∀ (i : ShelfModel.Sample), Finite (Subtype (q8
         (q15.run i)))) => have q17 := (@Transfer.Prog.models_assumeProof q15.stage ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Prop)) (fun ρ => Finite (Subtype ρ.2)) _ (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Prop)
         (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) p) h (fun i => ⟨⟨PUnit.unit, q2 (q7.run (q15.run i))⟩, q8 (q15.run i)⟩) q16 (@Transfer.Prog.models_push _ _ _ _ _ p _ _
         (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ I _ (Rep.reidx q3 q7) q15)) (@Rep.reidx _ _ _ p q8 q9 q15)) :); have q18 := (Transfer.Prog.fits _ (fun ρ => Finset ρ.1.1.2)
         (fun ρ => Set.Finite.toFinset (have this := ρ.2; this)) _ (HFinset I) _ q17 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ I _
         (Rep.reidx q3 q7) q15))) :); (Transfer.doneBase q15.stage _ q18 :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_fact (IsHFinite (ISub p)) _ q14) q19 :) :); (Transfer.discharge _ _ (IPred I) _ _ q6 q21 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q22 :)
       exact Transfer.doneClose _ _ q24))

@[simp] theorem mem_ofPred {p : IPred I} [HFinite (ISub p)] {i : I} :
    i ∈ ofPred p ↔ i ∈ p := by (suffices q0 : ∀ {I : Type u} {p : I → Prop} [inst : Finite (Subtype p)] {i : I}, i ∈ Set.Finite.toFinset (ofPred._proof_1 ⟨⟨⟨PUnit.unit, I⟩, p⟩, inst⟩) ↔ p i from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   rename_i qi1
                                   let q4 := GermKit.U.standard (Type u)
                                   let q38 := Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) q4 Transfer.Prog.empty I) p
                                   have q46 := fun (q22 : ShelfModel.Stage) => have q44 := (fun (q23 : ShelfModel.Sample → Type u) (q24 : Rep q22 I q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ q23
                                     (@Transfer.Prog.models_empty q22) q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q25 (@Transfer.tr_std q22 Type Prop) :);
                                     have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :); have q43 := (fun (q28 : Reidx q22) (q29 : (i : ShelfModel.Sample) → q23 (q28.run i) → Prop) (q30 : Rep q28.stage p q29) =>
                                     have q31 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q23 (q28.run i)) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx q24 q28) :); have q32 := (Transfer.Prog.models_push _
                                     (fun ρ => ρ.2 → Prop) (IPred I) _ p _ q29 q31 q30 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _
                                     (ISub p) _ (fun i => Subtype (q29 i)) (@Transfer.Prog.models_empty q28.stage) q33 :); have q35 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q34 :); have q41 := (fun (q36 : Reidx q28.stage)
                                     (q37 : ∀ (i : ShelfModel.Sample), Finite (Subtype (q29 (q36.run i)))) => have q39 := (@Transfer.Prog.models_assumeProof q36.stage ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Prop)) (fun ρ => Finite
                                     (Subtype ρ.2)) _ q38 qi1 (fun i => ⟨⟨PUnit.unit, q23 (q28.run (q36.run i))⟩, q29 (q36.run i)⟩) q37 (@Transfer.Prog.models_push _ _ _ _ _ p _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ I _ _
                                     (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ I _ (Rep.reidx q24 q28) q36)) (@Rep.reidx _ _ _ p q29 q30 q36)) :); have q40 := (Transfer.Prog.fits _ (fun ρ => Finset ρ.1.1.2) (fun ρ =>
                                     Set.Finite.toFinset (have this := ρ.2; this)) _ (HFinset I) _ q39 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ I _ _ (@Transfer.Prog.models_empty _)
                                     (@Rep.reidx _ q4 _ I _ (Rep.reidx q24 q28) q36))) :); (Transfer.doneBase q36.stage _ q40 :) :); (Transfer.dischargeProof _ _ _ qi1 _ (Transfer.tr_fact (IsHFinite (ISub p)) _ q35) q41 :) :);
                                     (Transfer.discharge _ _ (IPred I) _ _ q27 q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 (Type (u + 1)) (Type u)) q44 :)
                                   have q70 := fun (q1 : ShelfModel.Stage) => have q68 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ q2
                                     (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q5 (@Transfer.tr_std q1 Type Prop) :);
                                     have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q67 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → Prop) (q10 : Rep q8.stage p q9) =>
                                     have q11 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q12 := (Transfer.Prog.models_push _
                                     (fun ρ => ρ.2 → Prop) (IPred I) _ p _ q9 q11 q10 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _
                                     (ISub p) _ (fun i => Subtype (q9 i)) (@Transfer.Prog.models_empty q8.stage) q13 :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q14 :); have q65 := (fun (q16 : Reidx q8.stage)
                                     (q17 : ∀ (i : ShelfModel.Sample), Finite (Subtype (q9 (q16.run i)))) => have q63 := (fun (q18 : Reidx q16.stage) (q19 : (i : ShelfModel.Sample) → q2 (q8.run (q16.run (q18.run i))))
                                     (q20 : Rep q18.stage i q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q8.run (q16.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx
                                     (Rep.reidx (Rep.reidx q3 q8) q16) q18) :); have q48 := (fun (q47 : ShelfModel.Sample) => q17 (q18.run q47) :); have q49 := (@Transfer.Prog.models_assumeProof q18.stage
                                     ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Prop)) (fun ρ => Finite (Subtype ρ.2)) _ q38 qi1 (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q16.run (q18.run i)))⟩, q9 (q16.run (q18.run i))⟩) q48
                                     (@Transfer.Prog.models_push _ _ _ _ _ p _ _ q21 (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p q9 q10 q16) q18)) :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q46) _ q49 :);
                                     have q51 := (@Transfer.Prog.models_push q18.stage ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) q4 Transfer.Prog.empty I) (ofPred p)
                                     (fun i => ⟨PUnit.unit, q2 (q8.run (q16.run (q18.run i)))⟩) (fun (x32 : ShelfModel.Sample) => @Set.Finite.toFinset (q2 (q8.run (q16.run (q18.run x32)))) ({i | q9 (q16.run (q18.run x32)) i})
                                     (have this : @Set.Finite (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u) => ρ.2 → Prop) (fun (ρ : @Sigma
                                        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u) => ρ.2 → Prop) => Finite (@Subtype ρ.1.2 ρ.2)) (@Sigma.mk (@Sigma PUnit.{1} fun
                                        (ρ : PUnit.{1}) => Type u) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u) => ρ.2 → Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type u) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run
                                        (@Reidx.stage q1 q8) q16 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q16) q18 x32))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q16 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q16) q18 x32)))) (q17
                                        (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q16) q18 x32))).1.1.2 (@Set.ofPred (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                        Type u) => ρ.2 → Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u) => ρ.2 → Prop) => Finite (@Subtype ρ.1.2 ρ.2))
                                        (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u) => ρ.2 → Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type u) PUnit.unit (q2
                                        (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q16 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q16) q18 x32))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q16 (@Reidx.run (@Reidx.stage
                                        (@Reidx.stage q1 q8) q16) q18 x32)))) (q17 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q16) q18 x32))).1.1.2 fun (i : (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u) fun
                                        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u) => ρ.2 → Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u) =>
                                        ρ.2 → Prop) => Finite (@Subtype ρ.1.2 ρ.2)) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u) => ρ.2 → Prop)
                                        (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type u) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q16 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q16) q18 x32))))) (q9
                                        (@Reidx.run (@Reidx.stage q1 q8) q16 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q16) q18 x32)))) (q17 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q16) q18 x32))).1.1.2) => (@Subtype.mk (@Sigma
                                        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u) => ρ.2 → Prop) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u) fun
                                        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u) => ρ.2 → Prop) => Finite (@Subtype ρ.1.2 ρ.2)) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u) (fun (ρ : @Sigma PUnit.{1} fun
                                        (ρ : PUnit.{1}) => Type u) => ρ.2 → Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type u) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q16 (@Reidx.run (@Reidx.stage
                                        (@Reidx.stage q1 q8) q16) q18 x32))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q16 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q16) q18 x32)))) (q17 (@Reidx.run (@Reidx.stage
                                        (@Reidx.stage q1 q8) q16) q18 x32))).1.2 i) := (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u) => ρ.2 → Prop) (fun
                                        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u) => ρ.2 → Prop) => Finite (@Subtype ρ.1.2 ρ.2)) (@Sigma.mk (@Sigma PUnit.{1} fun
                                        (ρ : PUnit.{1}) => Type u) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u) => ρ.2 → Prop) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type u) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run
                                        (@Reidx.stage q1 q8) q16 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q16) q18 x32))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q16 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q16) q18 x32)))) (q17
                                        (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q16) q18 x32))).2; this)) q21 q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q19 q51 q20 :);
                                     have q53 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q21
                                     (@Transfer.tr_std q18.stage Type Prop) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed Prop)) _ p _ (fun i => q9 (q16.run (q18.run i))) q54 (Rep.reidx
                                     (Rep.reidx q10 q16) q18) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q19 q55 q20 :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I
                                     (fixed Prop) p i) _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval p i) _ (fun i => q9 (q16.run (q18.run i)) (q19 i))
                                     (@Transfer.Prog.models_empty q18.stage) q57 :); have q59 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q58 :); have q61 := (fun (q60 : ShelfModel.Sample) => @q0 _ _ (q17 (q18.run q60)) (q19 q60) :);
                                     have q62 := (Transfer.finish _ _ (Transfer.tr_iff _ (i ∈ p) _ _ q53 q59) q61 :); (Transfer.doneBase q18.stage _ q62 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q8) q16) q63 :) :);
                                     (Transfer.dischargeProof _ _ _ qi1 _ (Transfer.tr_fact (IsHFinite (ISub p)) _ q15) q65 :) :); (Transfer.discharge _ _ (IPred I) _ _ q7 q67 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q68 :)
                                   exact Transfer.doneClose _ _ q70); rename_i qc0; clear I mem_ofPred p qc0 i; intro I p _ i); simp

@[simp] theorem mem_filter {p : IPred I} {s : HFinset I} {i : I} :
    i ∈ filter p s ↔ i ∈ s ∧ i ∈ p := by (suffices q0 : ∀ {I : Type u} {p : I → Prop} {s : Finset I} {i : I}, i ∈ Finset.filter p s ↔ i ∈ s ∧ p i from (by
                                             set_option backward.isDefEq.respectTransparency false in
                                             let q13 := HFinset I
                                             have q40 := fun (q18 : ShelfModel.Stage) => have q38 := (fun (q19 : ShelfModel.Sample → Type u) (q20 : Rep q18 I q19) => have q36 := (fun (q21 : Reidx q18) (q22 : (i : ShelfModel.Sample) → Finset
                                               (q19 (q21.run i))) (q23 : Rep q21.stage s q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q19 (q21.run i))
                                               (@Transfer.Prog.models_empty q21.stage) (Rep.reidx q20 q21) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q24
                                               (@Transfer.tr_std q21.stage Type Prop) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q25 :); have q35 := (fun (q27 : Reidx q21.stage)
                                               (q28 : (i : ShelfModel.Sample) → q19 (q21.run (q27.run i)) → Prop) (q29 : Rep q27.stage p q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _
                                               (fun i => q19 (q21.run (q27.run i))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx q20 q21) q27) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop)
                                               (IPred I) _ p _ q28 q30 q29 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) q13 _ s _ (fun i => q22 (q27.run i)) q31 (Rep.reidx q23 q27) :);
                                               have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q30 :); have q34 := (@Transfer.Prog.fits q27.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Prop)) × Finset ρ.1.2)
                                               (fun ρ => Finset ρ.1.1.2) (fun ρ => Finset.filter ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Prop)) (fun ρ => Finset ρ.1.2) q13 (Transfer.Prog.push
                                               ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) p) s) q13 (fun i =>
                                               ⟨⟨⟨PUnit.unit, q19 (q21.run (q27.run i))⟩, q28 i⟩, q22 (q27.run i)⟩) q32 q33 :); (Transfer.doneBase q27.stage _ q34 :) :); (Transfer.discharge _ _ (IPred I) _ _ q26 q35 :) :);
                                               (Transfer.discharge _ _ q13 _ _ (@Transfer.Prog.rep_readType q18 _ _ _ _ (@Transfer.Prog.models_push q18 (PUnit.{1}) _ _ _ I _ q19 (@Transfer.Prog.models_empty q18) q20)) q36 :) :);
                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 (Type (u + 1)) (Type u)) q38 :)
                                             have q68 := fun (q1 : ShelfModel.Stage) => have q66 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
                                               (Type u)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q4
                                               (@Transfer.tr_std q1 Type Prop) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q65 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2
                                               (q7.run i) → Prop) (q9 : Rep q7.stage p q8) => have q63 := (fun (q10 : Reidx q7.stage) (q11 : (i : ShelfModel.Sample) → Finset (q2 (q7.run (q10.run i)))) (q12 : Rep q10.stage s q11) =>
                                               have q61 := (fun (q14 : Reidx q10.stage) (q15 : (i : ShelfModel.Sample) → q2 (q7.run (q10.run (q14.run i)))) (q16 : Rep q14.stage i q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ =>
                                               Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q7.run (q10.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q10) q14) :);
                                               have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ p _ (fun i => q8 (q10.run (q14.run i))) q17 (Rep.reidx (Rep.reidx q9 q10) q14) :);
                                               have q42 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) q13 _ s _ (fun i => q11 (q14.run i)) q41 (Rep.reidx q12 q14) :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _
                                               (Transfer.doneClose _ _ q40) _ q42 :); have q44 := (@Transfer.Prog.models_push q14.stage ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) q13 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u)
                                               (GermKit.U.standard (Type u)) Transfer.Prog.empty I) (filter p s) (fun i => ⟨PUnit.unit, q2 (q7.run (q10.run (q14.run i)))⟩) (fun i => Finset.filter (q8 (q10.run (q14.run i))) (q11
                                               (q14.run i))) q17 q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q15 q44 q16 :); have q46 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q45 :);
                                               have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q17 (@Transfer.tr_std q14.stage Type Prop) :);
                                               have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed Prop)) _ p _ (fun i => q8 (q10.run (q14.run i))) q47 (Rep.reidx (Rep.reidx q9 q10) q14) :);
                                               have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q15 q48 q16 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed Prop) p i) _ q49 :);
                                               have q51 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval p i) _ (fun i => q8 (q10.run (q14.run i)) (q15 i)) (@Transfer.Prog.models_empty q14.stage) q50 :);
                                               have q52 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q13 _ s _ (fun i => q11 (q14.run i)) q17
                                               (Rep.reidx q12 q14) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q15 q53 q16 :); have q55 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q54 :);
                                               have q56 := (Transfer.tr_iff _ _ _ _ q46 (Transfer.tr_and _ (i ∈ p) _ _ q55 q52) :); have q59 := (fun (q57 : ShelfModel.Sample) => @q0 (q2 (q7.run (q10.run (q14.run q57)))) (q8 (q10.run
                                               (q14.run q57))) (q11 (q14.run q57)) (q15 q57) :); (Transfer.doneBase q14.stage _ (Transfer.finish _ _ q56 q59) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q7) q10) q61 :) :);
                                               (Transfer.discharge _ _ q13 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _)
                                               (@Rep.reidx q1 _ _ I q2 q3 q7))) q63 :) :); (Transfer.discharge _ _ (IPred I) _ _ q6 q65 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q66 :)
                                             exact Transfer.doneClose _ _ q68); clear I mem_filter p s i; intro I p s i); simp

@[simp] theorem mem_union {s t : HFinset I} {i : I} :
    i ∈ s ∪ t ↔ i ∈ s ∨ i ∈ t := by (suffices q0 : ∀ {I : Type u} {s t : Finset I} {i : I}, i ∈ s ∪ t ↔ i ∈ s ∨ i ∈ t from (by
                                        set_option backward.isDefEq.respectTransparency false in
                                        have q38 := fun (q1 : ShelfModel.Stage) => have q36 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q34 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset (q2
                                          (q4.run i))) (q6 : Rep q4.stage s q5) => have q32 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Finset (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage t q8) => have q30 := (fun
                                          (q10 : Reidx q7.stage) (q11 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run (q10.run i)))) (q12 : Rep q10.stage i q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type u)
                                          (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run (q7.run (q10.run i)))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q10) :);
                                          have q14 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ (fun i => q5 (q7.run (q10.run i))) q13 (Rep.reidx (Rep.reidx q6 q7) q10) :); have q15 := (Transfer.Prog.models_push _
                                          (fun ρ => Finset ρ.1.2) (HFinset I) _ t _ (fun i => q8 (q10.run i)) q14 (Rep.reidx q9 q10) :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@instUnionEl._proof_1 I s t) _ q15 :);
                                          have q17 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ (s ∪ t) _ (fun i => q5 (q7.run (q10.run i)) ∪ q8 (q10.run i)) q13 q16 :); have q18 := (Transfer.Prog.models_push _
                                          (fun ρ => ρ.1.2) I _ i _ q11 q17 q12 :); have q19 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q11 q14 q12 :);
                                          have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ t _ (fun i => q8 (q10.run i)) q13
                                          (Rep.reidx q9 q10) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q11 q22 q12 :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q23 :);
                                          have q25 := (Transfer.tr_iff _ _ _ _ q19 (Transfer.tr_or _ _ _ _ q21 q24) :); have q28 := (fun (q26 : ShelfModel.Sample) => @q0 (q2 (q4.run (q7.run (q10.run q26)))) (q5 (q7.run (q10.run q26))) (q8
                                          (q10.run q26)) (q11 q26) :); (Transfer.doneBase q10.stage _ (Transfer.finish _ _ q25 q28) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q4) q7) q30 :) :); (Transfer.discharge _ _
                                          (HFinset I) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ I q2 q3 q4))) q32 :) :);
                                          (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q34 :) :);
                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q36 :)
                                        exact Transfer.doneClose _ _ q38); clear I mem_union s t i; intro I s t i); simp

@[simp] theorem mem_inter {s t : HFinset I} {i : I} :
    i ∈ s ∩ t ↔ i ∈ s ∧ i ∈ t := by (suffices q0 : ∀ {I : Type u} {s t : Finset I} {i : I}, i ∈ s ∩ t ↔ i ∈ s ∧ i ∈ t from (by
                                        set_option backward.isDefEq.respectTransparency false in
                                        have q38 := fun (q1 : ShelfModel.Stage) => have q36 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q34 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset (q2
                                          (q4.run i))) (q6 : Rep q4.stage s q5) => have q32 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Finset (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage t q8) => have q30 := (fun
                                          (q10 : Reidx q7.stage) (q11 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run (q10.run i)))) (q12 : Rep q10.stage i q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type u)
                                          (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run (q7.run (q10.run i)))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q10) :);
                                          have q14 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ (fun i => q5 (q7.run (q10.run i))) q13 (Rep.reidx (Rep.reidx q6 q7) q10) :); have q15 := (Transfer.Prog.models_push _
                                          (fun ρ => Finset ρ.1.2) (HFinset I) _ t _ (fun i => q8 (q10.run i)) q14 (Rep.reidx q9 q10) :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInterEl._proof_1 I s t) _ q15 :);
                                          have q17 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ (s ∩ t) _ (fun i => q5 (q7.run (q10.run i)) ∩ q8 (q10.run i)) q13 q16 :); have q18 := (Transfer.Prog.models_push _
                                          (fun ρ => ρ.1.2) I _ i _ q11 q17 q12 :); have q19 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q11 q14 q12 :);
                                          have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ t _ (fun i => q8 (q10.run i)) q13
                                          (Rep.reidx q9 q10) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q11 q22 q12 :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q23 :);
                                          have q25 := (Transfer.tr_iff _ _ _ _ q19 (Transfer.tr_and _ _ _ _ q21 q24) :); have q28 := (fun (q26 : ShelfModel.Sample) => @q0 (q2 (q4.run (q7.run (q10.run q26)))) (q5 (q7.run (q10.run q26))) (q8
                                          (q10.run q26)) (q11 q26) :); (Transfer.doneBase q10.stage _ (Transfer.finish _ _ q25 q28) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q4) q7) q30 :) :); (Transfer.discharge _ _
                                          (HFinset I) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ I q2 q3 q4))) q32 :) :);
                                          (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q34 :) :);
                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q36 :)
                                        exact Transfer.doneClose _ _ q38); clear I mem_inter s t i; intro I s t i); simp

@[simp] theorem mem_sdiff {s t : HFinset I} {i : I} :
    i ∈ s \ t ↔ i ∈ s ∧ i ∉ t := by (suffices q0 : ∀ {I : Type u} {s t : Finset I} {i : I}, i ∈ s \ t ↔ i ∈ s ∧ i ∉ t from (by
                                        set_option backward.isDefEq.respectTransparency false in
                                        have q38 := fun (q1 : ShelfModel.Stage) => have q36 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q34 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset (q2
                                          (q4.run i))) (q6 : Rep q4.stage s q5) => have q32 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Finset (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage t q8) => have q30 := (fun
                                          (q10 : Reidx q7.stage) (q11 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run (q10.run i)))) (q12 : Rep q10.stage i q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type u)
                                          (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run (q7.run (q10.run i)))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q10) :);
                                          have q14 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ (fun i => q5 (q7.run (q10.run i))) q13 (Rep.reidx (Rep.reidx q6 q7) q10) :); have q15 := (Transfer.Prog.models_push _
                                          (fun ρ => Finset ρ.1.2) (HFinset I) _ t _ (fun i => q8 (q10.run i)) q14 (Rep.reidx q9 q10) :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSDiffEl._proof_1 I s t) _ q15 :);
                                          have q17 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ (s \ t) _ (fun i => q5 (q7.run (q10.run i)) \ q8 (q10.run i)) q13 q16 :); have q18 := (Transfer.Prog.models_push _
                                          (fun ρ => ρ.1.2) I _ i _ q11 q17 q12 :); have q19 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ t _
                                          (fun i => q8 (q10.run i)) q13 (Rep.reidx q9 q10) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q11 q20 q12 :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                          ρ.2 ∈ ρ.1.2) _ _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q11 q14 q12 :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q23 :);
                                          have q25 := (Transfer.tr_and _ _ _ _ q24 (Transfer.tr_not _ _ q22) :); have q28 := (fun (q26 : ShelfModel.Sample) => @q0 (q2 (q4.run (q7.run (q10.run q26)))) (q5 (q7.run (q10.run q26))) (q8
                                          (q10.run q26)) (q11 q26) :); have q29 := (Transfer.finish _ _ (Transfer.tr_iff _ _ _ _ q19 q25) q28 :); (Transfer.doneBase q10.stage _ q29 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx
                                          (Rep.reidx q3 q4) q7) q30 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _)
                                          (@Rep.reidx q1 _ _ I q2 q3 q4))) q32 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2
                                          (@Transfer.Prog.models_empty q1) q3)) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q36 :)
                                        exact Transfer.doneClose _ _ q38); clear I mem_sdiff s t i; intro I s t i); simp

end HFinset

theorem Legal.extend_on {k : I → J} (h : Legal k) (p : IPred I) [Testable (ISub p)] :
    ∃ f : I ⟶ᵢ J, ∀ i ∈ p, f i = k i := by
  obtain ⟨g,hg⟩ := Legal.internal (f := fun i : ISub p => k (ival i)) (by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (h J_1) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Prop)) × Subtype ρ.2) (fun ρ =>
    ρ.1.1.2) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Prop) (IPred I)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) p) J_1) ‹Plot x›)))
  have ne := arr_nonempty k
  obtain ⟨f,hf⟩ : ∃ f : I ⟶ᵢ J, ∀ i (h : i ∈ p), f i = g (isub i h) := by
    (suffices q0 : ∀ {I : Type u} {J : Type v}, Nonempty (I → J) → ∀ (p : I → Prop) (g : Subtype p → J), ∃ (f : I → J), ∀ (i : I) (h : p i), f i = g ⟨i, isub._proof_1 ⟨⟨⟨⟨PUnit.unit, I⟩, p⟩, i⟩, h⟩⟩ from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := GermKit.U.standard (Type u)
        have q83 := fun (q1 : ShelfModel.Stage) => have q81 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q79 := (fun (q5 : ShelfModel.Sample → Type v) (q6 : Rep q1 J q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q8 :); have q77 := (fun (q10 : Reidx q1) (q11 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q10.run i) → q5 (q10.run i))) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2
          (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q12
          (@Transfer.tr_std q10.stage Type Prop) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q76 := (fun (q15 : Reidx q10.stage) (q16 : (i : ShelfModel.Sample) → q2 (q10.run (q15.run i)) → Prop)
          (q17 : Rep q15.stage p q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q10.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q10) q15) :);
          have q19 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ p _ q16 q18 q17 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ =>
          Type u) q4 _ (ISub p) _ (fun i => Subtype (q16 i)) (@Transfer.Prog.models_empty q15.stage) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q5 (q10.run
          (q15.run i))) q21 (Rep.reidx (Rep.reidx q6 q10) q15) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :); have q74 := (fun (q24 : Reidx q15.stage) (q25 : (i : ShelfModel.Sample) → Subtype (q16
          (q24.run i)) → q5 (q10.run (q15.run (q24.run i)))) (q26 : Rep q24.stage g q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q10.run (q15.run (q24.run i))))
          (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q15) q24) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q5 (q10.run (q15.run
          (q24.run i)))) q27 (Rep.reidx (Rep.reidx (Rep.reidx q6 q10) q15) q24) :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q28 :); have q68 := (fun (q30 : Obj.El (Arr I J)) (q31 : Reidx q24.stage)
          (q32 : (i : ShelfModel.Sample) → q2 (q10.run (q15.run (q24.run (q31.run i)))) → q5 (q10.run (q15.run (q24.run (q31.run i))))) (q33 : Rep q31.stage q30 q32) => have q34 := (Rep.reidx (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q10) q15) q24) q31 :); have q66 := (fun (q35 : Obj.El I) (q36 : Reidx q31.stage) (q37 : (i : ShelfModel.Sample) → q2 (q10.run (q15.run (q24.run (q31.run (q36.run i)))))) (q38 : Rep q36.stage q35 q37) =>
          have q39 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _ (fun i => q2 (q10.run (q15.run (q24.run (q31.run (q36.run i)))))) (@Transfer.Prog.models_empty q36.stage) (@Rep.reidx _ q4 _ I _ q34 q36) :);
          have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q39 (@Transfer.tr_std q36.stage Type Prop) :); have q41 := (Rep.reidx (@Rep.reidx _ _ _ p _
          (@Rep.reidx _ _ _ p q16 q17 q24) q31) q36 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed Prop)) _ p _ (fun i => q16 (q24.run (q31.run (q36.run i)))) q40 q41 :);
          have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q35 _ q37 q42 q38 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed Prop) p q35) _ q43 :); have q45 := (Transfer.Prog.models_push _
          (fun ρ => Prop) (fixed Prop) _ (ieval p q35) _ (fun i => q16 (q24.run (q31.run (q36.run i))) (q37 i)) (@Transfer.Prog.models_empty q36.stage) q44 :); have q46 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q45 :);
          have q64 := (fun (q47 : q35 ∈ p) (q48 : Reidx q36.stage) (q49 : ∀ (i : ShelfModel.Sample), q16 (q24.run (q31.run (q36.run (q48.run i)))) (q37 (q48.run i))) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ I _
          (fun i => q2 (q10.run (q15.run (q24.run (q31.run (q36.run (q48.run i))))))) (@Transfer.Prog.models_empty q48.stage) (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ q34 q36) q48) :); have q51 := (Rep.reidx (@Rep.reidx _ _ _ J _
          (@Rep.reidx _ _ _ J _ (Rep.reidx (Rep.reidx (Rep.reidx q6 q10) q15) q24) q31) q36) q48 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q5 (q10.run (q15.run (q24.run
          (q31.run (q36.run (q48.run i))))))) q50 q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I J) _ q30 _ (fun i => q32 (q36.run (q48.run i))) q52 (@Rep.reidx _ _ _ q30 _
          (@Rep.reidx _ _ _ q30 q32 q33 q36) q48) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q35 _ (fun i => q37 (q48.run i)) q53 (@Rep.reidx _ I _ q35 q37 q38 q48) :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 I J q30 q35) _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type u) q4 _ (ISub p) _ (fun i => Subtype (q16 (q24.run (q31.run (q36.run (q48.run i)))))) (@Transfer.Prog.models_empty q48.stage)
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ q50 (@Rep.reidx _ _ _ p _ q41 q48))) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i =>
          q5 (q10.run (q15.run (q24.run (q31.run (q36.run (q48.run i))))))) q56 q51 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (ISub p) J) _ g _ (fun i => q25 (q31.run (q36.run (q48.run i)))) q57
          (@Rep.reidx _ _ _ g _ (@Rep.reidx _ _ _ g _ (@Rep.reidx _ _ _ g q25 q26 q31) q36) q48) :); have q59 := (@Transfer.Prog.models_assumeProof q48.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Prop)) × ρ.1.2) (fun ρ => ρ.1.2 ρ.2)
          (q35 ∈ p) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Prop)) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type u) q4 Transfer.Prog.empty I) p) q35) q47 (fun i => ⟨⟨⟨PUnit.unit, q2 (q10.run (q15.run (q24.run (q31.run (q36.run (q48.run i))))))⟩, q16 (q24.run (q31.run (q36.run (q48.run i))))⟩, q37 (q48.run i)⟩) q49
          (@Transfer.Prog.models_push _ _ _ I _ q35 _ _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ q50 (@Rep.reidx _ _ _ p _ q41 q48)) (@Rep.reidx _ I _ q35 q37 q38 q48)) :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _
          (isub._proof_2 _ q47) _ q59 :); have q61 := (@Transfer.Prog.models_push q48.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (ISub p) (Transfer.Prog.push
          ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => ρ.1.2 → ρ.2) (Arr (ISub p) J) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type u) q4 Transfer.Prog.empty (ISub p)) J) g) (isub q35 q47) (fun i => ⟨⟨⟨PUnit.unit, Subtype (q16 (q24.run (q31.run (q36.run (q48.run i)))))⟩, q5 (q10.run (q15.run (q24.run (q31.run (q36.run (q48.run i))))))⟩, q25 (q31.run
          (q36.run (q48.run i)))⟩) (fun i => ⟨q37 (q48.run i), isub._proof_1 ⟨⟨⟨⟨PUnit.unit, q2 (q10.run (q15.run (q24.run (q31.run (q36.run (q48.run i))))))⟩, q16 (q24.run (q31.run (q36.run (q48.run i))))⟩, q37
          (q48.run i)⟩, q49 i⟩⟩) q58 q60 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (ISub p) J g (isub q35 q47)) _ q61 :); (Transfer.tr_eq _ _ (ieval q30 q35) (ieval g (isub q35 q47)) _ _ q55 q62 :) :);
          (@Transfer.tr_imp q36.stage (q35 ∈ p) (fun i => q16 (q24.run (q31.run (q36.run i))) (q37 i)) (fun h => ieval q30 q35 = ieval g (isub q35 h)) (fun i h => q32 (q36.run i) (q37 i) = q25 (q31.run (q36.run i)) ⟨q37 i, isub._proof_1
          ⟨⟨⟨⟨PUnit.unit, q2 (q10.run (q15.run (q24.run (q31.run (q36.run i)))))⟩, q16 (q24.run (q31.run (q36.run i)))⟩, q37 i⟩, h⟩⟩) q46 q64 :) :); (Transfer.tr_all _ _ (fun i => ∀ (h : i ∈ p), ieval q30 i = ieval g (isub i h))
          (fun i i_1 => ∀ (h : q16 (q24.run (q31.run i)) i_1), q32 i i_1 = q25 (q31.run i) ⟨i_1, isub._proof_1 ⟨⟨⟨⟨PUnit.unit, q2 (q10.run (q15.run (q24.run (q31.run i))))⟩, q16 (q24.run (q31.run i))⟩, i_1⟩, h⟩⟩) q34 q66 :) :);
          have q69 := (@Transfer.tr_ex q24.stage (Arr I J) (fun i => q2 (q10.run (q15.run (q24.run i))) → q5 (q10.run (q15.run (q24.run i)))) (fun f => ∀ (i : Obj.El I) (h : i ∈ p), ieval f i = ieval g (isub i h)) (fun i f => ∀ (i_1 : q2
          (q10.run (q15.run (q24.run i)))) (h : q16 (q24.run i) i_1), f i_1 = q25 i ⟨i_1, isub._proof_1 ⟨⟨⟨⟨PUnit.unit, q2 (q10.run (q15.run (q24.run i)))⟩, q16 (q24.run i)⟩, i_1⟩, h⟩⟩) q29 q68 :); have q72 := (fun
          (q70 : ShelfModel.Sample) => q0 (q11 (q15.run (q24.run q70))) (q16 (q24.run q70)) (q25 q70) :); (Transfer.doneBase q24.stage _ (Transfer.finish _ _ q69 q72) :) :); (Transfer.discharge _ _ (Arr (ISub p) J) _ _ q23 q74 :) :);
          (Transfer.discharge _ _ (IPred I) _ _ q14 q76 :) :); (Transfer.dischargeProof _ _ _ ne _ (Transfer.tr_nonempty (Arr I J) _ q9) q77 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) q79 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q81 :)
        exact Transfer.doneClose _ _ q83); rename_i qc0; clear I J extend_on k h p qc0 g hg ne; intro I J ne p g)
    exact ⟨fun i => if hi : p i then g ⟨i,hi⟩ else ne.some i,fun _ hi => dif_pos hi⟩
  exact ⟨f,fun i hi => by rw [hf i hi,← hg]; exact congrArg _ (ival_isub ..)⟩

namespace Scale



set_option maxHeartbeats 4000000 in
instance (s t : HFinset I) [G.Light s] [G.Light t] : G.Light (s ∪ t) := by
  have e : (HFinset.card (s ∪ t) : ℝˢ) ≤ HFinset.card s + HFinset.card t := by
    (suffices q0 : ∀ {I : Type u} (s t : Finset I), Nat.cast (Finset.card (s ∪ t)) ≤ HAdd.hAdd (α := ℝ) (Nat.cast (Finset.card s)) (Nat.cast (Finset.card t)) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q10 := @hnatCast._proof_1 ℝ Real.instNatCast (HFinset.card (s ∪ t))
        have q19 := @instAddHy._proof_1 ℝ Real.instAdd (hnatCast (HFinset.card s)) (hnatCast (HFinset.card t))
        have q20 := @hnatCast._proof_1 ℝ Real.instNatCast (HFinset.card s)
        have q24 := @hnatCast._proof_1 ℝ Real.instNatCast (HFinset.card t)
        have q41 := fun (q1 : ShelfModel.Stage) => have q39 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q37 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset (q2 (q4.run i))) (q6 : Rep q4.stage s q5) =>
          have q35 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Finset (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage t q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _
          (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ (fun i => q5 (q7.run i)) q11
          (Rep.reidx q6 q7) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) (HFinset I) _ t _ q8 q12 q9 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instUnionEl._proof_1 I s t) _ q13 :);
          have q15 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ (s ∪ t) _ (fun i => q5 (q7.run i) ∪ q8 i) q11 q14 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 I (s ∪ t)) _ q15 :);
          have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card (s ∪ t)) _ (fun i => Finset.card (q5 (q7.run i) ∪ q8 i)) (@Transfer.Prog.models_empty q7.stage) q16 :); have q18 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (HFinset.card (s ∪ t))) _ (fun i => Nat.cast (Finset.card (q5 (q7.run i) ∪ q8 i))) (@Transfer.Prog.models_empty q7.stage) (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q17) :);
          have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 I s) _ q12 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card s) _ (fun i => Finset.card (q5 (q7.run i)))
          (@Transfer.Prog.models_empty q7.stage) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (HFinset.card s)) _ (fun i => Nat.cast (Finset.card (q5 (q7.run i))))
          (@Transfer.Prog.models_empty q7.stage) (Transfer.Prog.rep_read _ _ _ _ _ q20 _ q22) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ t _ q8 q11 q9 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _
          (@HFinset.card._proof_1 I t) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card t) _ (fun i => Finset.card (q8 i)) (@Transfer.Prog.models_empty q7.stage) q26 :);
          have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (HFinset.card t)) _ (fun i => Nat.cast (Finset.card (q8 i))) q23 (Transfer.Prog.rep_read _ _ _ _ _ q24 _ q27) :); have q29 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (HFinset.card s) + hnatCast (HFinset.card t)) _ (fun i => Nat.cast (Finset.card (q5 (q7.run i))) + Nat.cast (Finset.card (q8 i))) q18 (Transfer.Prog.rep_read _ _ _ _ _ q19 _ q28) :);
          have q30 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q29 :); have q33 := (fun (q31 : ShelfModel.Sample) => @q0 (q2 (q4.run (q7.run q31))) (q5 (q7.run q31)) (q8 q31) :); (Transfer.doneBase q7.stage _
          (Transfer.finish _ _ q30 q33) :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _)
          (@Rep.reidx q1 _ _ I q2 q3 q4))) q35 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q37 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q39 :)
        exact Transfer.doneClose _ _ q41); rename_i qc1 qc0; clear I instLightUnionElHFinset s t qc1 qc0; intro I s t)
    exact_mod_cast Finset.card_union_le ..
  exact ⟨by (set_option backward.isDefEq.respectTransparency false in
             rename_i qi1 qi2
             let q2 : (Hy ℝ) := hnatCast (HFinset.card (s ∪ t))
             have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
             let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
             let q6 := Tropic.Step.one q5
             have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
             let q10 := Tropic.Step.two q5
             let q11 : (Hy ℝ) := hnatCast (HFinset.card s) + hnatCast (HFinset.card t)
             let q12 := Tropic.Op.sub q5 q2 q11
             let q13 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast (HFinset.card t))) (Tropic.fork q5 3 (fun h => hnatCast (HFinset.card s))
               (Tropic.fork q5 4 (fun h => q11) fun h => q12)) }
             have q14 := Tropic.spot_intro q5 q13 3 (hnatCast (HFinset.card s)) 11 rfl rfl
             have q15 := Tropic.spot_intro q5 q13 2 (hnatCast (HFinset.card t)) 11 rfl rfl
             have q16 := Tropic.Lin.radd _ _ _ _ q14 _ _ q15 _ _ (Tropic.spot_intro q5 q13 4 q11 11 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q11)
             have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 5 q12 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 4 q11 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q2 11 rfl rfl) (Tropic.Op.subRow q5 q2 q11)
             have q18 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17)
             have q26 := @Iff.mp _ (Tropic.Good q5 true true q12) (Tropic.Op.leSub q5 q2 q11) e
             have q27 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q13 5 q12 11 rfl rfl) q26
             have q37 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
             have q39 := fun (q1 : ¬Mod G q2) => have q24 := (fun (q19 : Tropic.Cmp q5 q10 q2 (hnatCast (HFinset.card s))) => have q20 := (Tropic.Step.cmp_link _ _ _ _ q19 (Tropic.Step.cmp_z q5 (v G) q2 q6 q1) :);
               have q21 := (Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ (Tropic.spot_intro q5 q13 0 q6 11 rfl rfl) (@light_mod _ _ _ qi1) q20 (Tropic.Mag.rootMark q5 (v G)) :); have q22 := (Tropic.Mag.weak _ _ _ _ _ _
               (Tropic.spot_intro q5 q13 1 q2 11 rfl rfl) _ _ q14 q19 (Tropic.Step.cmp_z q5 (v G) q2 q6 q1) (Tropic.Mag.twoMark q5 (v G)) :); have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q6 11 rfl rfl) _ _
               (Tropic.spot_intro q5 q13 1 q2 11 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q21 _ q22) (@Tropic.checked q5 q13 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q23 :) :); have q25 := (Tropic.Lin.plus q5 q13 true q2 (Tropic.Pack.plus
               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
               (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) q18 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q14 q24) :);
               have q31 := (fun (q29 : Tropic.Good q5 true true q2) => have q30 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (HFinset.card (s ∪ t))) q29 :); (Tropic.Step.cmp_z q5 (v G) q2 q6 q1 q30 :) :); have q33 := (fun
               (q9 : ¬Tropic.Cmp q5 q10 q2 (hnatCast (HFinset.card t))) => have q28 := (Tropic.Lin.plus q5 q13 true q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q15 q9) (Tropic.Pack.swap
               (Tropic.Pack.spot (Nat.pow 11 5))) q27 :); (Tropic.Lin.finish q5 q13 true q2 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
               (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
               (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q28) 0 (@Tropic.checked q5 q13 _ 11 rfl rfl) q31 :) :); have q34 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q33)
               (Tropic.Step.cmp_z q5 (v G) q2 q6 q1) :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _ q15 _ _ (Tropic.spot_intro q5 q13 0 q6 11 rfl rfl) (@light_mod _ _ _ qi2) q34 (Tropic.Mag.rootMark q5 (v G)) :);
               have q36 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 1 q2 11 rfl rfl) _ _ q15 (byContradiction q33) (Tropic.Step.cmp_z q5 (v G) q2 q6 q1) (Tropic.Mag.twoMark q5 (v G)) :);
               have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q2 11 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q35 _ q36) q37 :); (Tropic.Mag.finish _ _ q38 :)
             exact byContradiction q39)⟩

instance (s t : HFinset I) [G.Light s] : G.Light (s ∩ t) :=
  light_of_subset (t:=s) fun _ h => (HFinset.mem_inter.mp h).1

instance (s t : HFinset I) [G.Light s] : G.Light (s \ t) :=
  light_of_subset (t:=s) fun _ h => (HFinset.mem_sdiff.mp h).1

instance (p : IPred I) (s : HFinset I) [G.Light s] : G.Light (HFinset.filter p s) :=
  light_of_subset (t:=s) fun _ h => (HFinset.mem_filter.mp h).1

instance (p : IPred I) [HFinite (ISub p)] [G.Small (ISub p)] : G.Light (HFinset.ofPred p) := by
  have e : HFinset.pred (HFinset.ofPred p) = p := ipred_ext (by simp)
  exact ⟨by rw [← HFinset.hcard_sub, e]; exact G.small_mod _⟩


section
variable {s : HFinset I} {t : HFinset J} [G.Light s] [G.Light t]

theorem sumOn_bij (k : I → J) (hk : Legal k)
    (into : ∀ i ∈ s, k i ∈ t)
    (inj : ∀ i ∈ s, ∀ i' ∈ s, k i = k i' → i = i')
    (surj : ∀ j ∈ t, ∃ i ∈ s, k i = j)
    {f : I → G.R} {g : J → G.R} (hg : Legal g)
    (eq : ∀ i ∈ s, f i = g (k i)) :
    sumOn s f = sumOn t g := by
  wlog internal : IsInternal k generalizing k
  · obtain ⟨f,hf⟩ := hk.extend_on (HFinset.pred s)
    simp only [HFinset.mem_pred] at hf
    exact this f (by exact fun I_1 => legal_ieval_const f I_1) (fun i hi => hf i hi ▸ into i hi)
      (fun i hi j hj => by rw [hf i hi, hf j hj]; exact inj i hi j hj)
      (fun j hj => by obtain ⟨i,hi,e⟩ := surj j hj; exact ⟨i,hi,(hf i hi).trans e⟩)
      (fun i hi => by rw [hf i hi]; exact eq i hi) ⟨_,rfl⟩
  obtain ⟨k,rfl⟩ := internal
  obtain ⟨b,h⟩ := hg.approxRes_on (count t)
  rw [supp_count] at h
  have a := sumOn_approx s (f:=f) (g:=fun i => b (k i)) (by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (legal_ieval_const b J_1) (Plot.app (hk J_1) ‹Plot x›))
    (fun i hi => by rw [eq i hi]; exact h _ (into _ hi))
  have e : hsumOn s (fun i => b (k i)) = hsumOn t b := by
    (suffices q0 : ∀ {I : Type u} {s : Finset I} {J : Type v} {t : Finset J} (k : I → J), (∀ i ∈ s, k i ∈ t) → (∀ i ∈ s, ∀ i' ∈ s, k i = k i' → i = i') → (∀ j ∈ t, ∃ i ∈ s, k i = j) → ∀ (b : J → ℝ), ((FMeasure.count s).eval fun i => b
       (k i)) = (FMeasure.count t).eval fun x => b x from (by
        set_option backward.isDefEq.respectTransparency false in
        let q109 := Arr J (fixed ℝ)
        let q110 := opackOn (HFinset.pred (supp (count s))) fun i => ieval b (ieval k i)
        let q136 := opackOn (HFinset.pred (supp (count t))) (ieval b)
        have q172 := fun (q1 : ShelfModel.Stage) => have q170 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q168 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset (q2 (q4.run i)))
          (q6 : Rep q4.stage s q5) => have q7 := (@Transfer.tr_std q4.stage (Type (v + 1)) (Type v) :); have q167 := (fun (q8 : ShelfModel.Sample → Type v) (q9 : Rep q4.stage J q8) => have q165 := (fun (q10 : Reidx q4.stage)
          (q11 : (i : ShelfModel.Sample) → Finset (q8 (q10.run i))) (q12 : Rep q10.stage t q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run (q10.run i)))
          (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q8 (q10.run i)) q13 (Rep.reidx q9 q10) :);
          have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q164 := (fun (q16 : Reidx q10.stage) (q17 : (i : ShelfModel.Sample) → q2 (q4.run (q10.run (q16.run i))) → q8 (q10.run (q16.run i)))
          (q18 : Rep q16.stage k q17) => have q36 := (fun (q19 : Obj.El I) (q20 : Reidx q16.stage) (q21 : (i : ShelfModel.Sample) → q2 (q4.run (q10.run (q16.run (q20.run i))))) (q22 : Rep q20.stage q19 q21) => have q23 := (Rep.reidx
          (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q16) q20 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run (q10.run (q16.run (q20.run i)))))
          (@Transfer.Prog.models_empty q20.stage) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ (fun i => q5 (q10.run (q16.run (q20.run i)))) q24 (Rep.reidx (Rep.reidx
          (Rep.reidx q6 q10) q16) q20) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q19 _ q21 q25 q22 :); have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q26 :);
          have q28 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q8 (q10.run (q16.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx
          (Rep.reidx q9 q10) q16) q20) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset J) _ t _ (fun i => q11 (q16.run (q20.run i))) q28 (Rep.reidx (Rep.reidx q12 q16) q20) :);
          have q30 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q8 (q10.run (q16.run (q20.run i)))) q24 (Rep.reidx (Rep.reidx (Rep.reidx q9 q10) q16) q20) :);
          have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I J) _ k _ (fun i => q17 (q20.run i)) q30 (Rep.reidx q18 q20) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q19 _ q21 q31 q22 :);
          have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I J k q19) _ q32 :); have q34 := (@Transfer.Prog.models_push q20.stage ((ρ : (_ : PUnit.{1}) × Type v) × Finset ρ.2) (fun ρ => ρ.1.2) J (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type v) (fun ρ => Finset ρ.2) (HFinset J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) (GermKit.U.standard (Type v)) Transfer.Prog.empty J) t) (ieval k q19) (fun i => ⟨⟨PUnit.unit, q8 (q10.run (q16.run
          (q20.run i)))⟩, q11 (q16.run (q20.run i))⟩) (fun i => q17 (q20.run i) (q21 i)) q29 q33 :); have q35 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q34 :); (Transfer.tr_arrow _ _ _ _ q27 q35 :) :);
          have q37 := (Transfer.tr_all _ _ (fun i => i ∈ s → ieval k i ∈ t) (fun i i_1 => i_1 ∈ q5 (q10.run (q16.run i)) → q17 i i_1 ∈ q11 (q16.run i)) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q16) q36 :); have q163 := (fun
          (q38 : Reidx q16.stage) (q39 : ∀ (i : ShelfModel.Sample), ∀ i_1 ∈ q5 (q10.run (q16.run (q38.run i))), q17 (q38.run i) i_1 ∈ q11 (q16.run (q38.run i))) => have q40 := (Rep.reidx (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q4) q10) q16) q38 :); have q68 := (fun (q41 : Obj.El I) (q42 : Reidx q38.stage) (q43 : (i : ShelfModel.Sample) → q2 (q4.run (q10.run (q16.run (q38.run (q42.run i)))))) (q44 : Rep q42.stage q41 q43) =>
          have q45 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run (q10.run (q16.run (q38.run (q42.run i)))))) (@Transfer.Prog.models_empty q42.stage)
          (@Rep.reidx _ _ _ I _ q40 q42) :); have q46 := (Rep.reidx (@Rep.reidx _ _ _ s _ (Rep.reidx (Rep.reidx q6 q10) q16) q38) q42 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ (fun i => q5 (q10.run
          (q16.run (q38.run (q42.run i))))) q45 q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q41 _ q43 q47 q44 :); have q49 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q48 :); have q66 := (fun
          (q50 : Obj.El I) (q51 : Reidx q42.stage) (q52 : (i : ShelfModel.Sample) → q2 (q4.run (q10.run (q16.run (q38.run (q42.run (q51.run i))))))) (q53 : Rep q51.stage q50 q52) => have q54 := (Transfer.Prog.models_push _ (fun ρ => Type u)
          (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run (q10.run (q16.run (q38.run (q42.run (q51.run i))))))) (@Transfer.Prog.models_empty q51.stage) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ q40 q42) q51) :);
          have q55 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ (fun i => q5 (q10.run (q16.run (q38.run (q42.run (q51.run i)))))) q54 (Rep.reidx q46 q51) :); have q56 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2) I _ q50 _ q52 q55 q53 :); have q57 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q8 (q10.run
          (q16.run (q38.run (q42.run (q51.run i)))))) q54 (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ (Rep.reidx (Rep.reidx q9 q10) q16) q38) q42) q51) :); have q59 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2 → ρ.2) (Arr I J) _ k _ (fun i => q17 (q38.run (q42.run (q51.run i)))) q58 (@Rep.reidx _ _ _ k _ (@Rep.reidx _ _ _ k _ (@Rep.reidx _ _ _ k q17 q18 q38) q42) q51) :); have q60 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) I _ q41 _ (fun i => q43 (q51.run i)) q59 (@Rep.reidx _ I _ q41 q43 q44 q51) :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I J k q41) _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) I _ q50 _ q52 q59 q53 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I J k q50) _ q62 :); have q64 := (Transfer.tr_eq _ _ (ieval k q41) (ieval k q50) _ _ q61 q63 :);
          have q65 := (Transfer.tr_arrow _ _ _ _ q64 (@Transfer.tr_eq _ I _ q41 q50 _ q52 (@Rep.reidx _ I _ q41 q43 q44 q51) q53) :); (Transfer.tr_arrow _ _ _ _ q57 q65 :) :); have q67 := (Transfer.tr_all _ _ (fun i' =>
          i' ∈ s → ieval k q41 = ieval k i' → q41 = i') (fun i i' => i' ∈ q5 (q10.run (q16.run (q38.run (q42.run i)))) → q17 (q38.run (q42.run i)) (q43 i) = q17 (q38.run (q42.run i)) i' → q43 i = i') (@Rep.reidx _ _ _ I _ q40 q42) q66 :);
          (Transfer.tr_arrow _ _ _ _ q49 q67 :) :); have q69 := (Transfer.tr_all _ _ (fun i => i ∈ s → ∀ i' ∈ s, ieval k i = ieval k i' → i = i') (fun i i_1 => i_1 ∈ q5 (q10.run (q16.run (q38.run i))) → ∀ i' ∈ q5 (q10.run (q16.run
          (q38.run i))), q17 (q38.run i) i_1 = q17 (q38.run i) i' → i_1 = i') q40 q68 :); have q162 := (fun (q70 : Reidx q38.stage) (q71 : ∀ (i : ShelfModel.Sample), ∀ i_1 ∈ q5 (q10.run (q16.run (q38.run (q70.run i)))), ∀ i' ∈ q5 (q10.run
          (q16.run (q38.run (q70.run i)))), q17 (q38.run (q70.run i)) i_1 = q17 (q38.run (q70.run i)) i' → i_1 = i') => have q72 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q9 q10) q16) q38) q70 :); have q99 := (fun (q73 : Obj.El J)
          (q74 : Reidx q70.stage) (q75 : (i : ShelfModel.Sample) → q8 (q10.run (q16.run (q38.run (q70.run (q74.run i)))))) (q76 : Rep q74.stage q73 q75) => have q77 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard
          (Type v)) _ J _ (fun i => q8 (q10.run (q16.run (q38.run (q70.run (q74.run i)))))) (@Transfer.Prog.models_empty q74.stage) (@Rep.reidx _ _ _ J _ q72 q74) :); have q78 := (Rep.reidx (@Rep.reidx _ _ _ t _ (@Rep.reidx _ _ _ t _
          (Rep.reidx q12 q16) q38) q70) q74 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset J) _ t _ (fun i => q11 (q16.run (q38.run (q70.run (q74.run i))))) q77 q78 :); have q80 := (Transfer.Prog.models_push _
          (fun ρ => ρ.1.2) J _ q73 _ q75 q79 q76 :); have q81 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q80 :); have q97 := (fun (q82 : Obj.El I) (q83 : Reidx q74.stage) (q84 : (i : ShelfModel.Sample) → q2 (q4.run (q10.run
          (q16.run (q38.run (q70.run (q74.run (q83.run i)))))))) (q85 : Rep q83.stage q82 q84) => have q86 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run (q10.run (q16.run (q38.run
          (q70.run (q74.run (q83.run i)))))))) (@Transfer.Prog.models_empty q83.stage) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ q40 q70) q74) q83) :); have q87 := (Rep.reidx (@Rep.reidx _ _ _ s _
          (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s _ (Rep.reidx (Rep.reidx q6 q10) q16) q38) q70) q74) q83 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ (fun i => q5 (q10.run (q16.run (q38.run
          (q70.run (q74.run (q83.run i))))))) q86 q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q82 _ q84 q88 q85 :); have q90 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q89 :); have q91 := (Rep.reidx
          (@Rep.reidx _ _ _ k _ (@Rep.reidx _ _ _ k _ (@Rep.reidx _ _ _ k q17 q18 q38) q70) q74) q83 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q8 (q10.run (q16.run (q38.run
          (q70.run (q74.run (q83.run i))))))) q86 (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ q72 q74) q83) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I J) _ k _ (fun i => q17 (q38.run (q70.run (q74.run
          (q83.run i))))) q92 q91 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q82 _ q84 q93 q85 :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I J k q82) _ q94 :); have q96 := (Transfer.tr_eq _ _
          (ieval k q82) _ _ _ q95 (@Rep.reidx _ J _ q73 q75 q76 q83) :); (Transfer.tr_and _ _ _ _ q90 q96 :) :); have q98 := (Transfer.tr_ex _ _ (fun i => i ∈ s ∧ ieval k i = q73) (fun i i_1 => i_1 ∈ q5 (q10.run (q16.run (q38.run (q70.run
          (q74.run i))))) ∧ q17 (q38.run (q70.run (q74.run i))) i_1 = q75 i) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ q40 q70) q74) q97 :); (Transfer.tr_arrow _ _ _ _ q81 q98 :) :); have q100 := (Transfer.tr_all _ _ (fun j =>
          j ∈ t → ∃ i ∈ s, ieval k i = j) (fun i j => j ∈ q11 (q16.run (q38.run (q70.run i))) → ∃ i_1 ∈ q5 (q10.run (q16.run (q38.run (q70.run i)))), q17 (q38.run (q70.run i)) i_1 = j) q72 q99 :); have q161 := (fun (q101 : Reidx q70.stage)
          (q102 : ∀ (i : ShelfModel.Sample), ∀ j ∈ q11 (q16.run (q38.run (q70.run (q101.run i)))), ∃ i_1 ∈ q5 (q10.run (q16.run (q38.run (q70.run (q101.run i))))), q17 (q38.run (q70.run (q101.run i))) i_1 = j) =>
          have q103 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q8 (q10.run (q16.run (q38.run (q70.run (q101.run i)))))) (@Transfer.Prog.models_empty q101.stage)
          (@Rep.reidx _ _ _ J _ q72 q101) :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q103 (@Transfer.tr_std q101.stage Type ℝ) :);
          have q105 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q104 :); have q160 := (fun (q106 : Reidx q101.stage) (q107 : (i : ShelfModel.Sample) → q8 (q10.run (q16.run (q38.run (q70.run (q101.run (q106.run i)))))) → ℝ)
          (q108 : Rep q106.stage b q107) => have q111 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run (q10.run (q16.run (q38.run (q70.run (q101.run (q106.run i))))))))
          (@Transfer.Prog.models_empty q106.stage) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ q40 q70) q101) q106) :); have q112 := (Rep.reidx (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s _
          (Rep.reidx (Rep.reidx q6 q10) q16) q38) q70) q101) q106 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ (fun i => q5 (q10.run (q16.run (q38.run (q70.run (q101.run
          (q106.run i))))))) q111 q112 :); have q114 := (Transfer.Prog.rep_read _ _ _ _ _ (@count._proof_1 I s) _ q113 :); have q115 := (@Transfer.Prog.models_push q106.stage ((_ : PUnit.{1}) × Type u) (fun ρ => FMeasure ρ.2) (HMeasure I)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) (count s) (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run (q16.run (q38.run (q70.run (q101.run (q106.run i)))))))⟩) (fun i =>
          FMeasure.count (q5 (q10.run (q16.run (q38.run (q70.run (q101.run (q106.run i)))))))) q111 q114 :); have q126 := (Rep.reidx (@Rep.reidx _ _ _ k _ (@Rep.reidx _ _ _ k _ (@Rep.reidx _ _ _ k q17 q18 q38) q70) q101) q106 :);
          have q132 := (fun (q116 : Obj.El I) (q117 : Reidx q106.stage) (q118 : (i : ShelfModel.Sample) → q2 (q4.run (q10.run (q16.run (q38.run (q70.run (q101.run (q106.run (q117.run i))))))))) (q119 : Rep q117.stage q116 q118) =>
          have q120 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q8 (q10.run (q16.run (q38.run (q70.run (q101.run (q106.run (q117.run i)))))))) (@Transfer.Prog.models_empty q117.stage)
          (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ q72 q101) q106) q117) :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q120
          (@Transfer.tr_std q117.stage Type ℝ) :); have q122 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q109 _ b _ (fun i => q107 (q117.run i)) q121 (@Rep.reidx _ q109 _ b q107 q108 q117) :); have q123 := (Rep.reidx
          (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ q40 q70) q101) q106) q117 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run (q10.run (q16.run
          (q38.run (q70.run (q101.run (q106.run (q117.run i))))))))) (@Transfer.Prog.models_empty q117.stage) q123 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q8 (q10.run
          (q16.run (q38.run (q70.run (q101.run (q106.run (q117.run i)))))))) q124 (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ q72 q101) q106) q117) :); have q127 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
          (Arr I J) _ k _ (fun i => q17 (q38.run (q70.run (q101.run (q106.run (q117.run i)))))) q125 (Rep.reidx q126 q117) :); have q128 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q116 _ q118 q127 q119 :);
          have q129 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I J k q116) _ q128 :); have q130 := (@Transfer.Prog.models_push q117.stage ((ρ : (_ : (_ : PUnit.{1}) × Type v) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) J
          (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type v) × Type) (fun ρ => ρ.1.2 → ρ.2) q109 (Transfer.Prog.push ((_ : PUnit.{1}) × Type v) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type v)
          (GermKit.U.standard (Type v)) Transfer.Prog.empty J) (fixed ℝ)) b) (ieval k q116) (fun i => ⟨⟨⟨PUnit.unit, q8 (q10.run (q16.run (q38.run (q70.run (q101.run (q106.run (q117.run i)))))))⟩, ℝ⟩, q107 (q117.run i)⟩) (fun i => q17
          (q38.run (q70.run (q101.run (q106.run (q117.run i))))) (q118 i)) q122 q129 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J (fixed ℝ) b (ieval k q116)) _ q130 :) :); have q133 := (opackOn_rep _ _ (fun i => ieval b
          (ieval k i)) _ _ (fun i i_1 => q107 i (q17 (q38.run (q70.run (q101.run (q106.run i)))) i_1)) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ q40 q70) q101) q106) (@Transfer.tr_std q106.stage Type ℝ) q132
          (HFinset.pred (supp (count s))) :); have q134 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr I (fixed ℝ)) _ q110 _ (fun i i_1 => q107 i (q17 (q38.run (q70.run (q101.run (q106.run i)))) i_1)) q115 q133 :);
          have q135 := (Transfer.Prog.rep_read _ _ _ _ _ (@eval._proof_1 I (count s) q110) _ q134 :); have q137 := (Rep.reidx (@Rep.reidx _ _ _ t _ (@Rep.reidx _ _ _ t _ (@Rep.reidx _ _ _ t _ (Rep.reidx q12 q16) q38) q70) q101) q106 :);
          have q138 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q8 (q10.run (q16.run (q38.run (q70.run (q101.run (q106.run i))))))) (@Transfer.Prog.models_empty q106.stage)
          (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ q72 q101) q106) :); have q139 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset J) _ t _ (fun i => q11 (q16.run (q38.run (q70.run (q101.run (q106.run i)))))) q138 q137 :);
          have q140 := (Transfer.Prog.rep_read _ _ _ _ _ (@count._proof_1 J t) _ q139 :); have q141 := (@Transfer.Prog.models_push q106.stage ((_ : PUnit.{1}) × Type v) (fun ρ => FMeasure ρ.2) (HMeasure J)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) (GermKit.U.standard (Type v)) Transfer.Prog.empty J) (count t) (fun i => ⟨PUnit.unit, q8 (q10.run (q16.run (q38.run (q70.run (q101.run (q106.run i))))))⟩) (fun i => FMeasure.count
          (q11 (q16.run (q38.run (q70.run (q101.run (q106.run i))))))) q138 q140 :); have q151 := (fun (q142 : Obj.El J) (q143 : Reidx q106.stage) (q144 : (i : ShelfModel.Sample) → q8 (q10.run (q16.run (q38.run (q70.run (q101.run (q106.run
          (q143.run i)))))))) (q145 : Rep q143.stage q142 q144) => have q146 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q8 (q10.run (q16.run (q38.run (q70.run (q101.run (q106.run
          (q143.run i)))))))) (@Transfer.Prog.models_empty q143.stage) (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ q72 q101) q106) q143) :); have q147 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q146 (@Transfer.tr_std q143.stage Type ℝ) :); have q148 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q109 _ b _ (fun i => q107 (q143.run i)) q147
          (@Rep.reidx _ q109 _ b q107 q108 q143) :); have q149 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q142 _ q144 q148 q145 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J (fixed ℝ) b q142) _ q149 :) :);
          have q152 := (opackOn_rep _ _ (ieval b) _ _ _ (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ q72 q101) q106) (@Transfer.tr_std q106.stage Type ℝ) q151 (HFinset.pred (supp (count t))) :); have q153 := (Transfer.Prog.models_push _
          (fun ρ => ρ.1.2 → ℝ) q109 _ q136 _ (fun i x => q107 i x) q141 q152 :); have q154 := (Transfer.Prog.rep_read _ _ _ _ _ (@eval._proof_1 J (count t) q136) _ q153 :); have q155 := (Transfer.tr_eq _ _ (hsumOn s fun i => ieval b
          (ieval k i)) (hsumOn t (ieval b)) _ _ q135 q154 :); have q158 := (fun (q156 : ShelfModel.Sample) => q0 _ (q39 (q70.run (q101.run (q106.run q156)))) (q71 (q101.run (q106.run q156))) (q102 (q106.run q156)) (q107 q156) :);
          (Transfer.doneBase q106.stage _ (Transfer.finish _ _ q155 q158) :) :); (Transfer.discharge _ _ q109 _ _ q105 q160 :) :); (Transfer.dischargeProof _ _ _ surj _ q100 q161 :) :); (Transfer.dischargeProof _ _ _ inj _ q69 q162 :) :);
          (Transfer.dischargeProof _ _ _ into _ q37 q163 :) :); (Transfer.discharge _ _ (Arr I J) _ _ q15 q164 :) :); (Transfer.discharge _ _ (HFinset J) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ J _ q8 (@Transfer.Prog.models_empty _) q9)) q165 :) :); (Transfer.dischargeFixed _ _ _ _ _ q7 q167 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
          (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q168 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q170 :)
        exact Transfer.doneClose _ _ q172); rename_i qc1 qc0; clear I J s t qc1 qc0 sumOn_bij f g hg k hk into inj surj eq b h a; intro I s J t k into inj surj b)
    exact Finset.sum_bij (fun i _ => k i) into inj
      (fun j hj => let ⟨i,hi,e⟩ := surj j hj; ⟨i,hi,e⟩) (fun _ _ => rfl)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q3 := fun (q2 : Probe) => @legal_ieval_const J (fixed ℝ) b q2
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   let q7 := hsumOn t (ieval b)
   let q8 := R.val (sumOn t g)
   let q9 := q7 - q8
   have q10 := @Iff.mp _ (¬Tropic.Cmp q5 (v G) q6 q9) (@Iff.refl _) (@sumOn_approx _ _ _ qi2 _ _ q3 h)
   let q12 := Tropic.Step.two q5
   let q13 := R.val (sumOn s f)
   let q14 := Tropic.Op.sub q5 q13 q8
   let q15 := hsumOn s fun i => ieval b (ieval k i)
   let q16 := q15 - q13
   let q17 := Tropic.Op.sub q5 q15 q7
   let q18 : (Tropic.Basis q5) := { base := 17, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q6) (Tropic.fork q5 2 (fun h => q14) fun h => q8)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q13)
     fun h => q16) (Tropic.fork q5 6 (fun h => q15) (Tropic.fork q5 7 (fun h => q17) fun h => q7))) }
   have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q18 7 q17 17 rfl rfl) _ _ (Tropic.spot_intro q5 q18 8 q7 17 rfl rfl) _ _ (Tropic.spot_intro q5 q18 6 q15 17 rfl rfl) (Tropic.Op.subRow q5 q15 q7)
   have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q18 0 q9 17 rfl rfl) _ _ (Tropic.spot_intro q5 q18 3 q8 17 rfl rfl) _ _ (Tropic.spot_intro q5 q18 8 q7 17 rfl rfl) (Tropic.Op.subRow q5 q7 q8)
   have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q19) _ (Tropic.Lin.rzNeg _ _ _ q20)
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q5 _ _ (@Tropic.Lin.radd q5 _ q14 _ (@Tropic.spot_intro q5 _ 2 q14 17 rfl rfl) q8 _ (@Tropic.spot_intro q5 _ 3 q8 17 rfl rfl) q13 _ (@Tropic.spot_intro q5 _ 4 q13 17 rfl rfl)
     (@Tropic.Op.subRow q5 q13 q8)) _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 5 _ 17 rfl rfl) q13 _ (@Tropic.spot_intro q5 _ 4 q13 17 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 6 _ 17 rfl rfl) (@Tropic.Op.subRow q5 _ q13))) _ q21
   have q36 := @Iff.mp _ (¬Tropic.Cmp q5 (v G) q6 q16) (@Iff.refl _) a
   have q37 := Tropic.checked q5 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) 17 rfl rfl
   have q42 := @Iff.mp _ (Tropic.Good q5 false false q17) (Tropic.Op.eqSub q5 q15 q7) e
   have q43 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q5 q18 7 q17 17 rfl rfl) q42
   have q50 := fun (q1 : ¬sumOn s f = sumOn t g) => have q26 := (fun (q24 : Tropic.Good q5 false false q14) => have q25 := (Iff.mpr (@RTrop.eq G (sumOn s f) (sumOn t g)) (@Iff.mpr _ _ (@Tropic.Op.eqSub q5 q13 q8) q24) :); (q1 q25 :) :);
     have q30 := (fun (q28 : q13 = q8) => have q29 := (Iff.mpr (@RTrop.eq G (sumOn s f) (sumOn t g)) q28 :); (q1 q29 :) :); have q31 := (Tropic.Op.impApp _ _ (@R.gap G (sumOn s f) (sumOn t g)) (Iff.mpr (Iff.refl (¬q13 = q8)) q30) :);
     have q33 := (fun (q27 : ¬Tropic.Cmp q5 (v G) q6 q14) => @Iff.mp _ (¬¬Grow (v G) 1 (q13 - q8)) (@Iff.refl _) q31 (@Iff.mpr _ _ (@Iff.refl _) q27) :); have q34 := (Tropic.Mag.weak q5 q18 (v G) (v G) q6 (Tropic.Pack.spot (Nat.pow 17 1))
     (Tropic.spot_intro q5 q18 1 q6 17 rfl rfl) q14 (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.spot_intro q5 q18 2 q14 17 rfl rfl) (byContradiction q33) (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.Mag.rootMark q5 (v G)) :); have q39 := (fun
     (q23 : Tropic.Cmp q5 q12 q14 q16) => have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 2 q14 17 rfl rfl) _ _ (Tropic.spot_intro q5 q18 5 q16 17 rfl rfl) q23 q26 (Tropic.Mag.twoMark q5 (v G)) :);
     have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 5 q16 17 rfl rfl) _ _ (Tropic.spot_intro q5 q18 1 q6 17 rfl rfl) q36 (Tropic.Step.cmp_link _ _ _ _ q23 q26) _ (Tropic.Mag.plus _ _ _ _ q34 _ q35) q37 :);
     (Tropic.Mag.finish _ _ q38 :) :); have q40 := (Tropic.Lin.ofSmall q5 q18 false q14 true q16 (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.spot_intro q5 q18 5 q16 17 rfl rfl) q39 :); have q41 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ false q14 _ q22) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) q40 :); have q47 := (fun (q11 : ¬Tropic.Cmp q5 q12 q14 q9) => have q44 := (Tropic.Lin.ofSmall q5 q18 false q14 false q9 (Tropic.Pack.spot
     (Nat.pow 17 0)) (Tropic.spot_intro q5 q18 0 q9 17 rfl rfl) q11 :); have q45 := (Tropic.Lin.plus q5 q18 false q14 (Tropic.Pack.spot (Nat.pow 17 7)) q43 (Tropic.Pack.spot (Nat.pow 17 0)) q44 :); (Tropic.Lin.finish q5 q18 false q14 false
     (Tropic.Pack.spot (Nat.pow 17 2)) (@Tropic.spot_intro q5 _ 2 q14 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2))
     (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Lin.plus _ _ _ _ _ q41 _ q45) 0 (@Tropic.checked q5 q18 _ 17 rfl rfl) q26 :) :); have q48 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q47) q26 :);
     have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 17 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 17 rfl rfl) q10 q48 _ (@Tropic.Mag.plus q5 q18 _ _ q34 _ (@Tropic.Mag.weak q5 q18 _ q12 q14 _
     (Tropic.spot_intro q5 q18 2 q14 17 rfl rfl) q9 _ (Tropic.spot_intro q5 q18 0 q9 17 rfl rfl) (byContradiction q47) q26 (Tropic.Mag.twoMark q5 (v G)))) (@Tropic.checked q5 q18 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q49 :)
   exact byContradiction q50)

theorem sum_bij [G.Small I] [G.Small J] (k : I → J) (hk : Legal k)
    (bij : Function.Bijective k)
    {f : I → G.R} {g : J → G.R} (hg : Legal g)
    (eq : ∀ i, f i = g (k i)) :
    sum f = sum g := by
  exact sumOn_bij k hk (by simp) (fun _ _ _ _ h => bij.1 h)
    (by simpa using (fun j => bij.2 j)) hg (fun i _ => eq i)

end

-- Sum restricting to a subtype
theorem sum_subtype
    {p : IPred I} [G.Small (ISub p)]
    {s : HFinset I} [G.Light s]
    (e : ∀ i, i ∈ p ↔ i ∈ s) {f : I → G.R} (hf : Legal f) :
    sum (fun x : ISub p => f (ival x)) = sumOn s f := by
  have := G.small_hFinite (ISub p)
  exact sumOn_bij ival (by exact fun I_1 => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Prop)) × Subtype ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push
    ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard
    (Type u)) Transfer.Prog.empty I) p) J) ‹Plot x›)) (fun x _ => (e _).mp (ival_mem x))
    (fun _ _ _ _ => ival_inj)
    (fun i hi => ⟨isub i ((e i).mpr hi),HFinset.mem_univ _,ival_isub ..⟩)
    hf (fun _ _ => rfl)

section
variable {s t : HFinset I} [G.Light s] [G.Light t] {f : I → G.R}

theorem sumOn_union (hf : Legal f) (h : ∀ i ∈ s, i ∉ t) :
    sumOn (s ∪ t) f = sumOn s f + sumOn t f := by
  obtain ⟨a,ha⟩ := hf.approxRes_on (count (s ∪ t))
  rw [supp_count] at ha
  have A := sumOn_approx s (by exact fun I_1 => legal_ieval_const a I_1) (fun i hi => ha i (HFinset.mem_union.mpr (.inl hi)))
  have B := sumOn_approx t (by exact fun I_1 => legal_ieval_const a I_1) (fun i hi => ha i (HFinset.mem_union.mpr (.inr hi)))
  have C := sumOn_approx (s ∪ t) (by exact fun I_1 => legal_ieval_const a I_1) ha
  have e : hsumOn (s ∪ t) a = hsumOn s a + hsumOn t a := by
    (suffices q0 : ∀ {I : Type u} {s t : Finset I}, (∀ i ∈ s, i ∉ t) → ∀ (a : I → ℝ), ((FMeasure.count (s ∪ t)).eval fun x => a x) = ((FMeasure.count s).eval fun x => a x) + (FMeasure.count t).eval fun x => a x from (by
        set_option backward.isDefEq.respectTransparency false in
        let q32 := Arr I (fixed ℝ)
        let q33 := count (s ∪ t)
        let q34 := opackOn (HFinset.pred (supp q33)) (ieval a)
        have q56 := @instAddHy._proof_1 ℝ Real.instAdd (hsumOn s (ieval a)) (hsumOn t (ieval a))
        let q57 := opackOn (HFinset.pred (supp (count s))) (ieval a)
        let q63 := opackOn (HFinset.pred (supp (count t))) (ieval a)
        have q81 := fun (q1 : ShelfModel.Stage) => have q79 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q77 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset (q2 (q4.run i))) (q6 : Rep q4.stage s q5) =>
          have q75 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Finset (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage t q8) => have q22 := (fun (q10 : Obj.El I) (q11 : Reidx q7.stage) (q12 : (i : ShelfModel.Sample) → q2
          (q4.run (q7.run (q11.run i)))) (q13 : Rep q11.stage q10 q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run (q7.run (q11.run i))))
          (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ (fun i => q5 (q7.run (q11.run i))) q14 (Rep.reidx
          (Rep.reidx q6 q7) q11) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q10 _ q12 q15 q13 :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q16 :); have q18 := (Transfer.Prog.models_push _
          (fun ρ => Finset ρ.2) (HFinset I) _ t _ (fun i => q8 (q11.run i)) q14 (Rep.reidx q9 q11) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q10 _ q12 q18 q13 :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.2 ∈ ρ.1.2) _ _ q19 :); (Transfer.tr_arrow _ _ _ _ q17 (Transfer.tr_not _ _ q20) :) :); have q23 := (Transfer.tr_all _ _ (fun i => i ∈ s → i ∉ t) (fun i i_1 => i_1 ∈ q5 (q7.run i) → i_1 ∉ q8 i) (Rep.reidx
          (Rep.reidx q3 q4) q7) q22 :); have q74 := (fun (q24 : Reidx q7.stage) (q25 : ∀ (i : ShelfModel.Sample), ∀ i_1 ∈ q5 (q7.run (q24.run i)), i_1 ∉ q8 (q24.run i)) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type u)
          (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run (q7.run (q24.run i)))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q24) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q26 (@Transfer.tr_std q24.stage Type ℝ) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q27 :); have q73 := (fun (q29 : Reidx q24.stage)
          (q30 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run (q24.run (q29.run i)))) → ℝ) (q31 : Rep q29.stage a q30) => have q35 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q24) q29 :);
          have q36 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run (q7.run (q24.run (q29.run i))))) (@Transfer.Prog.models_empty q29.stage) q35 :);
          have q37 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ (fun i => q5 (q7.run (q24.run (q29.run i)))) q36 (Rep.reidx (Rep.reidx (Rep.reidx q6 q7) q24) q29) :); have q38 := (Transfer.Prog.models_push _
          (fun ρ => Finset ρ.1.2) (HFinset I) _ t _ (fun i => q8 (q24.run (q29.run i))) q37 (Rep.reidx (Rep.reidx q9 q24) q29) :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instUnionEl._proof_1 I s t) _ q38 :);
          have q40 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ (s ∪ t) _ (fun i => q5 (q7.run (q24.run (q29.run i))) ∪ q8 (q24.run (q29.run i))) q36 q39 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _
          (@count._proof_1 I (s ∪ t)) _ q40 :); have q42 := (@Transfer.Prog.models_push q29.stage ((_ : PUnit.{1}) × Type u) (fun ρ => FMeasure ρ.2) (HMeasure I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard
          (Type u)) Transfer.Prog.empty I) q33 (fun i => ⟨PUnit.unit, q2 (q4.run (q7.run (q24.run (q29.run i))))⟩) (fun i => FMeasure.count (q5 (q7.run (q24.run (q29.run i))) ∪ q8 (q24.run (q29.run i)))) q36 q41 :); have q52 := (fun
          (q43 : Obj.El I) (q44 : Reidx q29.stage) (q45 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run (q24.run (q29.run (q44.run i)))))) (q46 : Rep q44.stage q43 q45) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Type u)
          (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run (q7.run (q24.run (q29.run (q44.run i)))))) (@Transfer.Prog.models_empty q44.stage) (@Rep.reidx _ _ _ I _ q35 q44) :); have q48 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q47 (@Transfer.tr_std q44.stage Type ℝ) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q32 _ a _ (fun i => q30 (q44.run i)) q48
          (Rep.reidx q31 q44) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q43 _ q45 q49 q46 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed ℝ) a q43) _ q50 :) :); have q53 := (opackOn_rep _ _
          (ieval a) _ _ _ q35 (@Transfer.tr_std q29.stage Type ℝ) q52 (HFinset.pred (supp q33)) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q32 _ q34 _ (fun i x => q30 i x) q42 q53 :);
          have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@eval._proof_1 I q33 q34) _ q54 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (@count._proof_1 I s) _ q37 :); have q59 := (@Transfer.Prog.models_push q29.stage
          ((_ : PUnit.{1}) × Type u) (fun ρ => FMeasure ρ.2) (HMeasure I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) (count s) (fun i => ⟨PUnit.unit, q2 (q4.run (q7.run (q24.run
          (q29.run i))))⟩) (fun i => FMeasure.count (q5 (q7.run (q24.run (q29.run i))))) q36 q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q32 _ q57 _ (fun i x => q30 i x) q59 (@opackOn_rep _ I _ _ _ _ _ q35
          (@Transfer.tr_std q29.stage Type ℝ) q52 _) :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (@eval._proof_1 I (count s) q57) _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hsumOn s (ieval a)) _
          (fun i => (FMeasure.count (q5 (q7.run (q24.run (q29.run i))))).eval fun x => q30 i x) (@Transfer.Prog.models_empty q29.stage) q61 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (@count._proof_1 I t) _
          (@Transfer.Prog.models_push _ _ _ _ _ t _ _ q36 (Rep.reidx (Rep.reidx q9 q24) q29)) :); have q65 := (@Transfer.Prog.models_push q29.stage ((_ : PUnit.{1}) × Type u) (fun ρ => FMeasure ρ.2) (HMeasure I)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) (count t) (fun i => ⟨PUnit.unit, q2 (q4.run (q7.run (q24.run (q29.run i))))⟩) (fun i => FMeasure.count (q8 (q24.run
          (q29.run i)))) q36 q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q32 _ q63 _ (fun i x => q30 i x) q65 (@opackOn_rep _ I _ _ _ _ _ q35 (@Transfer.tr_std q29.stage Type ℝ) q52 _) :);
          have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@eval._proof_1 I (count t) q63) _ q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hsumOn t (ieval a)) _ (fun i => (FMeasure.count (q8 (q24.run
          (q29.run i)))).eval fun x => q30 i x) q62 q67 :); have q69 := (Transfer.tr_eq _ _ (hsumOn (s ∪ t) (ieval a)) _ _ _ q55 (Transfer.Prog.rep_read _ _ _ _ _ q56 _ q68) :); have q71 := (fun (q70 : ShelfModel.Sample) => q0 (q25
          (q29.run q70)) (q30 q70) :); (Transfer.doneBase q29.stage _ (Transfer.finish _ _ q69 q71) :) :); (Transfer.discharge _ _ q32 _ _ q28 q73 :) :); (Transfer.dischargeProof _ _ _ h _ q23 q74 :) :); (Transfer.discharge _ _
          (HFinset I) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ I q2 q3 q4))) q75 :) :); (Transfer.discharge _ _ (HFinset I) _ _
          (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q77 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q79 :)
        exact Transfer.doneClose _ _ q81); rename_i qc1 qc0; clear I s t qc1 qc0 f sumOn_union hf h a ha A B C; intro I s t h a)
    exact Finset.sum_union (Finset.disjoint_left.mpr h)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q2 := @instLightUnionElHFinset _ _ _ _ qi1 qi2
   let q3 := sumOn s f + sumOn t f
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.two q6
   let q8 := R.val (sumOn (s ∪ t) f)
   let q9 := R.val (sumOn s f) + R.val (sumOn t f)
   let q10 := Tropic.Op.sub q6 q8 q9
   let q11 := hsumOn (s ∪ t) (ieval a) - q8
   let q12 := Tropic.Step.one q6
   let q13 := hsumOn t (ieval a)
   let q14 := hsumOn s (ieval a) + q13
   let q15 := Tropic.Op.sub q6 (hsumOn (s ∪ t) (ieval a)) q14
   let q16 := hsumOn s (ieval a) - R.val (sumOn s f)
   let q17 : (Tropic.Basis q6) := { base := 27, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q11) (Tropic.fork q6 1 (fun h => q12) fun h => q10)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => R.val (sumOn s f))
                                      fun h => R.val (sumOn t f)) (Tropic.fork q6 5 (fun h => q9) fun h => q8))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => hsumOn s (ieval a)) (Tropic.fork q6 8 (fun h => q13) fun h => q14))
     (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => q15) fun h => hsumOn (s ∪ t) (ieval a)) (Tropic.fork q6 12 (fun h => q16) fun h => q13 - R.val (sumOn t f)))) }
   have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 2 q10 27 rfl rfl) _ _ (Tropic.spot_intro q6 q17 5 q9 27 rfl rfl) _ _ (Tropic.spot_intro q6 q17 6 q8 27 rfl rfl) (Tropic.Op.subRow q6 q8 q9)
   have q19 := Tropic.spot_intro q6 q17 7 (hsumOn s (ieval a)) 27 rfl rfl
   have q20 := Tropic.Lin.radd _ _ _ _ q19 _ _ (Tropic.spot_intro q6 q17 8 q13 27 rfl rfl) _ _ (Tropic.spot_intro q6 q17 9 q14 27 rfl rfl) (@Eq.refl (Hy ℝ) q14)
   have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q18) _ q20
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 3 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 4 _ 27 rfl rfl) q9 _ (@Tropic.spot_intro q6 _ 5 q9 27 rfl rfl) rfl)) _ q21
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 13 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 4 _ 27 rfl rfl) q13 _ (Tropic.spot_intro q6 q17 8 q13 27 rfl rfl) (@Tropic.Op.subRow q6 q13 _)) _
     (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q11 _ (@Tropic.spot_intro q6 q17 0 q11 27 rfl rfl) q8 _ (Tropic.spot_intro q6 q17 6 q8 27 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 11 _ 27 rfl rfl) (@Tropic.Op.subRow q6 _ q8)))
   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 q17 _ (@Tropic.Lin.radd q6 q17 q15 _ (@Tropic.spot_intro q6 q17 10 q15 27 rfl rfl) q14 _ (Tropic.spot_intro q6 q17 9 q14 27 rfl rfl) _ _
     (@Tropic.spot_intro q6 q17 11 _ 27 rfl rfl) (@Tropic.Op.subRow q6 _ q14)) _ (@Tropic.Lin.radd q6 q17 q16 _ (@Tropic.spot_intro q6 q17 12 q16 27 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 3 _ 27 rfl rfl) _ _ q19
     (@Tropic.Op.subRow q6 _ _))) _ q23
   have q25 := Tropic.Lin.ofZero _ _ false q10 _ (Tropic.Lin.rzPlus _ _ _ q22 _ q24)
   have q26 := Tropic.Op.eqSub q6 (hsumOn (s ∪ t) (ieval a)) q14
   have q27 := Tropic.Lin.ofGood _ _ false q10 true _ _ (Tropic.spot_intro q6 q17 10 q15 27 rfl rfl) (@Iff.mp _ (Tropic.Good q6 false false q15) q26 e)
   have q28 := Tropic.Lin.plus q6 q17 false q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 3)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))))))) q25 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 10))) q27
   have q39 := @Iff.mp _ (¬Tropic.Cmp q6 (v G) q12 q11) (@Iff.refl _) C
   have q42 := @Iff.mp _ (¬Tropic.Cmp q6 (v G) q12 q16) (@Iff.refl _) A
   have q43 := Tropic.checked q6 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))))) 27 rfl rfl
   have q50 := Tropic.spot_intro q6 q17 13 (q13 - R.val (sumOn t f)) 27 rfl rfl
   have q58 := Tropic.checked q6 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))))) 27 rfl rfl
   have q60 := fun (q1 : ¬sumOn (s ∪ t) f = q3) => have q32 := (fun (q30 : Tropic.Good q6 false false q10) => q1 (@Iff.mpr _ _ (@RTrop.eq G _ q3) (@Iff.mpr _ _ (@Tropic.Op.eqSub q6 q8 q9) q30)) :); have q35 := (fun (q34 : q8 = R.val q3) =>
     q1 (@Iff.mpr _ _ (@RTrop.eq G _ q3) q34) :); have q36 := (Tropic.Op.impApp _ _ (@R.gap G (sumOn (s ∪ t) f) q3) (Iff.mpr (@Iff.refl _) q35) :); have q38 := (fun (q33 : ¬Tropic.Cmp q6 (v G) q12 q10) => @Iff.mp _ (¬¬Grow (v G) 1
     (q8 - R.val q3)) (@Iff.refl _) q36 (@Iff.mpr _ _ (@Iff.refl _) q33) :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q12 27 rfl rfl) _ _ (Tropic.spot_intro q6 q17 2 q10 27 rfl rfl) (byContradiction q38)
     (Tropic.Step.cmp_z _ _ _ _ q39) (Tropic.Mag.rootMark q6 (v G)) :); have q45 := (fun (q29 : Tropic.Cmp q6 q7 q10 q16) => have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 2 q10 27 rfl rfl) _ _
     (Tropic.spot_intro q6 q17 12 q16 27 rfl rfl) q29 q32 (Tropic.Mag.twoMark q6 (v G)) :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 12 q16 27 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q12 27 rfl rfl) q42
     (Tropic.Step.cmp_link _ _ _ _ q29 q32) _ (Tropic.Mag.plus _ _ _ _ q40 _ q41) q43 :); (Tropic.Mag.finish _ _ q44 :) :); have q46 := (Tropic.Lin.ofSmall q6 q17 false q10 true q16 (Tropic.Pack.spot (Nat.pow 27 12))
     (Tropic.spot_intro q6 q17 12 q16 27 rfl rfl) q45 :); have q49 := (fun (q47 : Tropic.Cmp q6 q7 q10 (q13 - R.val (sumOn t f))) => have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 q17 13 _ 27 rfl rfl) _ _
     (Tropic.spot_intro q6 q17 1 q12 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) B) (@Tropic.Step.cmp_link q6 q7 q10 _ q47 q32) _ (@Tropic.Mag.plus q6 q17 _ _ q40 _ (@Tropic.Mag.weak q6 q17 _ q7 q10 _
     (Tropic.spot_intro q6 q17 2 q10 27 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 13 _ 27 rfl rfl) q47 q32 (Tropic.Mag.twoMark q6 (v G)))) (@Tropic.checked q6 q17 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q48 :) :); have q55 := (fun
     (q4 : ¬Tropic.Cmp q6 q7 q10 q11) => have q51 := (Tropic.Lin.ofSmall q6 q17 false q10 false q11 (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.spot_intro q6 q17 0 q11 27 rfl rfl) q4 :); have q52 := (Tropic.Lin.plus q6 q17 false q10
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q50 q49) (Tropic.Pack.spot (Nat.pow 27 0)) q51 :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 12))) q46 _ q52 :); (Tropic.Lin.finish q6 q17 false q10 true (Tropic.Pack.spot (Nat.pow 27 2)) (@Tropic.spot_intro q6 _ 2 q10 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot
     (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0))
     (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Pack.spot (Nat.pow 27 0))))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q53) 0 (@Tropic.checked q6 q17 _ 27 rfl rfl) q32 :) :);
     have q56 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q55) q32 :); have q57 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 2 q10 27 rfl rfl) _ _ (Tropic.spot_intro q6 q17 0 q11 27 rfl rfl) (byContradiction q55) q32
     (Tropic.Mag.twoMark q6 (v G)) :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q11 27 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q12 27 rfl rfl) q39 q56 _ (Tropic.Mag.plus _ _ _ _ q40 _ q57) q58 :);
     (Tropic.Mag.finish _ _ q59 :)
   exact byContradiction q60)


theorem sumOn_sdiff (hf : Legal f) (h : s ⊆ t) :
    sumOn (t \ s) f + sumOn s f = sumOn t f := by
  have e : t \ s ∪ s = t := by (suffices q0 : ∀ {I : Type u} {s t : Finset I}, (∀ ⦃i : I⦄, i ∈ s → i ∈ t) → t \ s ∪ s = t from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   have q40 := fun (q1 : ShelfModel.Stage) => have q38 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q36 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset (q2 (q4.run i)))
                                     (q6 : Rep q4.stage s q5) => have q34 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Finset (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage t q8) => have q21 := (fun (q10 : Obj.El I)
                                     (q11 : Reidx q7.stage) (q12 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run (q11.run i)))) (q13 : Rep q11.stage q10 q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
                                     (Type u)) _ I _ (fun i => q2 (q4.run (q7.run (q11.run i)))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ =>
                                     Finset ρ.2) (HFinset I) _ s _ (fun i => q5 (q7.run (q11.run i))) q14 (Rep.reidx (Rep.reidx q6 q7) q11) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q10 _ q12 q15 q13 :);
                                     have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ t _ (fun i => q8 (q11.run i)) q14
                                     (Rep.reidx q9 q11) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q10 _ q12 q18 q13 :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q19 :);
                                     (Transfer.tr_arrow _ _ _ _ q17 q20 :) :); have q22 := (Transfer.tr_all _ _ (fun ⦃i⦄ => i ∈ s → i ∈ t) (fun i ⦃i_1⦄ => i_1 ∈ q5 (q7.run i) → i_1 ∈ q8 i) (Rep.reidx (Rep.reidx q3 q4) q7) q21 :);
                                     have q33 := (fun (q23 : Reidx q7.stage) (q24 : ∀ (i : ShelfModel.Sample) ⦃i_1 : q2 (q4.run (q7.run (q23.run i)))⦄, i_1 ∈ q5 (q7.run (q23.run i)) → i_1 ∈ q8 (q23.run i)) =>
                                     have q25 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run (q7.run (q23.run i)))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx
                                     (Rep.reidx q3 q4) q7) q23) :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instSDiffEl._proof_1 I t s) _ (@Transfer.Prog.models_push _ _ _ _ _ s _ _
                                     (@Transfer.Prog.models_push _ _ _ _ _ t _ _ q25 (@Rep.reidx _ _ _ t q8 q9 q23)) (@Rep.reidx _ _ _ s _ (Rep.reidx q6 q7) q23)) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2)
                                     (HFinset I) _ (t \ s) _ (fun i => q8 (q23.run i) \ q5 (q7.run (q23.run i))) q25 q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) (HFinset I) _ s _ (fun i => q5 (q7.run
                                     (q23.run i))) q27 (Rep.reidx (Rep.reidx q6 q7) q23) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instUnionEl._proof_1 I (t \ s) s) _ q28 :); have q30 := (Transfer.tr_eq _ _ _ _ _ _ q29
                                     (Rep.reidx q9 q23) :); have q32 := (Transfer.finish _ _ q30 (fun (q31 : ShelfModel.Sample) => q0 (q24 q31)) :); (Transfer.doneBase q23.stage _ q32 :) :); (Transfer.dischargeProof _ _ _ h _ q22 q33 :) :);
                                     (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _)
                                     (@Rep.reidx q1 _ _ I q2 q3 q4))) q34 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2
                                     (@Transfer.Prog.models_empty q1) q3)) q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q38 :)
                                   exact Transfer.doneClose _ _ q40); rename_i qc1 qc0; clear I s t qc1 qc0 f sumOn_sdiff hf h; intro I s t h); exact Finset.sdiff_union_of_subset h
  simpa only [e] using
    (sumOn_union (s:=t \ s) (t:=s) hf (fun i hi => (HFinset.mem_sdiff.mp hi).2)).symm

theorem sumOn_subset (hf : Legal f) (h : s ⊆ t) (z : ∀ i ∈ t, i ∉ s → f i = 0) :
    sumOn s f = sumOn t f := by
  rw [← sumOn_sdiff hf h]
  rw [sumOn_congr (t \ s) hf (g:=fun _ => 0) (by exact fun I_1 => plot_fun fun J r x a => legal_auto 0 J)
    (fun i hi => (HFinset.mem_sdiff.mp hi).elim (z i)),sumOn_const,mul_zero,zero_add]

theorem sumOn_le_of_subset (hf : Legal f) (h : s ⊆ t) (z : ∀ i ∈ t, i ∉ s → 0 ≤ f i) :
    sumOn s f ≤ sumOn t f := by
  rw [← sumOn_sdiff hf h]
  exact le_add_of_nonneg_left (sumOn_nonneg _ hf (fun i hi =>
    (HFinset.mem_sdiff.mp hi).elim (z i)))


theorem sumOn_mask {p : I → Prop} [DecidablePred p] (hp : Legal p)
    (e : ∀ i, i ∈ s ↔ i ∈ t ∧ p i) (hf : Legal f) :
    sumOn t (fun i => if p i then f i else 0) = sumOn s f :=
  (sumOn_subset (by exact fun I_1 => plot_fun fun J r x a => plot_ite (Plot.app (hp J) ‹Plot x›) (Plot.app (hf J) ‹Plot x›) (legal_auto 0 J) : Legal (fun i => if p i then f i else 0))
      (show s ⊆ t from fun i hi => ((e i).mp hi).1)
      (fun i hi n => if_neg (fun pi => n ((e i).mpr ⟨hi,pi⟩)))).symm.trans
    (sumOn_congr s (by exact fun I_1 => plot_fun fun J r x a => plot_ite (Plot.app (hp J) ‹Plot x›) (Plot.app (hf J) ‹Plot x›) (legal_auto 0 J)) hf (fun i hi => if_pos (((e i).mp hi).2)))

theorem sum_mask [G.Small I] {p : I → Prop} [DecidablePred p] (hp : Legal p)
    (e : ∀ i, i ∈ s ↔ p i) (hf : Legal f) :
    sum (fun i => if p i then f i else 0) = sumOn s f :=
  sumOn_mask hp (by simpa) hf

end

-- Products and dependent sums

instance (s : HFinset I) (t : HFinset J) [G.Light s] [G.Light t] :
    G.Light (HFinset.product s t) := by
  have e : (HFinset.card (HFinset.product s t) : ℝˢ) =
      (HFinset.card s : ℝˢ) * HFinset.card t := by (suffices q0 : ∀ {x8 : Type u}, ∀ {x9 : Type v}, ∀ (x10 : Finset x8), ∀ (x11 : Finset x9), @Eq ℝ (@Nat.cast ℝ _ (@Finset.card (x8 × x9) (x10 ×ˢ x11))) (Nat.cast (Finset.card x10) * Nat.cast
                                                      (Finset.card x11)) from (by
                                                       set_option backward.isDefEq.respectTransparency false in
                                                       let q12 := HFinset.product s t
                                                       have q13 := @hnatCast._proof_1 ℝ Real.instNatCast (HFinset.card q12)
                                                       have q24 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast (HFinset.card s)) (hnatCast (HFinset.card t))
                                                       have q25 := @hnatCast._proof_1 ℝ Real.instNatCast (HFinset.card s)
                                                       have q29 := @hnatCast._proof_1 ℝ Real.instNatCast (HFinset.card t)
                                                       have q48 := fun (q1 : ShelfModel.Stage) => have q46 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q44 := (fun (q4 : ShelfModel.Sample → Type v)
                                                         (q5 : Rep q1 J q4) => have q42 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Finset (q2 (q6.run i))) (q8 : Rep q6.stage s q7) => have q40 := (fun (q9 : Reidx q6.stage)
                                                         (q10 : (i : ShelfModel.Sample) → Finset (q4 (q6.run (q9.run i)))) (q11 : Rep q9.stage t q10) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
                                                         (Type u)) _ I _ (fun i => q2 (q6.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q6) q9) :); have q15 := (Transfer.Prog.models_push _ (fun ρ =>
                                                         Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q4 (q6.run (q9.run i))) q14 (Rep.reidx (Rep.reidx q5 q6) q9) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                         ρ.1.2 × ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type (max v u)) (GermKit.U.standard (Type (max v u))) _ (ProdObj I J) _ (fun i => q2 (q6.run
                                                         (q9.run i)) × q4 (q6.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) (HFinset I) _ s _ (fun i => q7
                                                         (q9.run i)) q15 (Rep.reidx q8 q9) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) (HFinset J) _ t _ q10 q18 q11 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _
                                                         (@HFinset.product._proof_1 I J s t) _ q19 :); have q21 := (@Transfer.Prog.models_push q9.stage ((_ : PUnit.{1}) × Type (max v u)) (fun ρ => Finset ρ.2) (HFinset (ProdObj I J))
                                                         (Transfer.Prog.push PUnit.{1} (fun ρ => Type (max v u)) (GermKit.U.standard (Type (max v u))) Transfer.Prog.empty (ProdObj I J)) q12 (fun i => ⟨PUnit.unit, q2 (q6.run (q9.run i)) × q4
                                                         (q6.run (q9.run i))⟩) (fun i => q7 (q9.run i) ×ˢ q10 i) q17 q20 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 (ProdObj I J) q12) _ q21 :);
                                                         have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card q12) _ (fun i => Finset.card (q7 (q9.run i) ×ˢ q10 i)) (@Transfer.Prog.models_empty q9.stage) q22 :);
                                                         have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 I s) _ (@Transfer.Prog.models_push _ _ _ _ _ s _ _ q14 (Rep.reidx q8 q9)) :);
                                                         have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card s) _ (fun i => Finset.card (q7 (q9.run i))) (@Transfer.Prog.models_empty q9.stage) q26 :);
                                                         have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (HFinset.card s)) _ (fun i => Nat.cast (Finset.card (q7 (q9.run i))))
                                                         (@Transfer.Prog.models_empty q9.stage) (Transfer.Prog.rep_read _ _ _ _ _ q25 _ q27) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _
                                                         (fun i => q4 (q6.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q5 q6) q9) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2)
                                                         (HFinset J) _ t _ q10 q30 q11 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 J t) _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                         (fixed ℕ) _ (HFinset.card t) _ (fun i => Finset.card (q10 i)) (@Transfer.Prog.models_empty q9.stage) q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                                                         (hnatCast (HFinset.card t)) _ (fun i => Nat.cast (Finset.card (q10 i))) q28 (Transfer.Prog.rep_read _ _ _ _ _ q29 _ q33) :); have q35 := (Transfer.tr_eq _ _ (hnatCast
                                                         (HFinset.card q12)) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q23) (Transfer.Prog.rep_read _ _ _ _ _ q24 _ q34) :); have q38 := (fun (q36 : ShelfModel.Sample) => @q0 (q2 (q6.run
                                                         (q9.run q36))) (q4 (q6.run (q9.run q36))) (q7 (q9.run q36)) (q10 q36) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q35 q38) :) :); (Transfer.discharge _ _ (HFinset J) _ _
                                                         (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ J q4 q5 q6))) q40 :) :);
                                                         (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2
                                                         (@Transfer.Prog.models_empty q1) q3)) q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) q44 :) :);
                                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q46 :)
                                                       exact Transfer.doneClose _ _ q48); rename_i qc1 qc0; clear I J instLightProduct s t qc1 qc0; intro I J s t); simp
  exact ⟨by rw [e]; exact (G.light_mod s).mul (G.light_mod t)⟩


theorem sumOn_product
    (s : HFinset I) (t : HFinset J) [G.Light s] [G.Light t]
    {f : (I ×ᵢ J) → G.R} (hf : Legal f) :
    sumOn (HFinset.product s t) f = sumOn s (fun i => sumOn t (fun j => f (ipair i j))) := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q1 := @light_small _ _ _ (@instLightProduct _ _ _ _ _ qi1 qi2)
   have q2 := @instSlimSupportCountOfTestableISubPred _ _ (@Small.testable _ _ q1)
   let q4 := ProdObj I J
   let q5 := fixed ℝ
   let q6 := Arr q4 q5
   let q8 := HFinset.product s t
   let q9 := count q8
   have q11 := @instLightProduct _ _ _ _ _ qi1 qi2
   have q18 := @instSlimSupportCountOfTestableISubPred _ _ (@Small.testable _ _ (@light_small _ _ _ qi2))
   have q28 := instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type u) × Type v)))
   let q29 := Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) J
   have q49 := instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × ρ.1.2)))
   have q127 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q128 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q127 }
   let q129 := Tropic.Step.one q128
   let q130 := R.val (sumOn s fun i => sumOn t fun j => f (ipair i j))
   let q134 := Tropic.Step.two q128
   let q135 := R.val (sumOn q8 f)
   let q136 := Tropic.Op.sub q128 q135 q130
   have q278 := fun (q3 : Obj.El q6) (q7 : ∀ x ∈ supp q9, AlmostEq (v G) (ieval q3 x) (R.val (f x))) => have q39 := (fun (q12 : Probe) => have q37 := (fun (q13 : Probe) (q14 : Obj.El (Arr q13.obj q12.obj)) (q15 : Obj.El q13.obj → Obj.El I)
     (q16 : Plot q15) => have q19 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard (Type v))) J q13 :); have q20 := (@legal_auto _ _ _ (instAllLegalEl (HMeasure J)) (count t) q13 :); have q34 := (fun (q21 : Probe) (q22 : Obj.El
     (Arr q21.obj q13.obj)) (q23 : Obj.El q21.obj → Obj.El J) (q24 : Plot q23) => have q27 := (fun (q25 : Obj.El q21.obj) => @ipair._proof_1 I J (q15 (ieval q22 q25)) (q23 q25) :); have q30 := (Plot.app
     (@legal_ieval_const q21.obj q13.obj q22 q21) (plot_id q21) :); have q31 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q28 q29 q21) (Plot.app (Plot.asLegal q16 q21) q30) :); have q32 := (Transfer.Prog.plot_push _
     (fun ρ => ρ.1.2) q31 q24 :); (@Plot.app _ _ _ _ _ _ _ _ (@legal_ieval_const q4 q5 q3 q21) (fun i => ipair (q15 (ieval q22 i)) (q23 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q27 q32) :) :); have q35 := (@plot_fun q13 (fun i => Obj.El J)
     (fun i x => Obj.El q5) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn J) (fun i x => instLawElInternalSpaceDyn q5) (fun i j => ieval q3 (ipair (q15 i) j)) q34 :); (@plot_heval _ _ _ (fun
     (q17 : Obj.El q13.obj) => q18) _ q19 q20 q35 :) :); (@plot_fun q12 (fun i => Obj.El I) (fun i x => Obj.El q5) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawElInternalSpaceDyn q5)
     (fun i i_1 => hsumOn t fun j => ieval q3 (ipair i_1 j)) q37 :) :); have q124 := (@congrArg _ Prop _ _ (fun _a => ∀ x ∈ _a, AlmostEq (v G) (ieval q3 x) (R.val (f x))) (@supp_count q4 q8) :); have q126 := (fun (q40 : Obj.El I)
     (q41 : q40 ∈ s) => have q55 := (fun (q42 : Probe) => have q53 := (fun (q43 : Probe) (q44 : Obj.El (Arr q43.obj q42.obj)) (q45 : Obj.El q43.obj → Obj.El J) (q46 : Plot q45) => have q48 := (fun (q47 : Obj.El q43.obj) =>
     @ipair._proof_1 I J q40 (q45 q47) :); have q50 := (@legal_auto _ _ _ q49 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => ρ.1.2) I q29 q40) q43 :); have q51 := (Transfer.Prog.plot_push _ (fun ρ =>
     ρ.1.2) q50 q46 :); (@Plot.app _ _ _ _ _ _ _ _ (@legal_ieval_const q4 q5 q3 q43) (fun i => ipair q40 (q45 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q48 q51) :) :); (@plot_fun q42 (fun i => Obj.El J) (fun i x => Obj.El q5)
     (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn J) (fun i x => instLawElInternalSpaceDyn q5) (fun i j => ieval q3 (ipair q40 j)) q53 :) :); have q125 := (fun (q56 : Obj.El J) (q57 : q56 ∈ t) =>
     have q123 := (fun (q58 : ShelfModel.Stage) => have q121 := (fun (q59 : ShelfModel.Sample → Type u) (q60 : Rep q58 I q59) => have q119 := (fun (q61 : Reidx q58) (q62 : (i : ShelfModel.Sample) → Finset (q59 (q61.run i)))
     (q63 : Rep q61.stage s q62) => have q117 := (fun (q64 : Reidx q61.stage) (q65 : (i : ShelfModel.Sample) → q59 (q61.run (q64.run i))) (q66 : Rep q64.stage q40 q65) => have q67 := (Transfer.Prog.models_push _ (fun ρ => Type u)
     (GermKit.U.standard (Type u)) _ I _ (fun i => q59 (q61.run (q64.run i))) (@Transfer.Prog.models_empty q64.stage) (Rep.reidx (Rep.reidx q60 q61) q64) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _
     (fun i => q62 (q64.run i)) q67 (Rep.reidx q63 q64) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q40 _ q65 q68 q66 :); have q70 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q69 :); have q116 := (fun
     (q71 : Reidx q64.stage) (q72 : ∀ (i : ShelfModel.Sample), q65 (q71.run i) ∈ q62 (q64.run (q71.run i))) => have q73 := (@Transfer.tr_std q71.stage (Type (v + 1)) (Type v) :); have q115 := (fun (q74 : ShelfModel.Sample → Type v)
     (q75 : Rep q71.stage J q74) => have q113 := (fun (q76 : Reidx q71.stage) (q77 : (i : ShelfModel.Sample) → Finset (q74 (q76.run i))) (q78 : Rep q76.stage t q77) => have q111 := (fun (q79 : Reidx q76.stage)
     (q80 : (i : ShelfModel.Sample) → q74 (q76.run (q79.run i))) (q81 : Rep q79.stage q56 q80) => have q82 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q74 (q76.run (q79.run i)))
     (@Transfer.Prog.models_empty q79.stage) (Rep.reidx (Rep.reidx q75 q76) q79) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset J) _ t _ (fun i => q77 (q79.run i)) q82 (Rep.reidx q78 q79) :);
     have q84 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ q56 _ q80 q83 q81 :); have q85 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q84 :); have q110 := (fun (q86 : Reidx q79.stage)
     (q87 : ∀ (i : ShelfModel.Sample), q80 (q86.run i) ∈ q77 (q79.run (q86.run i))) => have q88 := (Rep.reidx (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (Rep.reidx (Rep.reidx q60 q61) q64) q71) q76) q79) q86 :);
     have q89 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q59 (q61.run (q64.run (q71.run (q76.run (q79.run (q86.run i))))))) (@Transfer.Prog.models_empty q86.stage) q88 :);
     have q90 := (Rep.reidx (Rep.reidx (Rep.reidx q75 q76) q79) q86 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q74 (q76.run (q79.run (q86.run i)))) q89 q90 :);
     have q92 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type (max v u)) (GermKit.U.standard (Type (max v u))) _ q4 _ (fun i => q59 (q61.run (q64.run (q71.run
     (q76.run (q79.run (q86.run i)))))) × q74 (q76.run (q79.run (q86.run i)))) (@Transfer.Prog.models_empty q86.stage) q92 :); have q94 := (Rep.reidx (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s _
     (Rep.reidx q63 q64) q71) q76) q79) q86 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) (HFinset I) _ s _ (fun i => q62 (q64.run (q71.run (q76.run (q79.run (q86.run i)))))) q91 q94 :);
     have q96 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) (HFinset J) _ t _ (fun i => q77 (q79.run (q86.run i))) q95 (Rep.reidx (Rep.reidx q78 q79) q86) :); have q97 := (Transfer.Prog.rep_read _ _ _ _ _
     (@HFinset.product._proof_1 I J s t) _ q96 :); have q98 := (@Transfer.Prog.models_push q86.stage ((_ : PUnit.{1}) × Type (max v u)) (fun ρ => Finset ρ.2) (HFinset q4) (Transfer.Prog.push PUnit.{1} (fun ρ => Type (max v u))
     (GermKit.U.standard (Type (max v u))) Transfer.Prog.empty q4) q8 (fun i => ⟨PUnit.unit, q59 (q61.run (q64.run (q71.run (q76.run (q79.run (q86.run i)))))) × q74 (q76.run (q79.run (q86.run i)))⟩) (fun i => q62 (q64.run (q71.run (q76.run
     (q79.run (q86.run i))))) ×ˢ q77 (q79.run (q86.run i))) q93 q97 :); have q99 := (Rep.reidx (@Rep.reidx _ I _ q40 _ (@Rep.reidx _ I _ q40 _ (@Rep.reidx _ I _ q40 q65 q66 q71) q76) q79) q86 :); have q100 := (Transfer.Prog.models_push _
     (fun ρ => ρ.1.2) I _ q40 _ (fun i => q65 (q71.run (q76.run (q79.run (q86.run i))))) q91 q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ q56 _ (fun i => q80 (q86.run i)) q100 (Rep.reidx q81 q86) :);
     have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 I J q40 q56) _ q101 :); have q103 := (@Transfer.Prog.models_push q86.stage ((ρ : (_ : PUnit.{1}) × Type (max v u)) × Finset ρ.2) (fun ρ => ρ.1.2) q4 (Transfer.Prog.push
     ((_ : PUnit.{1}) × Type (max v u)) (fun ρ => Finset ρ.2) (HFinset q4) (Transfer.Prog.push PUnit.{1} (fun ρ => Type (max v u)) (GermKit.U.standard (Type (max v u))) Transfer.Prog.empty q4) q8) (ipair q40 q56) (fun i => ⟨⟨PUnit.unit, q59
     (q61.run (q64.run (q71.run (q76.run (q79.run (q86.run i)))))) × q74 (q76.run (q79.run (q86.run i)))⟩, q62 (q64.run (q71.run (q76.run (q79.run (q86.run i))))) ×ˢ q77 (q79.run (q86.run i))⟩) (fun i => (q65 (q71.run (q76.run (q79.run
     (q86.run i)))), q80 (q86.run i))) q98 q102 :); have q104 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q103 :); have q108 := (fun (q105 : ShelfModel.Sample) => have q106 := (And.intro (q72 (q76.run (q79.run
     (q86.run q105)))) (q87 q105) :); have q107 := (@Finset.mem_product (q59 (q61.run (q64.run (q71.run (q76.run (q79.run (q86.run q105))))))) (q74 (q76.run (q79.run (q86.run q105)))) (q62 (q64.run (q71.run (q76.run (q79.run
     (q86.run q105)))))) (q77 (q79.run (q86.run q105))) (q65 (q71.run (q76.run (q79.run (q86.run q105)))), q80 (q86.run q105)) :); (Iff.mpr q107 q106 :) :); (Transfer.doneBase q86.stage _ (Transfer.finish _ _ q104 q108) :) :);
     (Transfer.dischargeProof _ _ _ q57 _ q85 q110 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q75 q76) q111 :) :); (Transfer.discharge _ _ (HFinset J) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
     (PUnit.{1}) _ _ _ J _ q74 (@Transfer.Prog.models_empty _) q75)) q113 :) :); (Transfer.dischargeFixed _ _ _ _ _ q73 q115 :) :); (Transfer.dischargeProof _ _ _ q41 _ q70 q116 :) :); (Transfer.discharge _ _ _ _ _
     (Rep.reidx q60 q61) q117 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q58 _ _ _ _ (@Transfer.Prog.models_push q58 (PUnit.{1}) _ _ _ I _ q59 (@Transfer.Prog.models_empty q58) q60)) q119 :) :);
     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q58 (Type (u + 1)) (Type u)) q121 :) :); (Eq.mp q124 q7 _ (Transfer.doneClose _ _ q123) :) :); (@sumOn_approx _ _ _ qi2 _ _ q55 q125 :) :); let q131 := ((hsumOn s fun i => hsumOn t
     fun j => ieval q3 (ipair i j)) - q130 :); have q132 := (@Iff.mp _ (¬Tropic.Cmp q128 (v G) q129 q131) (@Iff.refl _) (@sumOn_approx _ _ _ qi1 _ _ q39 q126) :); let q137 := (hsumOn s fun i => hsumOn t fun j => ieval q3 (ipair i j) :);
     let q138 := (hsumOn q8 (ieval q3) - q135 :); have q139 := (Tropic.spot_intro q128 ({ base := 17, env := Tropic.fork q128 3 (Tropic.fork q128 1 (Tropic.fork q128 0 (fun h => q131) fun h => q129) (Tropic.fork q128 2 (fun h => q136)
                                                                                            fun h => q130)) (Tropic.fork q128 5 (Tropic.fork q128 4 (fun h => q135) fun h => Tropic.Op.sub q128 (hsumOn q8 (ieval q3)) q137) (Tropic.fork q128 6
     (fun h => q137) (Tropic.fork q128 7 (fun h => hsumOn q8 (ieval q3)) fun h => q138))) }) 2 q136 17 rfl rfl :); have q140 := (Tropic.spot_intro q128
     ({ base := 17, env := Tropic.fork q128 3 (Tropic.fork q128 1 (Tropic.fork q128 0 (fun h => q131) fun h => q129) (Tropic.fork q128 2 (fun h => q136) fun h => q130)) (Tropic.fork q128 5 (Tropic.fork q128 4 (fun h => q135) fun h =>
     Tropic.Op.sub q128 (hsumOn q8 (ieval q3)) q137) (Tropic.fork q128 6 (fun h => q137) (Tropic.fork q128 7 (fun h => hsumOn q8 (ieval q3)) fun h => q138))) }) 3 q130 17 rfl rfl :); have q141 := (Tropic.spot_intro q128
     ({ base := 17, env := Tropic.fork q128 3 (Tropic.fork q128 1 (Tropic.fork q128 0 (fun h => q131) fun h => q129) (Tropic.fork q128 2 (fun h => q136) fun h => q130)) (Tropic.fork q128 5 (Tropic.fork q128 4 (fun h => q135) fun h =>
     Tropic.Op.sub q128 (hsumOn q8 (ieval q3)) q137) (Tropic.fork q128 6 (fun h => q137) (Tropic.fork q128 7 (fun h => hsumOn q8 (ieval q3)) fun h => q138))) }) 4 q135 17 rfl rfl :);
     have q142 := (Tropic.Lin.radd _ _ _ _ q139 _ _ q140 _ _ q141 (Tropic.Op.subRow q128 q135 q130) :); have q143 := (Tropic.Op.subRow q128 (hsumOn q8 (ieval q3)) q137 :); have q144 := (Tropic.spot_intro q128
     ({ base := 17, env := Tropic.fork q128 3 (Tropic.fork q128 1 (Tropic.fork q128 0 (fun h => q131) fun h => q129) (Tropic.fork q128 2 (fun h => q136) fun h => q130)) (Tropic.fork q128 5 (Tropic.fork q128 4 (fun h => q135) fun h =>
     Tropic.Op.sub q128 (hsumOn q8 (ieval q3)) q137) (Tropic.fork q128 6 (fun h => q137) (Tropic.fork q128 7 (fun h => hsumOn q8 (ieval q3)) fun h => q138))) }) 5 (Tropic.Op.sub q128 (hsumOn q8 (ieval q3)) q137) 17 rfl rfl :);
     have q145 := (Tropic.spot_intro q128 ({ base := 17, env := Tropic.fork q128 3 (Tropic.fork q128 1 (Tropic.fork q128 0 (fun h => q131) fun h => q129) (Tropic.fork q128 2 (fun h => q136) fun h => q130)) (Tropic.fork q128 5
     (Tropic.fork q128 4 (fun h => q135) fun h => Tropic.Op.sub q128 (hsumOn q8 (ieval q3)) q137) (Tropic.fork q128 6 (fun h => q137) (Tropic.fork q128 7 (fun h => hsumOn q8 (ieval q3)) fun h => q138))) }) 6 q137 17 rfl rfl :);
     have q146 := (Tropic.spot_intro q128 ({ base := 17, env := Tropic.fork q128 3 (Tropic.fork q128 1 (Tropic.fork q128 0 (fun h => q131) fun h => q129) (Tropic.fork q128 2 (fun h => q136) fun h => q130)) (Tropic.fork q128 5
     (Tropic.fork q128 4 (fun h => q135) fun h => Tropic.Op.sub q128 (hsumOn q8 (ieval q3)) q137) (Tropic.fork q128 6 (fun h => q137) (Tropic.fork q128 7 (fun h => hsumOn q8 (ieval q3)) fun h => q138))) }) 7 (hsumOn q8
     (ieval q3)) 17 rfl rfl :); have q147 := (Tropic.Lin.radd _ _ _ _ q144 _ _ q145 _ _ q146 q143 :); have q148 := (Tropic.Lin.rzPlus _ _ _ q142 _ (Tropic.Lin.rzNeg _ _ _ q147) :); have q149 := (Tropic.Lin.rzPlus _ _ _
     (@Tropic.Lin.radd q128 _ q138 _ (@Tropic.spot_intro q128 _ 8 q138 17 rfl rfl) q135 _ q141 _ _ q146 (@Tropic.Op.subRow q128 _ q135)) _ (@Tropic.Lin.rzNeg q128 _ _ (@Tropic.Lin.radd q128 _ q131 _
     (@Tropic.spot_intro q128 _ 0 q131 17 rfl rfl) q130 _ q140 q137 _ q145 (@Tropic.Op.subRow q128 q137 q130))) :); have q150 := (Tropic.Lin.ofZero _ _ false q136 _ (Tropic.Lin.rzPlus _ _ _ q148 _ q149) :); let q171 := (opackOn
     (HFinset.pred (supp q9)) (ieval q3) :); let q200 := (opackOn (HFinset.pred (supp (count s))) fun i => hsumOn t fun j => ieval q3 (ipair i j) :); have q248 := (fun (q151 : ShelfModel.Stage) => have q246 := (fun
     (q152 : ShelfModel.Sample → Type u) (q153 : Rep q151 I q152) => have q244 := (fun (q154 : ShelfModel.Sample → Type v) (q155 : Rep q151 J q154) => have q242 := (fun (q156 : Reidx q151) (q157 : (i : ShelfModel.Sample) → Finset (q152
     (q156.run i))) (q158 : Rep q156.stage s q157) => have q240 := (fun (q159 : Reidx q156.stage) (q160 : (i : ShelfModel.Sample) → Finset (q154 (q156.run (q159.run i)))) (q161 : Rep q159.stage t q160) =>
     have q162 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q152 (q156.run (q159.run i))) (@Transfer.Prog.models_empty q159.stage) (Rep.reidx (Rep.reidx q153 q156) q159) :);
     have q163 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q154 (q156.run (q159.run i))) q162 (Rep.reidx (Rep.reidx q155 q156) q159) :); have q164 := (Transfer.Prog.rep_readType _
     (fun ρ => ρ.1.2 × ρ.2) _ _ q163 :); have q165 := (Transfer.Prog.models_push _ (fun ρ => Type (max v u)) (GermKit.U.standard (Type (max v u))) _ q4 _ (fun i => q152 (q156.run (q159.run i)) × q154 (q156.run (q159.run i)))
     (@Transfer.Prog.models_empty q159.stage) q164 :); have q166 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => ℝ) q165 (@Transfer.tr_std q159.stage Type ℝ) :);
     have q167 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q166 :); have q239 := (fun (q168 : Reidx q159.stage) (q169 : (i : ShelfModel.Sample) → q152 (q156.run (q159.run (q168.run i))) × q154 (q156.run (q159.run
     (q168.run i))) → ℝ) (q170 : Rep q168.stage q3 q169) => have q172 := (Rep.reidx (Rep.reidx (Rep.reidx q153 q156) q159) q168 :); have q173 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i =>
     q152 (q156.run (q159.run (q168.run i)))) (@Transfer.Prog.models_empty q168.stage) q172 :); have q174 := (Rep.reidx (Rep.reidx (Rep.reidx q155 q156) q159) q168 :); have q175 := (Transfer.Prog.models_push _ (fun ρ => Type v)
     (GermKit.U.standard (Type v)) _ J _ (fun i => q154 (q156.run (q159.run (q168.run i)))) q173 q174 :); have q176 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q175 :); have q177 := (Transfer.Prog.models_push _ (fun ρ =>
     Type (max v u)) (GermKit.U.standard (Type (max v u))) _ q4 _ (fun i => q152 (q156.run (q159.run (q168.run i))) × q154 (q156.run (q159.run (q168.run i)))) (@Transfer.Prog.models_empty q168.stage) q176 :);
     have q178 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) (HFinset I) _ s _ (fun i => q157 (q159.run (q168.run i))) q175 (Rep.reidx (Rep.reidx q158 q159) q168) :); have q179 := (Transfer.Prog.models_push _ (fun ρ =>
     Finset ρ.1.2) (HFinset J) _ t _ (fun i => q160 (q168.run i)) q178 (Rep.reidx q161 q168) :); have q180 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.product._proof_1 I J s t) _ q179 :);
     have q181 := (@Transfer.Prog.models_push q168.stage ((_ : PUnit.{1}) × Type (max v u)) (fun ρ => Finset ρ.2) (HFinset q4) (Transfer.Prog.push PUnit.{1} (fun ρ => Type (max v u)) (GermKit.U.standard (Type
     (max v u))) Transfer.Prog.empty q4) q8 (fun i => ⟨PUnit.unit, q152 (q156.run (q159.run (q168.run i))) × q154 (q156.run (q159.run (q168.run i)))⟩) (fun i => q157 (q159.run (q168.run i)) ×ˢ q160 (q168.run i)) q177 q180 :);
     have q182 := (Transfer.Prog.rep_read _ _ _ _ _ (@count._proof_1 q4 q8) _ q181 :); have q183 := (@Transfer.Prog.models_push q168.stage ((_ : PUnit.{1}) × Type (max v u)) (fun ρ => FMeasure ρ.2) (HMeasure q4)
     (Transfer.Prog.push PUnit.{1} (fun ρ => Type (max v u)) (GermKit.U.standard (Type (max v u))) Transfer.Prog.empty q4) q9 (fun i => ⟨PUnit.unit, q152 (q156.run (q159.run (q168.run i))) × q154 (q156.run (q159.run (q168.run i)))⟩)
     (fun i => FMeasure.count (q157 (q159.run (q168.run i)) ×ˢ q160 (q168.run i))) q177 q182 :); have q196 := (fun (q184 : Obj.El q4) (q185 : Reidx q168.stage) (q186 : (i : ShelfModel.Sample) → q152 (q156.run (q159.run (q168.run
     (q185.run i)))) × q154 (q156.run (q159.run (q168.run (q185.run i))))) (q187 : Rep q185.stage q184 q186) => have q188 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q152 (q156.run
     (q159.run (q168.run (q185.run i))))) (@Transfer.Prog.models_empty q185.stage) (Rep.reidx q172 q185) :); have q189 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q154 (q156.run (q159.run
     (q168.run (q185.run i))))) q188 (Rep.reidx q174 q185) :); have q190 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q189 :); have q191 := (Transfer.Prog.models_push _ (fun ρ => Type (max u v)) (GermKit.U.standard (Type
     (max u v))) _ q4 _ (fun i => q152 (q156.run (q159.run (q168.run (q185.run i)))) × q154 (q156.run (q159.run (q168.run (q185.run i))))) (@Transfer.Prog.models_empty q185.stage) q190 :); have q192 := (Transfer.Prog.models_push _ (fun ρ =>
     Type) (GermKit.U.standard Type) _ q5 _ (fun i => ℝ) q191 (@Transfer.tr_std q185.stage Type ℝ) :); have q193 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q4 q5) _ q3 _ (fun i => q169 (q185.run i)) q192
     (@Rep.reidx _ q6 _ q3 q169 q170 q185) :); have q194 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q4 _ q184 _ q186 q193 q187 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q4 q5 q3 q184) _ q194 :) :);
     have q197 := (opackOn_rep q4 _ (ieval q3) _ _ _ q176 (@Transfer.tr_std q168.stage Type ℝ) q196 (HFinset.pred (supp q9)) :); have q198 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q6 _ q171 _ (fun i x => q169 i x) q183 q197 :);
     have q199 := (Transfer.Prog.rep_read _ _ _ _ _ (@eval._proof_1 q4 q9 q171) _ q198 :); have q201 := (Transfer.Prog.rep_read _ _ _ _ _ (@count._proof_1 I s) _ (@Transfer.Prog.models_push _ _ _ _ _ s _ _ q173 (Rep.reidx
     (Rep.reidx q158 q159) q168)) :); have q202 := (@Transfer.Prog.models_push q168.stage ((_ : PUnit.{1}) × Type u) (fun ρ => FMeasure ρ.2) (HMeasure I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard
     (Type u)) Transfer.Prog.empty I) (count s) (fun i => ⟨PUnit.unit, q152 (q156.run (q159.run (q168.run i)))⟩) (fun i => FMeasure.count (q157 (q159.run (q168.run i)))) q173 q201 :); have q230 := (fun (q203 : Obj.El I)
     (q204 : Reidx q168.stage) (q205 : (i : ShelfModel.Sample) → q152 (q156.run (q159.run (q168.run (q204.run i))))) (q206 : Rep q204.stage q203 q205) => let q207 := (opackOn (HFinset.pred (supp (count t))) fun j => ieval q3
     (ipair q203 j) :); have q208 := (Transfer.Prog.rep_read _ _ _ _ _ (@count._proof_1 J t) _ (@Transfer.Prog.models_push _ _ _ _ _ t _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _)
     (@Rep.reidx _ _ _ J _ q174 q204)) (@Rep.reidx _ _ _ t _ (Rep.reidx q161 q168) q204)) :); have q209 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q154 (q156.run (q159.run (q168.run
     (q204.run i))))) (@Transfer.Prog.models_empty q204.stage) (Rep.reidx q174 q204) :); have q210 := (@Transfer.Prog.models_push q204.stage ((_ : PUnit.{1}) × Type v) (fun ρ => FMeasure ρ.2) (HMeasure J)
     (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) (GermKit.U.standard (Type v)) Transfer.Prog.empty J) (count t) (fun i => ⟨PUnit.unit, q154 (q156.run (q159.run (q168.run (q204.run i))))⟩) (fun i => FMeasure.count (q160 (q168.run
     (q204.run i)))) q209 q208 :); have q226 := (fun (q211 : Obj.El J) (q212 : Reidx q204.stage) (q213 : (i : ShelfModel.Sample) → q154 (q156.run (q159.run (q168.run (q204.run (q212.run i)))))) (q214 : Rep q212.stage q211 q213) =>
     have q215 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q152 (q156.run (q159.run (q168.run (q204.run (q212.run i)))))) (@Transfer.Prog.models_empty q212.stage) (@Rep.reidx _ _ _ I _
     (@Rep.reidx _ _ _ I _ q172 q204) q212) :); have q216 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q154 (q156.run (q159.run (q168.run (q204.run (q212.run i)))))) q215 (Rep.reidx
     (Rep.reidx q174 q204) q212) :); have q217 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q216 :); have q218 := (Transfer.Prog.models_push _ (fun ρ => Type (max u v)) (GermKit.U.standard (Type (max u v))) _ q4 _ (fun i =>
     q152 (q156.run (q159.run (q168.run (q204.run (q212.run i))))) × q154 (q156.run (q159.run (q168.run (q204.run (q212.run i)))))) (@Transfer.Prog.models_empty q212.stage) q217 :); have q219 := (Transfer.Prog.models_push _ (fun ρ => Type)
     (GermKit.U.standard Type) _ q5 _ (fun i => ℝ) q218 (@Transfer.tr_std q212.stage Type ℝ) :); have q220 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q4 q5) _ q3 _ (fun i => q169 (q204.run (q212.run i))) q219
     (@Rep.reidx _ q6 _ q3 _ (@Rep.reidx _ q6 _ q3 q169 q170 q204) q212) :); have q221 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q203 _ (fun i => q205 (q212.run i)) q216 (@Rep.reidx _ I _ q203 q205 q206 q212) :);
     have q222 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ q211 _ q213 q221 q214 :); have q223 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 I J q203 q211) _ q222 :); have q224 := (@Transfer.Prog.models_push q212.stage
     ((ρ : (_ : (_ : PUnit.{1}) × Type (max u v)) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q4 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type (max u v)) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q4 q5) (Transfer.Prog.push
     ((_ : PUnit.{1}) × Type (max u v)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type (max u v)) (GermKit.U.standard (Type (max u v))) Transfer.Prog.empty q4) q5) q3) (ipair q203 q211) (fun i =>
     ⟨⟨⟨PUnit.unit, q152 (q156.run (q159.run (q168.run (q204.run (q212.run i))))) × q154 (q156.run (q159.run (q168.run (q204.run (q212.run i)))))⟩, ℝ⟩, q169 (q204.run (q212.run i))⟩) (fun i => (q205 (q212.run i), q213 i)) q220 q223 :);
     (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q4 q5 q3 (ipair q203 q211)) _ q224 :) :); have q227 := (opackOn_rep _ _ (fun j => ieval q3 (ipair q203 j)) _ _ (fun i j => q169 (q204.run i) (q205 i, j)) (Rep.reidx q174 q204)
     (@Transfer.tr_std q204.stage Type ℝ) q226 (HFinset.pred (supp (count t))) :); have q228 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr J q5) _ q207 _ (fun i j => q169 (q204.run i) (q205 i, j)) q210 q227 :);
     (Transfer.Prog.rep_read _ _ _ _ _ (@eval._proof_1 J (count t) q207) _ q228 :) :); have q231 := (opackOn_rep _ _ (fun i => hsumOn t fun j => ieval q3 (ipair i j)) _ _ (fun i i_1 => (FMeasure.count (q160 (q168.run i))).eval fun j =>
     q169 i (i_1, j)) q172 (@Transfer.tr_std q168.stage Type ℝ) q230 (HFinset.pred (supp (count s))) :); have q232 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr I q5) _ q200 _ (fun i i_1 => (FMeasure.count (q160
     (q168.run i))).eval fun j => q169 i (i_1, j)) q202 q231 :); have q233 := (Transfer.Prog.rep_read _ _ _ _ _ (@eval._proof_1 I (count s) q200) _ q232 :); have q234 := (Transfer.tr_eq _ _ (hsumOn q8 (ieval q3)) q137 _ _ q199 q233 :);
     have q237 := (fun (q235 : ShelfModel.Sample) => @Finset.sum_product (q154 (q156.run (q159.run (q168.run q235)))) ℝ (q152 (q156.run (q159.run (q168.run q235)))) Real.instAddCommMonoid (q157 (q159.run (q168.run q235))) (q160
     (q168.run q235)) (q169 q235) :); (Transfer.doneBase q168.stage _ (Transfer.finish _ _ q234 q237) :) :); (Transfer.discharge _ _ q6 _ _ q167 q239 :) :); (Transfer.discharge _ _ (HFinset J) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
     (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q151 _ _ J q154 q155 q156))) q240 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q151 _ _ _ _
     (@Transfer.Prog.models_push q151 (PUnit.{1}) _ _ _ I _ q152 (@Transfer.Prog.models_empty q151) q153)) q242 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q151 (Type (v + 1)) (Type v)) q244 :) :);
     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q151 (Type (u + 1)) (Type u)) q246 :) :); have q249 := (@Iff.mp _ (Tropic.Good q128 false false (Tropic.Op.sub q128 (hsumOn q8 (ieval q3)) q137)) (Tropic.Op.eqSub q128 (hsumOn q8
     (ieval q3)) q137) (Transfer.doneClose _ _ q248) :); have q250 := (Tropic.Lin.plus _ _ _ _ _ q150 (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Lin.ofGood _ _ _ q136 _ _ _ q144 q249) :); have q253 := (fun (q252 : Probe) =>
     @legal_ieval_const q4 q5 q3 q252 :); have q254 := (@Iff.mp _ (¬Tropic.Cmp q128 (v G) q129 q138) (@Iff.refl _) (@sumOn_approx _ _ _ q11 _ _ q253 (Eq.mp q124 q7)) :); have q268 := (Tropic.spot_intro q128
     ({ base := 17, env := Tropic.fork q128 3 (Tropic.fork q128 1 (Tropic.fork q128 0 (fun h => q131) fun h => q129) (Tropic.fork q128 2 (fun h => q136) fun h => q130)) (Tropic.fork q128 5 (Tropic.fork q128 4 (fun h => q135) fun h =>
     Tropic.Op.sub q128 (hsumOn q8 (ieval q3)) q137) (Tropic.fork q128 6 (fun h => q137) (Tropic.fork q128 7 (fun h => hsumOn q8 (ieval q3)) fun h => q138))) }) 8 q138 17 rfl rfl :); have q270 := (Tropic.spot_intro q128
     ({ base := 17, env := Tropic.fork q128 3 (Tropic.fork q128 1 (Tropic.fork q128 0 (fun h => q131) fun h => q129) (Tropic.fork q128 2 (fun h => q136) fun h => q130)) (Tropic.fork q128 5 (Tropic.fork q128 4 (fun h => q135) fun h =>
     Tropic.Op.sub q128 (hsumOn q8 (ieval q3)) q137) (Tropic.fork q128 6 (fun h => q137) (Tropic.fork q128 7 (fun h => hsumOn q8 (ieval q3)) fun h => q138))) }) 0 q131 17 rfl rfl :); have q277 := (fun (q10 : ¬sumOn q8 f = sumOn s fun i =>
     sumOn t fun j => f (ipair i j)) => have q257 := (fun (q255 : Tropic.Good q128 false false q136) => q10 (@Iff.mpr _ _ (@RTrop.eq G _ _) (@Iff.mpr _ _ (@Tropic.Op.eqSub q128 q135 q130) q255)) :); have q260 := (fun (q259 : q135 = q130) =>
     q10 (@Iff.mpr _ _ (@RTrop.eq G _ _) q259) :); have q261 := (Tropic.Op.impApp _ _ (@R.gap G _ _) (Iff.mpr (@Iff.refl _) q260) :); have q263 := (fun (q258 : ¬Tropic.Cmp q128 (v G) q129 q136) => @Iff.mp _ (¬¬Grow (v G) 1 (q135 - q130))
     (@Iff.refl _) q261 (@Iff.mpr _ _ (@Iff.refl _) q258) :); have q264 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q128 _ 1 q129 17 rfl rfl) _ _ q139 (byContradiction q263) (Tropic.Step.cmp_z _ _ _ _ q132) (Tropic.Mag.rootMark q128
     (v G)) :); have q267 := (fun (q251 : Tropic.Cmp q128 q134 q136 q138) => have q265 := (Tropic.Mag.plus _ _ _ _ q264 _ (@Tropic.Mag.weak q128 _ _ q134 q136 _ q139 q138 _ (@Tropic.spot_intro q128 _ 8 q138 17 rfl rfl) q251 q257
     (@Tropic.Mag.twoMark q128 _)) :); have q266 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q128 _ 8 q138 17 rfl rfl) _ _ (@Tropic.spot_intro q128 _ 1 q129 17 rfl rfl) q254 (Tropic.Step.cmp_link _ _ _ _ q251 q257) _ q265
     (@Tropic.checked q128 _ _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q266 :) :); have q269 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q268 q267 :); have q274 := (fun (q133 : ¬Tropic.Cmp q128 q134 q136 q131) =>
     have q271 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q270 q133 :); have q272 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) q269 (Tropic.Pack.spot (Nat.pow 17 0)) q271 :); (Tropic.Lin.finish q128
     ({ base := 17, env := Tropic.fork q128 3 (Tropic.fork q128 1 (Tropic.fork q128 0 (fun h => q131) fun h => q129) (Tropic.fork q128 2 (fun h => q136) fun h => q130)) (Tropic.fork q128 5 (Tropic.fork q128 4 (fun h => q135) fun h =>
     Tropic.Op.sub q128 (hsumOn q8 (ieval q3)) q137) (Tropic.fork q128 6 (fun h => q137) (Tropic.fork q128 7 (fun h => hsumOn q8 (ieval q3)) fun h => q138))) }) false q136 false (Tropic.Pack.spot (Nat.pow 17 2))
     (@Tropic.spot_intro q128 _ 2 q136 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 3)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))))) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8)))
     (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Lin.plus _ _ _ _ _ q250 _ q272) 0 (@Tropic.checked q128 _ _ 17 rfl rfl) q257 :) :); have q275 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q274) q257 :);
     have q276 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 17 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 17 rfl rfl) q132 q275 _ (@Tropic.Mag.plus q128 _ _ _ q264 _ (@Tropic.Mag.weak q128 _ _ q134 q136 _ q139 q131 _ q270
     (byContradiction q274) q257 (@Tropic.Mag.twoMark q128 _))) (@Tropic.checked q128 _ _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q276 :) :); (byContradiction q277 :)
   exact @Exists.casesOn _ _ (fun x => sumOn q8 f = sumOn s fun i => sumOn t fun j => f (ipair i j)) (@Legal.approxRes_on _ _ _ q2 _ hf) q278)

theorem sum_prod
    [G.Small I] [G.Small J]
    {f : (I ×ᵢ J) → G.R} (hf : Legal f) :
    sum f = sum (fun i => sum (fun j => f (ipair i j))) := by
  have := G.small_hFinite I
  have := G.small_hFinite J
  have e : HFinset.product (HFinset.univ I) (HFinset.univ J) = HFinset.univ _ := by
    (suffices q0 : ∀ {I : Type u} {J : Type v} (this : Finite I) (this_1 : Finite J) (capture : Finite (Prod I J)), @Eq (Finset (Prod I J)) (@SProd.sprod (Finset I) (Finset J) (Finset (Prod I J)) (@Finset.instSProd I J) (@Finset.univ I
       (@Fintype.ofFinite I (HFinset.univ._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
       Type u) PUnit.unit I) this)))) (@Finset.univ J (@Fintype.ofFinite J (HFinset.univ._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type v) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type v) => Finite ρ.2)
       (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type v) PUnit.unit J) this_1))))) (@Finset.univ (Prod I J) (@Fintype.ofFinite (Prod I J) (HFinset.univ._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type (max u v)) (fun
       (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type (max u v)) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type (max u v)) PUnit.unit (Prod I J)) capture)))) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q19 := @HFinset.product._proof_1 I J (HFinset.univ I) (HFinset.univ J)
        let q26 := Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) J
        have q34 := @HFinset.univ._proof_2 _ (@instHFiniteProdObj _ _ qi1 this)
        have q36 := @instHFiniteProdObj _ _ qi1 this
        have q50 := fun (q1 : ShelfModel.Stage) => have q48 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q6 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
          (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q46 := (fun (q4 : ShelfModel.Sample → Type v) (q5 : Rep q1 J q4) => have q45 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), Finite (q2
          (q7.run i))) => have q9 := (Transfer.tr_fact (IsHFinite J) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ J q4 q5 q7))) :);
          have q44 := (fun (q10 : Reidx q7.stage) (q11 : ∀ (i : ShelfModel.Sample), Finite (q4 (q7.run (q10.run i)))) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q7.run
          (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q7) q10) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q4 (q7.run (q10.run i))) q12
          (Rep.reidx (Rep.reidx q5 q7) q10) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type (max u v)) (GermKit.U.standard (Type (max u v))) _
          (ProdObj I J) _ (fun i => q2 (q7.run (q10.run i)) × q4 (q7.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) q14 :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q15 :); have q42 := (fun
          (q17 : Reidx q10.stage) (q18 : ∀ (i : ShelfModel.Sample), Finite (q2 (q7.run (q10.run (q17.run i))) × q4 (q7.run (q10.run (q17.run i))))) => have q21 := (fun (q20 : ShelfModel.Sample) => q8 (q10.run (q17.run q20)) :);
          have q22 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q7.run (q10.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q7) q10) q17) :); have q23 := (@Transfer.Prog.models_assumeProof q17.stage ((_ : PUnit.{1}) × Type u) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard
          (Type u)) Transfer.Prog.empty I) qi1 (fun i => ⟨PUnit.unit, q2 (q7.run (q10.run (q17.run i)))⟩) q21 q22 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ qi1) _ q23 :);
          have q25 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q4 (q7.run (q10.run (q17.run i)))) q22 (Rep.reidx (Rep.reidx (Rep.reidx q5 q7) q10) q17) :);
          have q27 := (@Transfer.Prog.models_push q17.stage ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => Finset ρ.1.2) (HFinset I) q26 (HFinset.univ I) (fun i => ⟨⟨PUnit.unit, q2 (q7.run (q10.run (q17.run i)))⟩, q4 (q7.run (q10.run
          (q17.run i)))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (q2 (q7.run (q10.run (q17.run i)))) (Fintype.ofFinite (q2 (q7.run (q10.run (q17.run i)))))) q25 q24 :); have q29 := (fun (q28 : ShelfModel.Sample) => q11
          (q17.run q28) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q4 (q7.run (q10.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx
          (Rep.reidx q5 q7) q10) q17) :); have q31 := (@Transfer.Prog.models_assumeProof q17.stage ((_ : PUnit.{1}) × Type v) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) (GermKit.U.standard
          (Type v)) Transfer.Prog.empty J) this (fun i => ⟨PUnit.unit, q4 (q7.run (q10.run (q17.run i)))⟩) q29 q30 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ this) _ q31 :);
          have q33 := (@Transfer.Prog.models_push q17.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × Finset ρ.1.2) (fun ρ => Finset ρ.1.2) (HFinset J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ =>
          Finset ρ.1.2) (HFinset I) q26 (HFinset.univ I)) (HFinset.univ J) (fun (i : ShelfModel.Sample) => @Sigma.mk ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => Finset ρ.1.2) (⟨⟨PUnit.unit, q2 (q7.run (q10.run (q17.run i)))⟩, q4
          (q7.run (q10.run (q17.run i)))⟩) (@Finset.univ (q2 (q7.run (q10.run (q17.run i)))) (Fintype.ofFinite (q2 (q7.run (q10.run (q17.run i))))))) (fun (i : ShelfModel.Sample) => @Finset.univ (q4 (q7.run (q10.run (q17.run i))))
          (Fintype.ofFinite (q4 (q7.run (q10.run (q17.run i)))))) q27 q32 :); have q35 := (@Transfer.Prog.models_assumeProof q17.stage ((_ : PUnit.{1}) × Type (max u v)) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Type
          (max u v)) (GermKit.U.standard (Type (max u v))) Transfer.Prog.empty (ProdObj I J)) (@instHFiniteProdObj _ _ qi1 this) (fun i => ⟨PUnit.unit, q2 (q7.run (q10.run (q17.run i))) × q4 (q7.run (q10.run (q17.run i)))⟩) q18
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q17.stage) (@Transfer.Prog.rep_readType _ _ _ q26 _ q25)) :); have q37 := (Transfer.tr_eq _ _ (HFinset.product (HFinset.univ I) (HFinset.univ J))
          (HFinset.univ (ProdObj I J)) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q19 _ q33) (Transfer.Prog.rep_read _ _ _ _ _ q34 _ q35) :); have q40 := (fun (q38 : ShelfModel.Sample) => q0 (q8 (q10.run (q17.run q38))) (q11 (q17.run q38))
          (q18 q38) :); (Transfer.doneBase q17.stage _ (Transfer.finish _ _ q37 q40) :) :); (Transfer.dischargeProof _ _ _ (id (@instHFiniteProdObj _ _ qi1 this)) _ (Transfer.tr_fact (IsHFinite (ProdObj I J)) _ q16) q42 :) :);
          (Transfer.dischargeProof _ _ _ this _ q9 q44 :) :); (Transfer.dischargeProof _ _ _ qi1 _ q6 q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) q46 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q48 :)
        exact Transfer.doneClose _ _ q50); rename_i qc2 qc1 qc0; clear I J sum_prod qc2 qc1 f hf qc0 this; intro I J this this capture); ext; simp
  simpa only [e] using sumOn_product (HFinset.univ I) (HFinset.univ J) hf


section
variable [G.Small I] {B : I ⟶ᵢ fixed (Type v)}
  [h : ∀ i, G.Small (B i)]

instance : G.Small (ISigma B) := by
  have hi := G.small_hFinite I
  have hb : ∀ i, HFinite (B i) := fun i => G.small_hFinite _
  constructor
  · (suffices q0 : ∀ {I : Type u}, Finite I → ∀ {B : I → Type v}, (∀ (i : I), Finite (B i)) → Finite (Sigma B) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q44 := fun (q1 : ShelfModel.Stage) => have q42 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
          (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q41 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u)
          (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q8 := (@Transfer.tr_std q5.stage (Type (v + 1)) (Type v) :); have q9 := (Transfer.Prog.models_push _
          (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (fixed (Type v)) _ (fun i => Type v) q7 q8 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q39 := (fun (q11 : Reidx q5.stage)
          (q12 : (i : ShelfModel.Sample) → q2 (q5.run (q11.run i)) → Type v) (q13 : Rep q11.stage B q12) => have q26 := (fun (q14 : Obj.El I) (q15 : Reidx q11.stage) (q16 : (i : ShelfModel.Sample) → q2 (q5.run (q11.run (q15.run i))))
          (q17 : Rep q15.stage q14 q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q5.run (q11.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx
          (Rep.reidx (Rep.reidx q3 q5) q11) q15) :); have q19 := (@Transfer.tr_std q15.stage (Type (v + 1)) (Type v) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (fixed
          (Type v)) _ (fun i => Type v) q18 q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed (Type v))) _ B _ (fun i => q12 (q15.run i)) q20 (Rep.reidx q13 q15) :);
          have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q14 _ q16 q21 q17 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed (Type v)) B q14) _ q22 :); have q24 := (Transfer.Prog.models_push _
          (fun ρ => Type v) (GermKit.U.standard (Type v)) _ (ieval B q14) _ (fun i => q12 (q15.run i) (q16 i)) (@Transfer.Prog.models_empty q15.stage) q23 :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q24 :);
          (Transfer.tr_fact (IsHFinite (ieval B q14)) _ q25 :) :); have q27 := (@Transfer.tr_all q11.stage I (fun i => q2 (q5.run (q11.run i))) (fun i => HFinite (ieval B i)) (fun i i_1 => Finite (q12 i i_1)) (Rep.reidx
          (Rep.reidx q3 q5) q11) q26 :); have q38 := (fun (q28 : Reidx q11.stage) (q29 : ∀ (i : ShelfModel.Sample) (i_1 : q2 (q5.run (q11.run (q28.run i)))), Finite (q12 (q28.run i) i_1)) => have q30 := (Transfer.Prog.models_push _
          (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q5.run (q11.run (q28.run i)))) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q11) q28) :);
          have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) (Arr I (fixed (Type v))) _ B _ (fun i => q12 (q28.run i)) q30 (Rep.reidx q13 q28) :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Sigma ρ.2) _ _ q31 :);
          have q33 := (Transfer.Prog.models_push _ (fun ρ => Type (max v u)) (GermKit.U.standard (Type (max v u))) _ (ISigma B) _ (fun i => Sigma (q12 (q28.run i))) (@Transfer.Prog.models_empty q28.stage) q32 :);
          have q34 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q33 :); have q36 := (fun (q35 : ShelfModel.Sample) => q0 (q6 (q11.run (q28.run q35))) (q29 q35) :); have q37 := (Transfer.finish _ _ (Transfer.tr_fact (IsHFinite
          (ISigma B)) _ q34) q36 :); (Transfer.doneBase q28.stage _ q37 :) :); (Transfer.dischargeProof _ _ _ hb _ q27 q38 :) :); (Transfer.discharge _ _ (Arr I (fixed (Type v))) _ _ q10 q39 :) :);
          (Transfer.dischargeProof _ _ _ hi _ q4 q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q42 :)
        exact Transfer.doneClose _ _ q44); rename_i qc0; clear I qc0 B h instSmallISigma hi hb; intro I hi B hb); infer_instance
  · have e : (hcard (ISigma B) : ℝˢ) = hsum (fun i => hcard (B i)) := by
      (suffices q0 : ∀ {x9 : Type u}, ∀ {x10 : x9 → Type v}, (∀ (i : x9), Finite (x10 i)) → ∀ (x12 : Finite x9), @Eq ℝ (Nat.cast (Nat.card (Sigma x10))) (@FMeasure.eval x9 (@FMeasure.count x9 (@Finset.univ x9 (@Fintype.ofFinite x9
         (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x9⟩, x12⟩)))) (fun i => Nat.cast (Nat.card (x10 i)))) from (by
          set_option backward.isDefEq.respectTransparency false in
          let q10 := Arr I (fixed (Type v))
          have q30 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard (ISigma B))
          let q37 := count (HFinset.univ I)
          let q38 : (Obj.El (Arr I (fixed ℝ))) := opackOn (HFinset.pred (supp q37)) fun i => hnatCast (hcard (ieval B i))
          let q39 := Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I
          have q73 := fun (q1 : ShelfModel.Stage) => have q71 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ q2
            (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (fixed (Type v)) _ (fun i => Type v) q4 (@Transfer.tr_std q1 (Type (v + 1))
            (Type v)) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q70 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → Type v) (q9 : Rep q7.stage B q8) => have q23 := (fun
            (q11 : Obj.El I) (q12 : Reidx q7.stage) (q13 : (i : ShelfModel.Sample) → q2 (q7.run (q12.run i))) (q14 : Rep q12.stage q11 q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _
            (fun i => q2 (q7.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q7) q12) :); have q16 := (@Transfer.tr_std q12.stage (Type (v + 1)) (Type v) :); have q17 := (Transfer.Prog.models_push _
            (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (fixed (Type v)) _ (fun i => Type v) q15 q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q10 _ B _ (fun i => q8 (q12.run i)) q17
            (Rep.reidx q9 q12) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q11 _ q13 q18 q14 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed (Type v)) B q11) _ q19 :);
            have q21 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ (ieval B q11) _ (fun i => q8 (q12.run i) (q13 i)) (@Transfer.Prog.models_empty q12.stage) q20 :);
            have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q21 :); (Transfer.tr_fact (IsHFinite (ieval B q11)) _ q22 :) :); have q24 := (@Transfer.tr_all q7.stage I (fun i => q2 (q7.run i)) (fun i => HFinite (ieval B i))
            (fun i i_1 => Finite (q8 i i_1)) (Rep.reidx q3 q7) q23 :); have q69 := (fun (q25 : Reidx q7.stage) (q26 : ∀ (i : ShelfModel.Sample) (i_1 : q2 (q7.run (q25.run i))), Finite (q8 (q25.run i) i_1)) => have q27 := (Transfer.tr_fact
            (IsHFinite I) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ I _ (Rep.reidx q3 q7) q25))) :); have q68 := (fun
            (q28 : Reidx q25.stage) (q29 : ∀ (i : ShelfModel.Sample), Finite (q2 (q7.run (q25.run (q28.run i))))) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q7.run
            (q25.run (q28.run i)))) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q25) q28) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q10 _ B _ (fun i => q8 (q25.run
            (q28.run i))) q31 (Rep.reidx (Rep.reidx q9 q25) q28) :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Sigma ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type (max v u)) (GermKit.U.standard (Type
            (max v u))) _ (ISigma B) _ (fun i => Sigma (q8 (q25.run (q28.run i)))) (@Transfer.Prog.models_empty q28.stage) q33 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (ISigma B)) _ q34 :);
            have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard (ISigma B)) _ (fun i => Nat.card (Sigma (q8 (q25.run (q28.run i))))) (@Transfer.Prog.models_empty q28.stage) q35 :);
            have q40 := (@Transfer.Prog.models_assumeProof q28.stage ((_ : PUnit.{1}) × Type u) (fun ρ => Finite ρ.2) _ q39 hi (fun i => ⟨PUnit.unit, q2 (q7.run (q25.run (q28.run i)))⟩) q29 q31 :);
            have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ hi) _ q40 :); have q42 := (@Transfer.Prog.models_push q28.stage ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (HFinset I) q39 (HFinset.univ I) (fun i =>
            ⟨PUnit.unit, q2 (q7.run (q25.run (q28.run i)))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (q2 (q7.run (q25.run (q28.run i)))) (Fintype.ofFinite (q2 (q7.run (q25.run (q28.run i)))))) q31 q41 :);
            have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@count._proof_1 I (HFinset.univ I)) _ q42 :); have q44 := (@Transfer.Prog.models_push q28.stage ((_ : PUnit.{1}) × Type u) (fun ρ => FMeasure ρ.2) (HMeasure I) q39 q37 (fun i =>
            ⟨PUnit.unit, q2 (q7.run (q25.run (q28.run i)))⟩) (fun (i : ShelfModel.Sample) => @FMeasure.count (q2 (q7.run (q25.run (q28.run i)))) (@Finset.univ (q2 (q7.run (q25.run (q28.run i)))) (Fintype.ofFinite (q2 (q7.run (q25.run
            (q28.run i))))))) q31 q43 :); have q60 := (fun (q45 : Obj.El I) (q46 : Reidx q28.stage) (q47 : (i : ShelfModel.Sample) → q2 (q7.run (q25.run (q28.run (q46.run i))))) (q48 : Rep q46.stage q45 q47) =>
            have q49 := (@hnatCast._proof_1 ℝ Real.instNatCast (hcard (ieval B q45)) :); have q50 := (@Transfer.tr_std q46.stage (Type (v + 1)) (Type v) :); have q51 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q25) q28) q46 :);
            have q52 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q7.run (q25.run (q28.run (q46.run i))))) (@Transfer.Prog.models_empty q46.stage) q51 :);
            have q53 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (fixed (Type v)) _ (fun i => Type v) q52 q50 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q10 _ B _
            (fun i => q8 (q25.run (q28.run (q46.run i)))) q53 (Rep.reidx (Rep.reidx (Rep.reidx q9 q25) q28) q46) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q45 _ q47 q54 q48 :);
            have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed (Type v)) B q45) _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ (ieval B q45) _ (fun i => q8 (q25.run
            (q28.run (q46.run i))) (q47 i)) (@Transfer.Prog.models_empty q46.stage) q56 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (ieval B q45)) _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
            (fixed ℕ) _ (hcard (ieval B q45)) _ (fun i => Nat.card (q8 (q25.run (q28.run (q46.run i))) (q47 i))) (@Transfer.Prog.models_empty q46.stage) q58 :); (Transfer.Prog.rep_read _ _ _ _ _ q49 _ q59 :) :); have q61 := (opackOn_rep _ _
            (fun i => hnatCast (hcard (ieval B i))) _ _ (fun i i_1 => Nat.cast (Nat.card (q8 (q25.run (q28.run i)) i_1))) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q25) q28) (@Transfer.tr_std q28.stage Type ℝ) q60 (HFinset.pred
            (supp q37)) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr I (fixed ℝ)) _ q38 _ (fun i i_1 => Nat.cast (Nat.card (q8 (q25.run (q28.run i)) i_1))) q44 q61 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _
            (@eval._proof_1 I q37 q38) _ q62 :); have q64 := (Transfer.tr_eq _ _ (hnatCast (hcard (ISigma B))) (hsum fun i => hnatCast (hcard (ieval B i))) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q30 _ q36) q63 :); have q66 := (fun
            (q65 : ShelfModel.Sample) => q0 (q26 (q28.run q65)) (q29 q65) :); (Transfer.doneBase q28.stage _ (Transfer.finish _ _ q64 q66) :) :); (Transfer.dischargeProof _ _ _ hi _ q27 q68 :) :);
            (Transfer.dischargeProof _ _ _ hb _ q24 q69 :) :); (Transfer.discharge _ _ q10 _ _ q6 q70 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q71 :)
          exact Transfer.doneClose _ _ q73); rename_i qc0; clear I qc0 B h instSmallISigma hi hb; intro I B hb hi)
      let := Fintype.ofFinite I
      rw [Nat.card_sigma, Nat.cast_sum]
      rfl
    rw [e]
    exact heval_mod _ (by exact fun I_1 => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J)
      (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Type v) (fun ρ => ℕ) (fun ρ => Nat.card ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type v) (legal_auto Transfer.Prog.empty J) (Plot.app (legal_ieval_const B J) ‹Plot x›)))))
      (fun i _ => G.small_mod _)

theorem sum_sigma
    {f : ISigma B → G.R} (hf : Legal f) :
    sum f = sum (fun i => sum (fun j => f (ISigma.mk i j))) := by
  have := G.small_hFinite I
  have : ∀ i, HFinite (B i) := fun i => G.small_hFinite _
  have := G.small_hFinite (ISigma B)
  obtain ⟨a,h⟩ := hf.approxRes
  have e : hsum a = hsum (fun i => hsum (fun j => a (ISigma.mk i j))) := by
    (suffices q0 : ∀ {I : Type u} {B : I → Type v} (this : Finite (@Sigma I B)) (a : @Sigma I B → Real) (this_1 : Finite I) (capture : ∀ (i : I), Finite (B i)), @Eq Real (@FMeasure.eval (@Sigma I B) (@FMeasure.count (@Sigma I B)
       (@Finset.univ (@Sigma I B) (@Fintype.ofFinite (@Sigma I B) (HFinset.univ._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type (max u v)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type (max u v)) => Finite ρ.2)
       (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type (max u v)) PUnit.unit (@Sigma I B)) this))))) fun (x : @Sigma I B) => a x) (@FMeasure.eval I (@FMeasure.count I (@Finset.univ I (@Fintype.ofFinite I (HFinset.univ._proof_1
       (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type u) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type u) PUnit.unit I) this_1))))) fun (i : I) =>
       @FMeasure.eval (B i) (@FMeasure.count (B i) (@Finset.univ (B i) (@Fintype.ofFinite (B i) (HFinset.univ._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type v) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
       Type v) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type v) PUnit.unit (B i)) (capture i)))))) fun (j : B i) => a (@Sigma.mk I B i j)) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2
        let q10 := Arr I (fixed (Type v))
        let q14 := ISigma B
        let q23 := fixed ℝ
        let q29 := Arr q14 q23
        let q52 := count (HFinset.univ q14)
        let q53 := opackOn (HFinset.pred (supp q52)) (ieval a)
        let q82 := count (HFinset.univ I)
        let q83 := opackOn (HFinset.pred (supp q82)) fun i => hsum fun j => ieval a (ISigma.mk i j)
        have q150 := fun (q1 : ShelfModel.Stage) => have q148 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (fixed (Type v)) _ (fun i => Type v) q4 (@Transfer.tr_std q1 (Type (v + 1))
          (Type v)) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q147 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → Type v) (q9 : Rep q7.stage B q8) =>
          have q11 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q12 := (Transfer.Prog.models_push _
          (fun ρ => ρ.2 → Type v) q10 _ B _ q8 q11 q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Sigma ρ.2) _ _ q12 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type (max v u)) (GermKit.U.standard (Type
          (max v u))) _ q14 _ (fun i => Sigma (q8 i)) (@Transfer.Prog.models_empty q7.stage) q13 :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q15 :); have q145 := (fun (q17 : Reidx q7.stage)
          (q18 : ∀ (i : ShelfModel.Sample), Finite (Sigma (q8 (q17.run i)))) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q7.run (q17.run i)))
          (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q3 q7) q17) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q10 _ B _ (fun i => q8 (q17.run i)) q19 (Rep.reidx q9 q17) :);
          have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Sigma ρ.2) _ _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type (max u v)) (GermKit.U.standard (Type (max u v))) _ q14 _ (fun i => Sigma (q8 (q17.run i)))
          (@Transfer.Prog.models_empty q17.stage) q21 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q23 _ (fun i => ℝ) q22 (@Transfer.tr_std q17.stage Type ℝ) :);
          have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :); have q144 := (fun (q26 : Reidx q17.stage) (q27 : (i : ShelfModel.Sample) → Sigma (q8 (q17.run (q26.run i))) → ℝ) (q28 : Rep q26.stage a q27) =>
          have q30 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ I _ (Rep.reidx
          (Rep.reidx q3 q7) q17) q26))) :); have q143 := (fun (q31 : Reidx q26.stage) (q32 : ∀ (i : ShelfModel.Sample), Finite (q2 (q7.run (q17.run (q26.run (q31.run i)))))) => have q34 := (Rep.reidx (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q7) q17) q26) q31 :); have q48 := (fun (q35 : Obj.El I) (q36 : Reidx q31.stage) (q37 : (i : ShelfModel.Sample) → q2 (q7.run (q17.run (q26.run (q31.run (q36.run i)))))) (q38 : Rep q36.stage q35 q37) =>
          have q39 := (@Transfer.tr_std q36.stage (Type (v + 1)) (Type v) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q7.run (q17.run (q26.run (q31.run (q36.run i))))))
          (@Transfer.Prog.models_empty q36.stage) (@Rep.reidx _ _ _ I _ q34 q36) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (fixed (Type v)) _ (fun i => Type v) q40 q39 :);
          have q42 := (Rep.reidx (@Rep.reidx _ q10 _ B _ (@Rep.reidx _ q10 _ B _ (Rep.reidx q9 q17) q26) q31) q36 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q10 _ B _ (fun i => q8 (q17.run (q26.run (q31.run
          (q36.run i))))) q41 q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q35 _ q37 q43 q38 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed (Type v)) B q35) _ q44 :);
          have q46 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ (ieval B q35) _ (fun i => q8 (q17.run (q26.run (q31.run (q36.run i)))) (q37 i)) (@Transfer.Prog.models_empty q36.stage) q45 :);
          have q47 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q46 :); (Transfer.tr_fact (IsHFinite (ieval B q35)) _ q47 :) :); have q49 := (@Transfer.tr_all q31.stage I (fun i => q2 (q7.run (q17.run (q26.run (q31.run i)))))
          (fun i => HFinite (ieval B i)) (fun i i_1 => Finite (q8 (q17.run (q26.run (q31.run i))) i_1)) q34 q48 :); have q141 := (fun (q50 : Reidx q31.stage) (q51 : ∀ (i : ShelfModel.Sample) (i_1 : q2 (q7.run (q17.run (q26.run (q31.run
          (q50.run i)))))), Finite (q8 (q17.run (q26.run (q31.run (q50.run i)))) i_1)) => have q54 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q7.run (q17.run (q26.run (q31.run
          (q50.run i)))))) (@Transfer.Prog.models_empty q50.stage) (@Rep.reidx _ _ _ I _ q34 q50) :); have q55 := (Rep.reidx (@Rep.reidx _ q10 _ B _ (@Rep.reidx _ q10 _ B _ (Rep.reidx q9 q17) q26) q31) q50 :);
          have q56 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q10 _ B _ (fun i => q8 (q17.run (q26.run (q31.run (q50.run i))))) q54 q55 :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => Sigma ρ.2) _ _ q56 :);
          have q58 := (Transfer.Prog.models_push _ (fun ρ => Type (max u v)) (GermKit.U.standard (Type (max u v))) _ q14 _ (fun i => Sigma (q8 (q17.run (q26.run (q31.run (q50.run i)))))) (@Transfer.Prog.models_empty q50.stage) q57 :);
          have q60 := (fun (q59 : ShelfModel.Sample) => q18 (q26.run (q31.run (q50.run q59))) :); have q61 := (@Transfer.Prog.models_assumeProof q50.stage ((_ : PUnit.{1}) × Type (max u v)) (fun ρ => Finite ρ.2) _
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type (max u v)) (GermKit.U.standard (Type (max u v))) Transfer.Prog.empty q14) this (fun i => ⟨PUnit.unit, Sigma (q8 (q17.run (q26.run (q31.run (q50.run i)))))⟩) q60 q58 :);
          have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ this) _ q61 :); have q63 := (@Transfer.Prog.models_push q50.stage ((_ : PUnit.{1}) × Type (max u v)) (fun ρ => Finset ρ.2) (HFinset q14)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type (max u v)) (GermKit.U.standard (Type (max u v))) Transfer.Prog.empty q14) (HFinset.univ q14) (fun i => ⟨PUnit.unit, Sigma (q8 (q17.run (q26.run (q31.run (q50.run i)))))⟩) (fun
          (i : ShelfModel.Sample) => @Finset.univ (Sigma (q8 (q17.run (q26.run (q31.run (q50.run i)))))) (Fintype.ofFinite (Sigma (q8 (q17.run (q26.run (q31.run (q50.run i)))))))) q58 q62 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _
          (@count._proof_1 q14 (HFinset.univ q14)) _ q63 :); have q65 := (@Transfer.Prog.models_push q50.stage ((_ : PUnit.{1}) × Type (max u v)) (fun ρ => FMeasure ρ.2) (HMeasure q14) (Transfer.Prog.push PUnit.{1} (fun ρ => Type (max u v))
          (GermKit.U.standard (Type (max u v))) Transfer.Prog.empty q14) q52 (fun i => ⟨PUnit.unit, Sigma (q8 (q17.run (q26.run (q31.run (q50.run i)))))⟩) (fun (i : ShelfModel.Sample) => @FMeasure.count (Sigma (q8 (q17.run (q26.run (q31.run
          (q50.run i)))))) (@Finset.univ (Sigma (q8 (q17.run (q26.run (q31.run (q50.run i)))))) (Fintype.ofFinite (Sigma (q8 (q17.run (q26.run (q31.run (q50.run i))))))))) q58 q64 :); have q78 := (fun (q66 : Obj.El q14)
          (q67 : Reidx q50.stage) (q68 : (i : ShelfModel.Sample) → Sigma (q8 (q17.run (q26.run (q31.run (q50.run (q67.run i))))))) (q69 : Rep q67.stage q66 q68) => have q70 := (Transfer.Prog.models_push _ (fun ρ => Type u)
          (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q7.run (q17.run (q26.run (q31.run (q50.run (q67.run i))))))) (@Transfer.Prog.models_empty q67.stage) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ q34 q50) q67) :);
          have q71 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q10 _ B _ (fun i => q8 (q17.run (q26.run (q31.run (q50.run (q67.run i)))))) q70 (Rep.reidx q55 q67) :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Sigma ρ.2) _ _ q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type (max u v)) (GermKit.U.standard (Type (max u v))) _ q14 _ (fun i => Sigma (q8 (q17.run (q26.run (q31.run (q50.run (q67.run i)))))))
          (@Transfer.Prog.models_empty q67.stage) q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q23 _ (fun i => ℝ) q73 (@Transfer.tr_std q67.stage Type ℝ) :);
          have q75 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q29 _ a _ (fun i => q27 (q31.run (q50.run (q67.run i)))) q74 (@Rep.reidx _ q29 _ a _ (@Rep.reidx _ q29 _ a _ (@Rep.reidx _ q29 _ a q27 q28 q31) q50) q67) :);
          have q76 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q14 _ q66 _ q68 q75 q69 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q14 q23 a q66) _ q76 :) :); have q79 := (opackOn_rep q14 _ (ieval a) _ _ (fun i x => q27
          (q31.run (q50.run i)) x) q57 (@Transfer.tr_std q50.stage Type ℝ) q78 (HFinset.pred (supp q52)) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q29 _ q53 _ (fun i x => q27 (q31.run (q50.run i)) x) q65 q79 :);
          have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (@eval._proof_1 q14 q52 q53) _ q80 :); have q85 := (fun (q84 : ShelfModel.Sample) => q32 (q50.run q84) :); have q86 := (@Transfer.Prog.models_assumeProof q50.stage
          ((_ : PUnit.{1}) × Type u) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) qi1 (fun i => ⟨PUnit.unit, q2 (q7.run (q17.run (q26.run (q31.run
          (q50.run i)))))⟩) q85 q54 :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ qi1) _ q86 :); have q88 := (@Transfer.Prog.models_push q50.stage ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (HFinset I)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) (HFinset.univ I) (fun i => ⟨PUnit.unit, q2 (q7.run (q17.run (q26.run (q31.run (q50.run i)))))⟩) (fun (i : ShelfModel.Sample) =>
          @Finset.univ (q2 (q7.run (q17.run (q26.run (q31.run (q50.run i)))))) (Fintype.ofFinite (q2 (q7.run (q17.run (q26.run (q31.run (q50.run i)))))))) q54 q87 :); have q89 := (Transfer.Prog.rep_read _ _ _ _ _ (@count._proof_1 I
          (HFinset.univ I)) _ q88 :); have q90 := (@Transfer.Prog.models_push q50.stage ((_ : PUnit.{1}) × Type u) (fun ρ => FMeasure ρ.2) (HMeasure I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard
          (Type u)) Transfer.Prog.empty I) q82 (fun i => ⟨PUnit.unit, q2 (q7.run (q17.run (q26.run (q31.run (q50.run i)))))⟩) (fun (i : ShelfModel.Sample) => @FMeasure.count (q2 (q7.run (q17.run (q26.run (q31.run (q50.run i))))))
          (@Finset.univ (q2 (q7.run (q17.run (q26.run (q31.run (q50.run i)))))) (Fintype.ofFinite (q2 (q7.run (q17.run (q26.run (q31.run (q50.run i))))))))) q54 q89 :); have q132 := (fun (q91 : Obj.El I) (q92 : Reidx q50.stage)
          (q93 : (i : ShelfModel.Sample) → q2 (q7.run (q17.run (q26.run (q31.run (q50.run (q92.run i))))))) (q94 : Rep q92.stage q91 q93) => let q95 := (ieval B q91 :); have q96 := (qi2 q91 :); let q97 := (count (HFinset.univ q95) :);
          let q98 := (HFinset.pred (supp q97) :); let q99 := (opackOn q98 fun j => ieval a (ISigma.mk q91 j) :); have q100 := (@Transfer.tr_std q92.stage (Type (v + 1)) (Type v) :); have q101 := (Transfer.Prog.models_push _ (fun ρ =>
          Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q7.run (q17.run (q26.run (q31.run (q50.run (q92.run i))))))) (@Transfer.Prog.models_empty q92.stage) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ q34 q50) q92) :);
          have q102 := (Transfer.Prog.models_push _ (fun ρ => Type (v + 1)) (GermKit.U.standard (Type (v + 1))) _ (fixed (Type v)) _ (fun i => Type v) q101 q100 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q10 _ B _
          (fun i => q8 (q17.run (q26.run (q31.run (q50.run (q92.run i)))))) q102 (@Rep.reidx _ q10 _ B _ q55 q92) :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q91 _ q93 q103 q94 :);
          have q105 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed (Type v)) B q91) _ q104 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ q95 _ (fun i => q8 (q17.run (q26.run
          (q31.run (q50.run (q92.run i))))) (q93 i)) (@Transfer.Prog.models_empty q92.stage) q105 :); have q108 := (fun (q107 : ShelfModel.Sample) => q51 (q92.run q107) (q93 q107) :);
          have q109 := (@Transfer.Prog.models_assumeProof q92.stage ((_ : PUnit.{1}) × Type v) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) (GermKit.U.standard (Type v)) Transfer.Prog.empty q95) q96 (fun i =>
          ⟨PUnit.unit, q8 (q17.run (q26.run (q31.run (q50.run (q92.run i))))) (q93 i)⟩) q108 q106 :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ q96) _ q109 :);
          have q111 := (@Transfer.Prog.models_push q92.stage ((_ : PUnit.{1}) × Type v) (fun ρ => Finset ρ.2) (HFinset q95) (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) (GermKit.U.standard (Type v)) Transfer.Prog.empty q95)
          (HFinset.univ q95) (fun i => ⟨PUnit.unit, q8 (q17.run (q26.run (q31.run (q50.run (q92.run i))))) (q93 i)⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (q8 (q17.run (q26.run (q31.run (q50.run (q92.run i))))) (q93 i))
          (Fintype.ofFinite (q8 (q17.run (q26.run (q31.run (q50.run (q92.run i))))) (q93 i)))) q106 q110 :); have q112 := (Transfer.Prog.rep_read _ _ _ _ _ (@count._proof_1 q95 (HFinset.univ q95)) _ q111 :);
          have q113 := (@Transfer.Prog.models_push q92.stage ((_ : PUnit.{1}) × Type v) (fun ρ => FMeasure ρ.2) (HMeasure q95) (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) (GermKit.U.standard (Type v)) Transfer.Prog.empty q95) q97
          (fun i => ⟨PUnit.unit, q8 (q17.run (q26.run (q31.run (q50.run (q92.run i))))) (q93 i)⟩) (fun (i : ShelfModel.Sample) => @FMeasure.count (q8 (q17.run (q26.run (q31.run (q50.run (q92.run i))))) (q93 i)) (@Finset.univ (q8 (q17.run
          (q26.run (q31.run (q50.run (q92.run i))))) (q93 i)) (Fintype.ofFinite (q8 (q17.run (q26.run (q31.run (q50.run (q92.run i))))) (q93 i))))) q106 q112 :); have q128 := (fun (q114 : Obj.El q95) (q115 : Reidx q92.stage)
          (q116 : (i : ShelfModel.Sample) → q8 (q17.run (q26.run (q31.run (q50.run (q92.run (q115.run i)))))) (q93 (q115.run i))) (q117 : Rep q115.stage q114 q116) => have q118 := (Transfer.Prog.models_push _ (fun ρ => Type u)
          (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q7.run (q17.run (q26.run (q31.run (q50.run (q92.run (q115.run i)))))))) (@Transfer.Prog.models_empty q115.stage) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _
          (@Rep.reidx _ _ _ I _ q34 q50) q92) q115) :); have q119 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type v) q10 _ B _ (fun i => q8 (q17.run (q26.run (q31.run (q50.run (q92.run (q115.run i))))))) q118 (@Rep.reidx _ q10 _ B _
          (@Rep.reidx _ q10 _ B _ q55 q92) q115) :); have q120 := (Transfer.Prog.rep_readType _ (fun ρ => Sigma ρ.2) _ _ q119 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Type (max u v)) (GermKit.U.standard (Type
          (max u v))) _ q14 _ (fun i => Sigma (q8 (q17.run (q26.run (q31.run (q50.run (q92.run (q115.run i)))))))) (@Transfer.Prog.models_empty q115.stage) q120 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ q23 _ (fun i => ℝ) q121 (@Transfer.tr_std q115.stage Type ℝ) :); have q123 := (Rep.reidx (@Rep.reidx _ q29 _ a _ (@Rep.reidx _ q29 _ a _ (@Rep.reidx _ q29 _ a q27 q28 q31) q50) q92) q115 :);
          have q124 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q29 _ a _ (fun i => q27 (q31.run (q50.run (q92.run (q115.run i))))) q122 q123 :); have q125 := (Transfer.Prog.rep_read _ _ _ _ _ (@ISigma.mk._proof_1 I B q91 q114) _
          (@Transfer.Prog.models_push _ _ _ q95 _ q114 _ q116 (@Transfer.Prog.models_push _ _ _ I _ q91 _ _ q119 (@Rep.reidx _ I _ q91 q93 q94 q115)) q117) :); have q126 := (@Transfer.Prog.models_push q115.stage
          ((ρ : (_ : (_ : PUnit.{1}) × Type (max u v)) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q14 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type (max u v)) × Type) (fun ρ => ρ.1.2 → ρ.2) q29 (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type (max u v)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type (max u v)) (GermKit.U.standard (Type (max u v))) Transfer.Prog.empty q14) q23) a) (ISigma.mk q91 q114)
          (fun i => ⟨⟨⟨PUnit.unit, Sigma (q8 (q17.run (q26.run (q31.run (q50.run (q92.run (q115.run i)))))))⟩, ℝ⟩, q27 (q31.run (q50.run (q92.run (q115.run i))))⟩) (fun i => ⟨q93 (q115.run i), q116 i⟩) q124 q125 :);
          (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q14 q23 a (ISigma.mk q91 q114)) _ q126 :) :); have q129 := (opackOn_rep q95 _ (fun j => ieval a (ISigma.mk q91 j)) _ _ (fun i j => q27 (q31.run (q50.run (q92.run i)))
          ⟨q93 i, j⟩) q105 (@Transfer.tr_std q92.stage Type ℝ) q128 q98 :); have q130 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr q95 q23) _ q99 _ (fun i j => q27 (q31.run (q50.run (q92.run i))) ⟨q93 i, j⟩) q113 q129 :);
          (Transfer.Prog.rep_read _ _ _ _ _ (@eval._proof_1 q95 q97 q99) _ q130 :) :); have q133 := (opackOn_rep _ _ (fun i => hsum fun j => ieval a (ISigma.mk i j)) _ _ (fun (i : ShelfModel.Sample) => fun (x78 : q2 (q7.run (q17.run
          (q26.run (q31.run (q50.run i)))))) => @FMeasure.eval (q8 (q17.run (q26.run (q31.run (q50.run i)))) x78) (@FMeasure.count (q8 (q17.run (q26.run (q31.run (q50.run i)))) x78) (@Finset.univ (q8 (q17.run (q26.run (q31.run
          (q50.run i)))) x78) (Fintype.ofFinite (q8 (q17.run (q26.run (q31.run (q50.run i)))) x78)))) (fun j => q27 (q31.run (q50.run i)) ⟨x78, j⟩)) (@Rep.reidx _ _ _ I _ q34 q50) (@Transfer.tr_std q50.stage Type ℝ) q132 (HFinset.pred
          (supp q82)) :); have q134 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr I q23) _ q83 _ (fun (i : ShelfModel.Sample) => fun (x78 : q2 (q7.run (q17.run (q26.run (q31.run (q50.run i)))))) => @FMeasure.eval (q8 (q17.run
          (q26.run (q31.run (q50.run i)))) x78) (@FMeasure.count (q8 (q17.run (q26.run (q31.run (q50.run i)))) x78) (@Finset.univ (q8 (q17.run (q26.run (q31.run (q50.run i)))) x78) (Fintype.ofFinite (q8 (q17.run (q26.run (q31.run
          (q50.run i)))) x78)))) (fun j => q27 (q31.run (q50.run i)) ⟨x78, j⟩)) q90 q133 :); have q135 := (Transfer.Prog.rep_read _ _ _ _ _ (@eval._proof_1 I q82 q83) _ q134 :); have q136 := (Transfer.tr_eq _ _ (hsum (ieval a)) (hsum
          fun i => hsum fun j => ieval a (ISigma.mk i j)) _ _ q81 q135 :); have q139 := (fun (q137 : ShelfModel.Sample) => q0 (q18 (q26.run (q31.run (q50.run q137)))) (q27 (q31.run (q50.run q137))) (q32 (q50.run q137)) (q51 q137) :);
          (Transfer.doneBase q50.stage _ (Transfer.finish _ _ q136 q139) :) :); (Transfer.dischargeProof _ _ _ (fun (q33 : Obj.El I) => id (qi2 q33)) _ q49 q141 :) :); (Transfer.dischargeProof _ _ _ qi1 _ q30 q143 :) :);
          (Transfer.discharge _ _ q29 _ _ q25 q144 :) :); (Transfer.dischargeProof _ _ _ this _ (Transfer.tr_fact (IsHFinite q14) _ q16) q145 :) :); (Transfer.discharge _ _ q10 _ _ q6 q147 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q148 :)
        exact Transfer.doneClose _ _ q150); rename_i qc3 qc2 qc1 qc0; clear I qc3 B qc2 sum_sigma f hf qc1 qc0 this a h; intro I B this a this capture)
    simp only [FMeasure.eval_count]
    rw [Finset.sum_sigma' (f:=fun i j => a ⟨i,j⟩)]
    congr 1
    ext; simp
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   have q2 := @instSmallISigma _ _ qi1 _ qi2
   let q3 := sum fun i => sum fun j => f (ISigma.mk i j)
   have q32 := instAllLegalEl (fixed (Option ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v))))
   let q33 := Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Type v) (Arr I (fixed (Type v))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) B
   have q43 := fun (q4 : Probe) => have q41 := (fun (q5 : Probe) (q6 : Obj.El (Arr q5.obj q4.obj)) (q7 : Obj.El q5.obj → Obj.El I) (q8 : Plot q7) => have q12 := (fun (q9 : Obj.El q5.obj) => have q10 := (qi4 (q7 q9) :);
     have q11 := (@testable_sub _ (HFinset.pred (HFinset.univ (ieval B (q7 q9)))) (@Small.testable _ _ (qi2 (q7 q9))) :); (@instSlimSupportCountOfTestableISubPred _ _ q11 :) :); have q13 := (Plot.app (@legal_ieval_const I (fixed
     (Type v)) B q5) q8 :); have q17 := (fun (q14 : Obj.El q5.obj) => have q15 := (qi4 (q7 q14) :); (@count._proof_1 (ieval B (q7 q14)) (HFinset.univ (ieval B (q7 q14))) :) :); have q18 := (@legal_auto _ _ _ (instAllLegalEl (fixed
     (Option Unit))) Transfer.Prog.empty q5 :); have q19 := (Transfer.Prog.plot_push _ (fun ρ => Type v) q18 q13 :); have q21 := (fun (q20 : Obj.El q5.obj) => @HFinset.univ._proof_2 _ (qi4 (q7 q20)) :);
     have q23 := (@Transfer.Prog.plot_assumeProof _ _ (fun ρ => Finite ρ.2) _ _ (fun (q22 : Obj.El q5.obj) => qi4 (q7 q22)) q19 :); have q24 := (@Transfer.Prog.plot_push _ _ (fun ρ => Finset ρ.2) _ _ (fun i => HFinset.univ (ieval B
     (q7 i))) q19 (@Transfer.Prog.plot_read _ _ _ _ _ _ q21 q23) :); have q38 := (fun (q25 : Probe) (q26 : Obj.El (Arr q25.obj q5.obj)) (q27 : (j : Obj.El q25.obj) → Obj.El (ieval B (q7 (ieval q26 j)))) (q28 : Plot q27) => have q31 := (fun
     (q29 : Obj.El q25.obj) => @ISigma.mk._proof_1 I B (q7 (ieval q26 q29)) (q27 q29) :); have q34 := (Plot.app (@legal_ieval_const q25.obj q5.obj q26 q25) (plot_id q25) :); have q35 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2)
     (@legal_auto _ _ _ q32 q33 q25) (Plot.app (Plot.asLegal q8 q25) q34) :); have q36 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 ρ.2) q35 q28 :); (@Plot.app _ _ _ _ _ _ _ _ (@legal_ieval_const (ISigma B) (fixed ℝ) a q25) (fun i =>
     ISigma.mk (q7 (ieval q26 i)) (q27 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q31 q36) :) :); have q39 := (@plot_fun q5 (fun i => Obj.El (ieval B (q7 i))) (fun i x => Obj.El (fixed ℝ)) (internalSpace Dyn) (internalSpace Dyn) (fun i =>
     instLawElInternalSpaceDyn (ieval B (q7 i))) (fun i x => instLawElInternalSpaceDyn (fixed ℝ)) (fun i j => ieval a (ISigma.mk (q7 i) j)) q38 :); (@plot_heval _ _ _ q12 _ q13 (@Transfer.Prog.plot_read _ _ _ _ _ _ q17 q24) q39 :) :);
     (@plot_fun q4 (fun i => Obj.El I) (fun i x => Obj.El (fixed ℝ)) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawElInternalSpaceDyn (fixed ℝ)) (fun i i_1 => hsum fun j => ieval a
        (ISigma.mk i_1 j)) q41 :)
   have q52 := instAllLegalEl (fixed (Option ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) × ρ.1.2)))
   have q61 := fun (q44 : Obj.El I) => have q58 := (fun (q45 : Probe) => have q56 := (fun (q46 : Probe) (q47 : Obj.El (Arr q46.obj q45.obj)) (q48 : Obj.El q46.obj → Obj.El (ieval B q44)) (q49 : Plot q48) => have q51 := (fun
     (q50 : Obj.El q46.obj) => @ISigma.mk._proof_1 I B q44 (q48 q50) :); have q53 := (@legal_auto _ _ _ q52 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Type v)) (fun ρ => ρ.1.2) I q33 q44) q46 :);
     have q54 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 ρ.2) q53 q49 :); (@Plot.app _ _ _ _ _ _ _ _ (@legal_ieval_const (ISigma B) (fixed ℝ) a q46) (fun i => ISigma.mk q44 (q48 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q51 q54) :) :);
     (@plot_fun q45 (fun i => Obj.El (ieval B q44)) (fun i x => Obj.El (fixed ℝ)) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn (ieval B q44)) (fun i x => instLawElInternalSpaceDyn (fixed ℝ)) (fun i j =>
     ieval a (ISigma.mk q44 j)) q56 :) :); have q60 := (fun (q59 : Obj.El (ieval B q44)) => h (ISigma.mk q44 q59) :); (@sum_approx _ _ (qi2 q44) _ (qi4 q44) _ q58 q60 :)
   have q62 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q63 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q62 }
   let q64 := Tropic.Step.one q63
   let q65 := hsum fun i => hsum fun j => ieval a (ISigma.mk i j)
   let q66 := R.val q3
   let q67 := q65 - q66
   have q68 := @Iff.mp _ (¬Tropic.Cmp q63 (v G) q64 q67) (@Iff.refl _) (@sum_approx _ _ qi1 _ qi3 _ q43 q61)
   let q70 := Tropic.Step.two q63
   let q71 := R.val (sum f)
   let q72 := Tropic.Op.sub q63 q71 q66
   let q73 := Tropic.Op.sub q63 (hsum (ieval a)) q65
   let q74 := hsum (ieval a) - q71
   let q75 : (Tropic.Basis q63) := { base := 17, env := Tropic.fork q63 3 (Tropic.fork q63 1 (Tropic.fork q63 0 (fun h => q67) fun h => q64) (Tropic.fork q63 2 (fun h => q72) fun h => q66)) (Tropic.fork q63 5 (Tropic.fork q63 4 (fun h =>
     q71) fun h => q73) (Tropic.fork q63 6 (fun h => q65) (Tropic.fork q63 7 (fun h => hsum (ieval a)) fun h => q74))) }
   have q76 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q63 q75 2 q72 17 rfl rfl) _ _ (Tropic.spot_intro q63 q75 3 q66 17 rfl rfl) _ _ (Tropic.spot_intro q63 q75 4 q71 17 rfl rfl) (Tropic.Op.subRow q63 q71 q66)
   have q77 := Tropic.spot_intro q63 q75 7 (hsum (ieval a)) 17 rfl rfl
   have q78 := Tropic.Lin.radd q63 q75 q73 (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.spot_intro q63 q75 5 q73 17 rfl rfl) q65 (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.spot_intro q63 q75 6 q65 17 rfl rfl) (hsum (ieval a)) (Tropic.Pack.spot
     (Nat.pow 17 7)) q77 (Tropic.Op.subRow q63 (hsum (ieval a)) q65)
   have q79 := Tropic.Lin.rzNeg q63 q75 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))) q78
   have q80 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q63 q75 8 q74 17 rfl rfl) _ _ (Tropic.spot_intro q63 q75 4 q71 17 rfl rfl) _ _ q77 (Tropic.Op.subRow q63 (hsum (ieval a)) q71)
   have q81 := Tropic.Lin.rzPlus _ _ _ q80 _ (@Tropic.Lin.rzNeg q63 q75 _ (@Tropic.Lin.radd q63 q75 q67 _ (@Tropic.spot_intro q63 q75 0 q67 17 rfl rfl) q66 _ (Tropic.spot_intro q63 q75 3 q66 17 rfl rfl) q65 _
     (Tropic.spot_intro q63 q75 6 q65 17 rfl rfl) (@Tropic.Op.subRow q63 q65 q66)))
   have q82 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q76 _ q79) _ q81
   have q83 := @Iff.mp _ (Tropic.Good q63 false false q73) (Tropic.Op.eqSub q63 (hsum (ieval a)) q65) e
   have q84 := Tropic.Lin.ofGood _ _ _ q72 _ _ _ (Tropic.spot_intro q63 q75 5 q73 17 rfl rfl) q83
   have q85 := Tropic.Lin.plus q63 q75 false q72 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0))
     (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))))) (Tropic.Lin.ofZero _ _ false q72 _ q82) (Tropic.Pack.spot (Nat.pow 17 5)) q84
   have q88 := fun (q87 : Probe) => @legal_ieval_const (ISigma B) (fixed ℝ) a q87
   have q89 := @Iff.mp _ (¬Tropic.Cmp q63 (v G) q64 q74) (@Iff.refl _) (@sum_approx _ _ q2 _ this _ q88 h)
   have q101 := Tropic.checked q63 q75 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) 17 rfl rfl
   have q111 := fun (q1 : ¬sum f = q3) => have q92 := (fun (q90 : Tropic.Good q63 false false q72) => q1 (@Iff.mpr _ _ (@RTrop.eq G _ q3) (@Iff.mpr _ _ (@Tropic.Op.eqSub q63 q71 q66) q90)) :); have q95 := (fun (q94 : q71 = q66) => q1
     (@Iff.mpr _ _ (@RTrop.eq G _ q3) q94) :); have q96 := (Tropic.Op.impApp _ _ (@R.gap G (sum f) q3) (Iff.mpr (@Iff.refl _) q95) :); have q98 := (fun (q93 : ¬Tropic.Cmp q63 (v G) q64 q72) => @Iff.mp _ (¬¬Grow (v G) 1 (q71 - q66))
     (@Iff.refl _) q96 (@Iff.mpr _ _ (@Iff.refl _) q93) :); have q99 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q63 q75 1 q64 17 rfl rfl) _ _ (Tropic.spot_intro q63 q75 2 q72 17 rfl rfl) (byContradiction q98)
     (Tropic.Step.cmp_z _ _ _ _ q68) (Tropic.Mag.rootMark q63 (v G)) :); have q103 := (fun (q86 : Tropic.Cmp q63 q70 q72 q74) => have q100 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q63 q75 2 q72 17 rfl rfl) _ _
     (Tropic.spot_intro q63 q75 8 q74 17 rfl rfl) q86 q92 (Tropic.Mag.twoMark q63 (v G)) :); have q102 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q63 q75 8 q74 17 rfl rfl) _ _ (Tropic.spot_intro q63 q75 1 q64 17 rfl rfl) q89
     (Tropic.Step.cmp_link _ _ _ _ q86 q92) _ (Tropic.Mag.plus _ _ _ _ q99 _ q100) q101 :); (Tropic.Mag.finish _ _ q102 :) :); have q104 := (Tropic.Lin.ofSmall q63 q75 false q72 true q74 (Tropic.Pack.spot (Nat.pow 17 8))
     (Tropic.spot_intro q63 q75 8 q74 17 rfl rfl) q103 :); have q108 := (fun (q69 : ¬Tropic.Cmp q63 q70 q72 q67) => have q105 := (Tropic.Lin.ofSmall q63 q75 false q72 false q67 (Tropic.Pack.spot (Nat.pow 17 0))
     (Tropic.spot_intro q63 q75 0 q67 17 rfl rfl) q69 :); have q106 := (Tropic.Lin.plus q63 q75 false q72 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) q104 (Tropic.Pack.spot (Nat.pow 17 0)) q105 :);
     (Tropic.Lin.finish q63 q75 false q72 false (Tropic.Pack.spot (Nat.pow 17 2)) (@Tropic.spot_intro q63 _ 2 q72 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot
     (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))))) (Tropic.Pack.spot (Nat.pow 17 5)))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Lin.plus _ _ _ _ _ q85 _ q106) 0 (@Tropic.checked q63 q75 _ 17 rfl rfl) q92 :) :);
     have q109 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q108) q92 :); have q110 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 17 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 17 rfl rfl) q68 q109 _
     (@Tropic.Mag.plus q63 q75 _ _ q99 _ (@Tropic.Mag.weak q63 q75 _ q70 q72 _ (Tropic.spot_intro q63 q75 2 q72 17 rfl rfl) q67 _ (Tropic.spot_intro q63 q75 0 q67 17 rfl rfl) (byContradiction q108) q92 (Tropic.Mag.twoMark q63 (v G))))
     (@Tropic.checked q63 q75 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q110 :)
   exact byContradiction q111)

end


end Scale

section
variable [Testable I] (μ : HMeasure I) [G.ModMass μ]

theorem mass_mul_rexpect_normalize (h : 0 < mass μ) {f : I → G.R} (hf : Legal f) :
    G.res (mass μ) * rexpect (normalize μ h) f = reval μ f := by
  obtain ⟨a,ha,rfl⟩ := hf.liftRes
  let P := normalize μ h
  have m := heval_mod (HDist.measure P) (by exact fun I_1 => legal_ieval_const a I_1) (fun i _ => ha i)
  have e : mass μ * heval (HDist.measure P) a = heval μ a := by
    rw [show heval (HDist.measure P) a = _ from heval_normalize μ h (by exact fun I_1 => legal_ieval_const a I_1)]
    exact mul_div_cancel₀ _ h.ne'
  change G.res _ * reval (HDist.measure P) _ = _
  rw [reval_res _ (by exact fun I_1 => legal_ieval_const a I_1) ha, reval_res μ (by exact fun I_1 => legal_ieval_const a I_1) ha, ← Scale.res_mul (G.mod_mass μ) m, e]

theorem rexpect_normalize (h : 0 < mass μ) (m : G.res (mass μ) ≠ 0)
    {f : I → G.R} (hf : Legal f) :
    rexpect (normalize μ h) f = reval μ f / G.res (mass μ) := by
  rw [eq_div_iff m,mul_comm]; exact mass_mul_rexpect_normalize μ h hf

end


theorem Scale.light_card_pos (G : Scale) {s : HFinset I} [G.Light s] (h : ∃ i, i ∈ s) :
    0 < G.res (HFinset.card s) := by
  have e : 1 ≤ (HFinset.card s : ℝˢ) := by
    (suffices q0 : ∀ {x6 : Type u}, ∀ {x7 : Finset x6}, (∃ i, i ∈ x7) → @LE.le ℝ _ 1 (Nat.cast (Finset.card x7)) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q20 := @hnatCast._proof_1 ℝ Real.instNatCast (HFinset.card s)
        have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q28 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset (q2 (q4.run i))) (q6 : Rep q4.stage s q5) =>
          have q15 := (fun (q7 : Obj.El I) (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → q2 (q4.run (q8.run i))) (q10 : Rep q8.stage q7 q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
          (Type u)) _ I _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ (fun i => q5
          (q8.run i)) q11 (Rep.reidx q6 q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q7 _ q9 q12 q10 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q13 :) :); have q16 := (@Transfer.tr_ex q4.stage I
          (fun i => q2 (q4.run i)) (fun i => i ∈ s) (fun i i_1 => i_1 ∈ q5 i) (Rep.reidx q3 q4) q15 :); have q27 := (fun (q17 : Reidx q4.stage) (q18 : ∀ (i : ShelfModel.Sample), ∃ i_1, i_1 ∈ q5 (q17.run i)) =>
          have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q17.stage) (@Transfer.tr_std q17.stage ℝ 1) :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _
          (@HFinset.card._proof_1 I s) _ (@Transfer.Prog.models_push _ _ _ _ _ s _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty q17.stage) (@Rep.reidx _ _ _ I _ (Rep.reidx q3 q4) q17))
          (@Rep.reidx _ _ _ s q5 q6 q17)) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card s) _ (fun i => Finset.card (q5 (q17.run i))) (@Transfer.Prog.models_empty q17.stage) q21 :);
          have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (HFinset.card s)) _ (fun i => Nat.cast (Finset.card (q5 (q17.run i)))) q19 (Transfer.Prog.rep_read _ _ _ _ _ q20 _ q22) :);
          have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q23 :); have q26 := (Transfer.finish _ _ q24 (fun (q25 : ShelfModel.Sample) => q0 (q18 q25)) :); (Transfer.doneBase q17.stage _ q26 :) :);
          (Transfer.dischargeProof _ _ _ h _ q16 q27 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2
          (@Transfer.Prog.models_empty q1) q3)) q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q30 :)
        exact Transfer.doneClose _ _ q32); rename_i qc0; clear I light_card_pos s qc0 h; intro I s h); exact_mod_cast Finset.card_pos.mpr h
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 : (Hy ℝ) := hnatCast (HFinset.card s)
   let q3 := res G q2
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.one q6
   let q8 := R.val q3
   let q9 := q2 - q8
   let q10 := Tropic.Op.sub q6 q7 q2
   let q11 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q7) (Tropic.fork q6 2 (fun h => q10) (Tropic.fork q6 3 (fun h => q2) fun h => q8)) }
   have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q11 2 q10 11 rfl rfl) _ _ (Tropic.spot_intro q6 q11 3 q2 11 rfl rfl) _ _ (Tropic.spot_intro q6 q11 1 q7 11 rfl rfl) (Tropic.Op.subRow q6 q7 q2)
   have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q11 0 q9 11 rfl rfl) _ _ (Tropic.spot_intro q6 q11 4 q8 11 rfl rfl) _ _ (Tropic.spot_intro q6 q11 3 q2 11 rfl rfl) (Tropic.Op.subRow q6 q2 q8)
   have q14 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q12 _ q13)
   have q20 := @Iff.mp (1 ≤ q2) (Tropic.Good q6 true true q10) (Tropic.Op.leSub q6 q7 q2) e
   have q21 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q6 q11 2 q10 11 rfl rfl) q20
   have q27 := @Iff.mp _ (¬Tropic.Cmp q6 (v G) q7 q9) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@res_approx G q2) (@light_mod I G s qi1))
   let q28 := Tropic.Step.two q6
   have q31 := Tropic.checked q6 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 1))))) 11 rfl rfl
   have q33 := fun (q1 : ¬0 < q3) => have q17 := (fun (q15 : ¬Tropic.Good q6 true true q8) => q1 (@Iff.mpr _ _ (@RTrop.lt G _ q3) (@Iff.mpr _ _ (@Tropic.Op.ltNot q6 _ q8) q15)) :); have q18 := (Tropic.Lin.ofGood q6 q11 true q7 true q8
     (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q6 q11 4 q8 11 rfl rfl) (byContradiction q17) :); have q19 := (Tropic.Lin.plus _ _ _ _ _ q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q18 :); have q25 := (fun
     (q4 : ¬Tropic.Promo q6 true q7 q9) => have q22 := (Tropic.Lin.ofNotPromo q6 q11 q7 true q9 (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.spot_intro q6 q11 0 q9 11 rfl rfl) q4 :); have q23 := (Tropic.Lin.plus q6 q11 true q7
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q21 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q22 :); (Tropic.Lin.finish q6 q11 true q7 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q6 _ 1 q7 11 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q23) 0 (@Tropic.checked q6 q11 _ 11 rfl rfl) (Tropic.Step.pos_one q6) :) :);
     have q26 := (Tropic.Step.promo_cmp _ _ _ _ (byContradiction q25) :); have q29 := (Tropic.Step.cmp_link _ q28 _ _ q26 (Tropic.Step.cmp_z _ _ _ _ q27) :); have q30 := (Tropic.Mag.weak _ _ _ q28 _ _
     (Tropic.spot_intro q6 q11 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q6 q11 0 q9 11 rfl rfl) q26 (Tropic.Step.cmp_z _ _ _ _ q27) (Tropic.Mag.twoMark q6 (v G)) :); have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q11 0 q9 11 rfl rfl) _ _ (Tropic.spot_intro q6 q11 1 q7 11 rfl rfl) q27 q29 _ q30 q31 :); (Tropic.Mag.finish _ _ q32 :)
   exact byContradiction q33)

theorem Scale.small_card_pos (G : Scale) (I : Obj) [G.Small I] [Nonempty I] :
    0 < G.res (hcard I) := by
  have := G.small_hFinite I
  rw [← HFinset.card_univ]
  exact G.light_card_pos ⟨Classical.ofNonempty,HFinset.mem_univ _⟩

theorem rexpect_uniform [Testable I] (s : HFinset I) [G.Light s] (h)
    {f : I → G.R} (hf : Legal f) :
    rexpect (HDist.uniform s h) f = Scale.sumOn s f / G.res (HFinset.card s) := by
  have m : 0 < mass (count s) := exists_mem_supp.mp (by simpa)
  have e : HDist.uniform s h = normalize (count s) m := by (suffices q0 : ∀ {I : Type u} (s : Finset I) (h : ∃ i, i ∈ s) (m : 0 < FMeasure.mass (FMeasure.count s)), FProb.uniform s (HDist.uniform._proof_1
                                                              ⟨⟨⟨PUnit.unit, I⟩, s⟩, h⟩) = FMeasure.normalize (FMeasure.count s) (normalize._proof_1 ⟨⟨⟨PUnit.unit, I⟩, FMeasure.count s⟩, m⟩) from (by
                                                               set_option backward.isDefEq.respectTransparency false in
                                                               let q20 := count s
                                                               let q23 := Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I
                                                               have q49 := fun (q1 : ShelfModel.Stage) => have q47 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q45 := (fun (q4 : Reidx q1)
                                                                 (q5 : (i : ShelfModel.Sample) → Finset (q2 (q4.run i))) (q6 : Rep q4.stage s q5) => have q15 := (fun (q7 : Obj.El I) (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → q2
                                                                 (q4.run (q8.run i))) (q10 : Rep q8.stage q7 q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run
                                                                 (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _
                                                                 (fun i => q5 (q8.run i)) q11 (Rep.reidx q6 q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q7 _ q9 q12 q10 :); (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                                 ρ.2 ∈ ρ.1.2) _ _ q13 :) :); have q16 := (@Transfer.tr_ex q4.stage I (fun i => q2 (q4.run i)) (fun i => i ∈ s) (fun i i_1 => i_1 ∈ q5 i) (Rep.reidx q3 q4) q15 :);
                                                                 have q44 := (fun (q17 : Reidx q4.stage) (q18 : ∀ (i : ShelfModel.Sample), ∃ i_1, i_1 ∈ q5 (q17.run i)) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _
                                                                 (fun i => 0) (@Transfer.Prog.models_empty q17.stage) (@Transfer.tr_std q17.stage ℝ 0) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
                                                                 (Type u)) _ I _ (fun i => q2 (q4.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q3 q4) q17) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                 (@count._proof_1 I s) _ (@Transfer.Prog.models_push _ _ _ _ _ s _ _ q21 (@Rep.reidx _ _ _ s q5 q6 q17)) :); have q24 := (@Transfer.Prog.models_push q17.stage
                                                                 ((_ : PUnit.{1}) × Type u) (fun ρ => FMeasure ρ.2) (HMeasure I) q23 q20 (fun i => ⟨PUnit.unit, q2 (q4.run (q17.run i))⟩) (fun i => FMeasure.count (q5 (q17.run i))) q21 q22 :);
                                                                 have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@mass._proof_1 I q20) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (mass q20) _ (fun i =>
                                                                 FMeasure.mass (FMeasure.count (q5 (q17.run i)))) q19 q25 :); have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q26 :); have q43 := (fun
                                                                 (q28 : Reidx q17.stage) (q29 : ∀ (i : ShelfModel.Sample), 0 < FMeasure.mass (FMeasure.count (q5 (q17.run (q28.run i))))) => have q31 := (fun (q30 : ShelfModel.Sample) => q18
                                                                 (q28.run q30) :); have q32 := (@Transfer.Prog.models_assumeProof q28.stage ((ρ : (_ : PUnit.{1}) × Type u) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (∃ i, i ∈ s)
                                                                 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (HFinset I) q23 s) h (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q17.run (q28.run i)))⟩, q5 (q17.run
                                                                 (q28.run i))⟩) q31 (@Transfer.Prog.models_push _ _ _ _ q23 s _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ I _
                                                                 (Rep.reidx (Rep.reidx q3 q4) q17) q28)) (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s q5 q6 q17) q28)) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                 (HDist.uniform._proof_2 _ h) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q4.run (q17.run
                                                                 (q28.run i)))) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q17) q28) :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                 (@count._proof_1 I s) _ (@Transfer.Prog.models_push _ _ _ _ q23 s _ _ q34 (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s q5 q6 q17) q28)) :);
                                                                 have q36 := (@Transfer.Prog.models_push q28.stage ((_ : PUnit.{1}) × Type u) (fun ρ => FMeasure ρ.2) (HMeasure I) q23 q20 (fun i => ⟨PUnit.unit, q2 (q4.run (q17.run
                                                                 (q28.run i)))⟩) (fun i => FMeasure.count (q5 (q17.run (q28.run i)))) q34 q35 :); have q37 := (@Transfer.Prog.models_assumeProof q28.stage
                                                                 ((ρ : (_ : PUnit.{1}) × Type u) × FMeasure ρ.2) (fun ρ => 0 < FMeasure.mass ρ.2) _ (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => FMeasure ρ.2)
                                                                 (HMeasure I) q23 q20) m (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q17.run (q28.run i)))⟩, FMeasure.count (q5 (q17.run (q28.run i)))⟩) q29 q36 :);
                                                                 have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (normalize._proof_2 _ m) _ q37 :); have q39 := (Transfer.tr_eq _ _ (HDist.uniform s h) (HMeasure.normalize q20 m) _ _ q33 q38 :);
                                                                 have q41 := (fun (q40 : ShelfModel.Sample) => q0 _ (q18 (q28.run q40)) (q29 q40) :); (Transfer.doneBase q28.stage _ (Transfer.finish _ _ q39 q41) :) :);
                                                                 (Transfer.dischargeProof _ _ _ m _ q27 q43 :) :); (Transfer.dischargeProof _ _ _ h _ q16 q44 :) :); (Transfer.discharge _ _ (HFinset I) _ _
                                                                 (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q45 :) :);
                                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q47 :)
                                                               exact Transfer.doneClose _ _ q49); rename_i qc1 qc0; clear I rexpect_uniform qc1 s qc0 h f hf m; intro I s h m); rfl
  rw [e, rexpect_normalize _ _ _ hf, mass_count]
  rw [mass_count]; exact (G.light_card_pos h).ne'

theorem rexpect_unif [Testable I] [G.Small I] [HFinite I] [Nonempty I]
    {f : I → G.R} (hf : Legal f) :
    rexpect (HDist.unif I) f = Scale.sum f / G.res (hcard I) := by
  rw [HDist.unif, rexpect_uniform _ _ hf, HFinset.card_univ]

end OAI.NumberTheory.RankCircuits.NSA
