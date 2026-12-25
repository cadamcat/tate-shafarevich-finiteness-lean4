-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.Rich.Petit
import Mathlib.Data.Finite.Sum
public import OAI.NumberTheory.RankCircuits.NSA.Scale

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w

def otherSide {I : Obj} (p : IPred I) : IPred I := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type _) × ((delta% ρ.2) → Prop)) (fun ρ => (delta% (delta% ρ.1).2) → Prop) (fun ρ i => ¬(delta% ρ.2) i) (Transfer.Prog.push
  ((_ : PUnit.{1}) × Type _) (fun ρ => (delta% ρ.2) → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) p) (IPred I) (by
                                                       (set_option backward.isDefEq.respectTransparency false in
                                                        have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type _)
                                                          (GermKit.U.standard (Type _)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _
                                                          (fun i => Prop) q4 (@Transfer.tr_std q1 Type Prop) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q15 := (fun (q7 : Reidx q1)
                                                          (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → Prop) (q9 : Rep q7.stage p q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _
                                                          (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                                          (fixed Prop) _ (fun i => Prop) q10 (@Transfer.tr_std q7.stage Type Prop) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :);
                                                          have q13 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ p _ q8 q10 q9 :); have q14 := (@Transfer.Prog.fits q7.stage ((ρ : (_ : PUnit.{1}) × Type _) × (ρ.2 → Prop))
                                                          (fun ρ => ρ.1.2 → Prop) (fun ρ i => ¬ρ.2 i) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _)
                                                          (GermKit.U.standard (Type _)) Transfer.Prog.empty I) p) (IPred I) (fun i => ⟨⟨PUnit.unit, q2 (q7.run i)⟩, q8 i⟩) q13 q12 :); (Transfer.doneBase q7.stage _ q14 :) :);
                                                          (Transfer.discharge _ _ (IPred I) _ _ q6 q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (_ + 1)) (Type _)) q16 :)
                                                        exact Transfer.doneClose _ _ q18))

theorem mem_other {I : Obj} {p : IPred I} {i : I} : i ∈ otherSide p ↔ i ∉ p := by (suffices q0 : ∀ {I : Type u_1} {p : I → Prop} {i : I}, (fun i => ¬p i) i ↔ ¬p i from (by
                                                                                      set_option backward.isDefEq.respectTransparency false in
                                                                                      let q5 := fixed Prop
                                                                                      have q31 := fun (q14 : ShelfModel.Stage) => have q29 := (fun (q15 : ShelfModel.Sample → Type u_1) (q16 : Rep q14 I q15) =>
                                                                                        have q17 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q15 (@Transfer.Prog.models_empty q14) q16 :);
                                                                                        have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => Prop) q17 (@Transfer.tr_std q14 Type Prop) :);
                                                                                        have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :); have q28 := (fun (q20 : Reidx q14) (q21 : (i : ShelfModel.Sample) → q15
                                                                                        (q20.run i) → Prop) (q22 : Rep q20.stage p q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _
                                                                                        (fun i => q15 (q20.run i)) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx q16 q20) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                                        (GermKit.U.standard Type) _ q5 _ (fun i => Prop) q23 (@Transfer.tr_std q20.stage Type Prop) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                        ρ.1.2 → ρ.2) _ _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ p _ q21 q23 q22 :);
                                                                                        have q27 := (@Transfer.Prog.fits q20.stage ((ρ : (_ : PUnit.{1}) × Type u_1) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (fun ρ i => ¬ρ.2 i)
                                                                                        (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard
                                                                                        (Type u_1)) Transfer.Prog.empty I) p) (IPred I) (fun i => ⟨⟨PUnit.unit, q15 (q20.run i)⟩, q21 i⟩) q26 q25 :); (Transfer.doneBase q20.stage _ q27 :) :);
                                                                                        (Transfer.discharge _ _ (IPred I) _ _ q19 q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 (Type (u_1 + 1)) (Type u_1)) q29 :)
                                                                                      have q55 := fun (q1 : ShelfModel.Stage) => have q53 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) =>
                                                                                        have q4 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                                                        have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => Prop) q4 (@Transfer.tr_std q1 Type Prop) :);
                                                                                        have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q52 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2
                                                                                        (q8.run i) → Prop) (q10 : Rep q8.stage p q9) => have q50 := (fun (q11 : Reidx q8.stage) (q12 : (i : ShelfModel.Sample) → q2 (q8.run (q11.run i)))
                                                                                        (q13 : Rep q11.stage i q12) => have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q31) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _
                                                                                        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty q11.stage) (@Rep.reidx _ _ _ I _ (Rep.reidx q3 q8) q11))
                                                                                        (@Rep.reidx _ _ _ p q9 q10 q11)) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2
                                                                                        (q8.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q8) q11) :); have q34 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                        Type) (GermKit.U.standard Type) _ q5 _ (fun i => Prop) q33 (@Transfer.tr_std q11.stage Type Prop) :); have q35 := (@Transfer.Prog.models_push q11.stage
                                                                                        ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I q5) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type)
                                                                                        (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) q5) (otherSide p)
                                                                                        (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q11.run i))⟩, Prop⟩) (fun i i_1 => ¬q9 (q11.run i) i_1) q34 q32 :); have q36 := (Transfer.Prog.models_push _
                                                                                        (fun ρ => ρ.1.1.2) I _ i _ q12 q35 q13 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q5 (otherSide p) i) _ q36 :);
                                                                                        have q38 := (Transfer.Prog.models_push _ (fun ρ => Prop) q5 _ (ieval (otherSide p) i) _ (fun i => ¬q9 (q11.run i) (q12 i))
                                                                                        (@Transfer.Prog.models_empty q11.stage) q37 :); have q39 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q38 :);
                                                                                        have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I q5) _ p _ (fun i => q9 (q11.run i)) q34 (Rep.reidx q10 q11) :);
                                                                                        have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q12 q40 q13 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                        (@ieval._proof_1 I q5 p i) _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Prop) q5 _ (ieval p i) _ (fun i => q9 (q11.run i) (q12 i))
                                                                                        (@Transfer.Prog.models_empty q11.stage) q42 :); have q44 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q43 :); have q45 := (Transfer.tr_iff
                                                                                        (i ∈ otherSide p) _ _ _ q39 (Transfer.tr_not (i ∈ p) _ q44) :); have q48 := (fun (q46 : ShelfModel.Sample) => @q0 (q2 (q8.run (q11.run q46))) (q9
                                                                                        (q11.run q46)) (q12 q46) :); (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q45 q48) :) :); (Transfer.discharge _ _ _ _ _
                                                                                        (Rep.reidx q3 q8) q50 :) :); (Transfer.discharge _ _ (IPred I) _ _ q7 q52 :) :);
                                                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q53 :)
                                                                                      exact Transfer.doneClose _ _ q55); clear I p i; intro I p i); rfl

/-- Splitting a legality problem along two branches. -/
theorem Legal.split {I : Obj} {α : I → Type u} {S : Space} [∀ i, Law (α i) S]
    (p : IPred I) {x : ∀ i, α i}
    (l : Legal (fun j : ISub p => x (ival j)))
    (r : Legal (fun j : ISub (otherSide p) => x (ival j))) : Legal x := by
  refine legal_fun fun P f hf => ?_
  obtain ⟨f,rfl⟩ := hf.internal
  have aux {p : IPred I} (l : Legal (fun j : ISub p => x (ival j))) (g : P ⟶ᵢ P)
      (h : ∀ j, f (g j) ∈ p) : Plot (fun j => x (f (g j))) := by
    have k := l.map (x := fun j => isub _ (h j)) (by exact Transfer.Prog.plot_read { ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type u_1) × (ρ.2 → Prop)) × ρ.1.2 // ρ.1.2 ρ.2 } (fun
                                                       (ρ : { ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type u_1) × (ρ.2 → Prop)) × ρ.1.2 // ρ.1.2 ρ.2 }) => Subtype ρ.1.1.2) (fun
                                                       (ρ : { ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type u_1) × (ρ.2 → Prop)) × ρ.1.2 // ρ.1.2 ρ.2 }) => ⟨ρ.1.2, isub._proof_1 ρ⟩) (Transfer.Prog.plot_assumeProof
      ((ρ : (ρ : (_ : PUnit.{1}) × Type u_1) × (ρ.2 → Prop)) × ρ.1.2) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type u_1) × (ρ.2 → Prop)) × ρ.1.2) => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type u_1) × (ρ.2 → Prop)) (fun
      (ρ : (ρ : (_ : PUnit.{1}) × Type u_1) × (ρ.2 → Prop)) => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun (ρ : (_ : PUnit.{1}) × Type u_1) => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun
      (ρ : PUnit.{1}) => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) p) P) (Plot.app (Plot.asLegal hf P) (Plot.app (legal_ieval_const g P) (plot_id P))))))
    exact (congrArg (fun t : P → I => Plot (fun j => x (t j)))
      (show (fun j => ival (isub _ (h j))) = fun j => f (g j) from
       funext fun _ => ival_isub ..)).mp k
  apply plot_locality (icomp p f)
  · intro g h; exact aux l g (by (suffices q0 : ∀ (capture : Type 3) {I : Type u_1} (p : I → Prop) (f : capture → I) (g : capture → capture), (∀ (i : capture), (p ∘ f) (g i)) → ∀ (j : capture), p (f (g j)) from (by
                                     set_option backward.isDefEq.respectTransparency false in
                                     let q4 := GermKit.U.standard (Type 3)
                                     let q8 := fixed Prop
                                     let q40 := Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) q4 Transfer.Prog.empty P.obj
                                     let q41 := Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => Type) (GermKit.U.standard Type) q40 q8
                                     have q92 := fun (q1 : ShelfModel.Stage) => have q90 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 P.obj q2) => have q88 := (fun (q5 : ShelfModel.Sample → Type u_1) (q6 : Rep q1 I q5) =>
                                       have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                       (GermKit.U.standard Type) _ q8 _ (fun i => Prop) q7 (@Transfer.tr_std q1 Type Prop) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q87 := (fun (q11 : Reidx q1)
                                       (q12 : (i : ShelfModel.Sample) → q5 (q11.run i) → Prop) (q13 : Rep q11.stage p q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ P.obj _ (fun i => q2 (q11.run i))
                                       (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q5 (q11.run i)) q14
                                       (Rep.reidx q6 q11) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q86 := (fun (q17 : Reidx q11.stage) (q18 : (i : ShelfModel.Sample) → q2 (q11.run
                                       (q17.run i)) → q5 (q11.run (q17.run i))) (q19 : Rep q17.stage f q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ P.obj _ (fun i => q2 (q11.run (q17.run i)))
                                       (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q3 q11) q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ P.obj _ (fun i => q2 (q11.run (q17.run i))) q20 (Rep.reidx
                                       (Rep.reidx q3 q11) q17) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q84 := (fun (q23 : Reidx q17.stage) (q24 : (i : ShelfModel.Sample) → q2 (q11.run (q17.run
                                       (q23.run i))) → q2 (q11.run (q17.run (q23.run i)))) (q25 : Rep q23.stage g q24) => have q50 := (fun (q26 : Obj.El P.obj) (q27 : Reidx q23.stage) (q28 : (i : ShelfModel.Sample) → q2 (q11.run (q17.run
                                       (q23.run (q27.run i))))) (q29 : Rep q27.stage q26 q28) => have q30 := (@ieval._proof_1 P.obj q8 (icomp p f) (ieval g q26) :); have q31 := (Rep.reidx (Rep.reidx (Rep.reidx
                                       (Rep.reidx q6 q11) q17) q23) q27 :); have q32 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q17) q23) q27 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ P.obj _ (fun i =>
                                       q2 (q11.run (q17.run (q23.run (q27.run i))))) (@Transfer.Prog.models_empty q27.stage) q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _
                                       (fun i => q5 (q11.run (q17.run (q23.run (q27.run i))))) q33 q31 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _ (fun i => Prop) q34
                                       (@Transfer.tr_std q27.stage Type Prop) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I q8) _ p _ (fun i => q12 (q17.run (q23.run (q27.run i)))) q35 (@Rep.reidx _ _ _ p _
                                       (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p q12 q13 q17) q23) q27) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr P.obj I) _ f _ (fun i => q18 (q23.run (q27.run i))) q36
                                       (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q18 q19 q23) q27) :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 P.obj I q8 p f) _ q37 :); have q39 := (Transfer.Prog.models_push _
                                       (fun ρ => Type) (GermKit.U.standard Type) _ q8 _ (fun i => Prop) q33 (@Transfer.tr_std q27.stage Type Prop) :); have q42 := (@Transfer.Prog.models_push q27.stage ((_ : (_ : PUnit.{1}) × Type 3) × Type)
                                       (fun ρ => ρ.1.2 → ρ.2) (Arr P.obj q8) q41 (icomp p f) (fun i => ⟨⟨PUnit.unit, q2 (q11.run (q17.run (q23.run (q27.run i))))⟩, Prop⟩) (fun i => q12 (q17.run (q23.run (q27.run i))) ∘ q18 (q23.run
                                       (q27.run i))) q39 q38 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ P.obj _ (fun i => q2 (q11.run (q17.run (q23.run (q27.run i))))) q33 q32 :);
                                       have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr P.obj P.obj) _ g _ (fun i => q24 (q27.run i)) q43 (Rep.reidx q25 q27) :); have q45 := (Transfer.Prog.models_push _ (fun ρ =>
                                       ρ.1.1.2) P.obj _ q26 _ q28 q44 q29 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 P.obj P.obj g q26) _ q45 :); have q47 := (@Transfer.Prog.models_push q27.stage
                                       ((ρ : (_ : (_ : PUnit.{1}) × Type 3) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) P.obj (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type 3) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr P.obj q8) q41 (icomp p f))
                                       (ieval g q26) (fun i => ⟨⟨⟨PUnit.unit, q2 (q11.run (q17.run (q23.run (q27.run i))))⟩, Prop⟩, q12 (q17.run (q23.run (q27.run i))) ∘ q18 (q23.run (q27.run i))⟩) (fun i => q24 (q27.run i)
                                       (q28 i)) q42 q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Prop) q8 _ (ieval (icomp p f) (ieval g q26)) _ (fun i => (q12 (q17.run (q23.run (q27.run i))) ∘ q18 (q23.run (q27.run i))) (q24
                                       (q27.run i) (q28 i))) (@Transfer.Prog.models_empty q27.stage) (Transfer.Prog.rep_read _ _ _ _ _ q30 _ q47) :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q48 :) :);
                                       have q51 := (@Transfer.tr_all q23.stage P.obj (fun i => q2 (q11.run (q17.run (q23.run i)))) (fun i => ieval g i ∈ icomp p f) (fun i i_1 => (q12 (q17.run (q23.run i)) ∘ q18 (q23.run i)) (q24 i i_1))
                                       (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q17) q23) q50 :); have q83 := (fun (q52 : Reidx q23.stage) (q53 : ∀ (i : ShelfModel.Sample) (i_1 : q2 (q11.run (q17.run (q23.run (q52.run i))))), (q12 (q17.run
                                       (q23.run (q52.run i))) ∘ q18 (q23.run (q52.run i))) (q24 (q52.run i) i_1)) => have q54 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q17) q23) q52 :); have q64 := (Rep.reidx (Rep.reidx
                                       (Rep.reidx (Rep.reidx q6 q11) q17) q23) q52 :); have q78 := (fun (q55 : Obj.El P.obj) (q56 : Reidx q52.stage) (q57 : (i : ShelfModel.Sample) → q2 (q11.run (q17.run (q23.run (q52.run (q56.run i))))))
                                       (q58 : Rep q56.stage q55 q57) => have q59 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q5 (q11.run (q17.run (q23.run (q52.run (q56.run i))))))
                                       (@Transfer.Prog.models_empty q56.stage) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (Rep.reidx (Rep.reidx (Rep.reidx q6 q11) q17) q23) q52) q56) :); have q60 := (Transfer.Prog.models_push _ (fun ρ =>
                                       Type) (GermKit.U.standard Type) _ q8 _ (fun i => Prop) q59 (@Transfer.tr_std q56.stage Type Prop) :); have q61 := (Rep.reidx (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _
                                       (@Rep.reidx _ _ _ p q12 q13 q17) q23) q52) q56 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I q8) _ p _ (fun i => q12 (q17.run (q23.run (q52.run (q56.run i))))) q60 q61 :);
                                       have q63 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ P.obj _ (fun i => q2 (q11.run (q17.run (q23.run (q52.run (q56.run i)))))) (@Transfer.Prog.models_empty q56.stage)
                                       (@Rep.reidx _ q4 _ P.obj _ q54 q56) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q5 (q11.run (q17.run (q23.run (q52.run
                                       (q56.run i)))))) q63 (Rep.reidx q64 q56) :); have q66 := (Rep.reidx (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q18 q19 q23) q52) q56 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
                                       (Arr P.obj I) _ f _ (fun i => q18 (q23.run (q52.run (q56.run i)))) q65 q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ P.obj _ (fun i => q2 (q11.run (q17.run (q23.run (q52.run
                                       (q56.run i)))))) q63 (@Rep.reidx _ q4 _ P.obj _ q54 q56) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr P.obj P.obj) _ g _ (fun i => q24 (q52.run (q56.run i))) q68 (Rep.reidx
                                       (@Rep.reidx _ _ _ g q24 q25 q52) q56) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) P.obj _ q55 _ q57 q69 q58 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _
                                       (@ieval._proof_1 P.obj P.obj g q55) _ q70 :); have q72 := (@Transfer.Prog.models_push q56.stage ((ρ : (_ : (_ : PUnit.{1}) × Type 3) × Type u_1) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) P.obj
                                       (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type 3) × Type u_1) (fun ρ => ρ.1.2 → ρ.2) (Arr P.obj I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => Type u_1) (GermKit.U.standard
                                       (Type u_1)) q40 I) f) (ieval g q55) (fun i => ⟨⟨⟨PUnit.unit, q2 (q11.run (q17.run (q23.run (q52.run (q56.run i)))))⟩, q5 (q11.run (q17.run (q23.run (q52.run (q56.run i)))))⟩, q18 (q23.run (q52.run
                                       (q56.run i)))⟩) (fun i => q24 (q52.run (q56.run i)) (q57 i)) q67 q71 :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 P.obj I f (ieval g q55)) _ q72 :);
                                       have q74 := (@Transfer.Prog.models_push q56.stage ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Type)
                                       (fun ρ => ρ.1.2 → ρ.2) (Arr I q8) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard
                                       (Type u_1)) Transfer.Prog.empty I) q8) p) (ieval f (ieval g q55)) (fun i => ⟨⟨⟨PUnit.unit, q5 (q11.run (q17.run (q23.run (q52.run (q56.run i)))))⟩, Prop⟩, q12 (q17.run (q23.run (q52.run
                                       (q56.run i))))⟩) (fun i => q18 (q23.run (q52.run (q56.run i))) (q24 (q52.run (q56.run i)) (q57 i))) q62 q73 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q8 p (ieval f
                                       (ieval g q55))) _ q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Prop) q8 _ (ieval p (ieval f (ieval g q55))) _ (fun i => q12 (q17.run (q23.run (q52.run (q56.run i)))) (q18 (q23.run
                                       (q52.run (q56.run i))) (q24 (q52.run (q56.run i)) (q57 i)))) (@Transfer.Prog.models_empty q56.stage) q75 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q76 :) :);
                                       have q79 := (@Transfer.tr_all q52.stage P.obj (fun i => q2 (q11.run (q17.run (q23.run (q52.run i))))) (fun j => ieval f (ieval g j) ∈ p) (fun i j => q12 (q17.run (q23.run (q52.run i))) (q18 (q23.run
                                       (q52.run i)) (q24 (q52.run i) j))) q54 q78 :); have q81 := (fun (q80 : ShelfModel.Sample) => q0 _ _ _ _ (q53 q80) :); (Transfer.doneBase q52.stage _ (Transfer.finish _ _ q79 q81) :) :);
                                       (Transfer.dischargeProof _ _ _ h _ q51 q83 :) :); (Transfer.discharge _ _ (Arr P.obj P.obj) _ _ q22 q84 :) :); (Transfer.discharge _ _ (Arr P.obj I) _ _ q16 q86 :) :); (Transfer.discharge _ _
                                       (IPred I) _ _ q10 q87 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q88 :) :);
                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q90 :)
                                     exact Transfer.doneClose _ _ q92); rename_i qc0; clear I α qc0 p x l r f hf aux g h; intro capture I p f g h); exact h)
  · intro g h; exact aux r g (by (suffices q0 : ∀ (capture : Type 3) {I : Type u_1} (p : I → Prop) (f : capture → I) (g : capture → capture), (∀ (i : capture), ¬(p ∘ f) (g i)) → ∀ (j : capture), (fun i => ¬p i) (f (g j)) from (by
                                     set_option backward.isDefEq.respectTransparency false in
                                     let q4 := GermKit.U.standard (Type 3)
                                     let q7 := GermKit.U.standard (Type u_1)
                                     let q9 := GermKit.U.standard Type
                                     let q10 := fixed Prop
                                     let q42 := Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) q4 Transfer.Prog.empty P.obj
                                     let q43 := Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => Type) q9 q42 q10
                                     have q81 := fun (q64 : ShelfModel.Stage) => have q79 := (fun (q65 : ShelfModel.Sample → Type u_1) (q66 : Rep q64 I q65) => have q67 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q7 _ I _ q65
                                       (@Transfer.Prog.models_empty q64) q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ q10 _ (fun i => Prop) q67 (@Transfer.tr_std q64 Type Prop) :);
                                       have q69 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q68 :); have q78 := (fun (q70 : Reidx q64) (q71 : (i : ShelfModel.Sample) → q65 (q70.run i) → Prop) (q72 : Rep q70.stage p q71) =>
                                       have q73 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q7 _ I _ (fun i => q65 (q70.run i)) (@Transfer.Prog.models_empty q70.stage) (Rep.reidx q66 q70) :); have q74 := (Transfer.Prog.models_push _
                                       (fun ρ => Type) q9 _ q10 _ (fun i => Prop) q73 (@Transfer.tr_std q70.stage Type Prop) :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q74 :);
                                       have q76 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ p _ q71 q73 q72 :); have q77 := (@Transfer.Prog.fits q70.stage ((ρ : (_ : PUnit.{1}) × Type u_1) × (ρ.2 → Prop)) (fun ρ =>
                                       ρ.1.2 → Prop) (fun ρ i => ¬ρ.2 i) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q7 Transfer.Prog.empty I) p)
                                       (IPred I) (fun i => ⟨⟨PUnit.unit, q65 (q70.run i)⟩, q71 i⟩) q76 q75 :); (Transfer.doneBase q70.stage _ q77 :) :); (Transfer.discharge _ _ (IPred I) _ _ q69 q78 :) :);
                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q64 (Type (u_1 + 1)) (Type u_1)) q79 :)
                                     let q85 := Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type) q9 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q7 Transfer.Prog.empty I) q10
                                     have q116 := fun (q1 : ShelfModel.Stage) => have q114 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 P.obj q2) => have q112 := (fun (q5 : ShelfModel.Sample → Type u_1) (q6 : Rep q1 I q5) =>
                                       have q8 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q7 _ I _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ q10 _ (fun i => Prop) q8
                                       (@Transfer.tr_std q1 Type Prop) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q111 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → q5
                                       (q13.run i) → Prop) (q15 : Rep q13.stage p q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ P.obj _ (fun i => q2 (q13.run i)) (@Transfer.Prog.models_empty q13.stage)
                                       (Rep.reidx q3 q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q7 _ I _ (fun i => q5 (q13.run i)) q16 (Rep.reidx q6 q13) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                       ρ.1.2 → ρ.2) _ _ q17 :); have q109 := (fun (q19 : Reidx q13.stage) (q20 : (i : ShelfModel.Sample) → q2 (q13.run (q19.run i)) → q5 (q13.run (q19.run i))) (q21 : Rep q19.stage f q20) =>
                                       have q22 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ P.obj _ (fun i => q2 (q13.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q3 q13) q19) :);
                                       have q23 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ P.obj _ (fun i => q2 (q13.run (q19.run i))) q22 (Rep.reidx (Rep.reidx q3 q13) q19) :); have q24 := (Transfer.Prog.rep_readType _
                                       (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q107 := (fun (q25 : Reidx q19.stage) (q26 : (i : ShelfModel.Sample) → q2 (q13.run (q19.run (q25.run i))) → q2 (q13.run (q19.run (q25.run i))))
                                       (q27 : Rep q25.stage g q26) => have q52 := (fun (q28 : Obj.El P.obj) (q29 : Reidx q25.stage) (q30 : (i : ShelfModel.Sample) → q2 (q13.run (q19.run (q25.run (q29.run i)))))
                                       (q31 : Rep q29.stage q28 q30) => have q32 := (@ieval._proof_1 P.obj q10 (icomp p f) (ieval g q28) :); have q33 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q13) q19) q25) q29 :);
                                       have q34 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q19) q25) q29 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ P.obj _ (fun i => q2 (q13.run (q19.run (q25.run
                                       (q29.run i))))) (@Transfer.Prog.models_empty q29.stage) q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q7 _ I _ (fun i => q5 (q13.run (q19.run (q25.run (q29.run i))))) q35 q33 :);
                                       have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ q10 _ (fun i => Prop) q36 (@Transfer.tr_std q29.stage Type Prop) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
                                       (Arr I q10) _ p _ (fun i => q14 (q19.run (q25.run (q29.run i)))) q37 (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p q14 q15 q19) q25) q29) :); have q39 := (Transfer.Prog.models_push _
                                       (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr P.obj I) _ f _ (fun i => q20 (q25.run (q29.run i))) q38 (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q20 q21 q25) q29) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _
                                       (@icomp._proof_1 P.obj I q10 p f) _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ q10 _ (fun i => Prop) q35 (@Transfer.tr_std q29.stage Type Prop) :);
                                       have q44 := (@Transfer.Prog.models_push q29.stage ((_ : (_ : PUnit.{1}) × Type 3) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr P.obj q10) q43 (icomp p f) (fun i => ⟨⟨PUnit.unit, q2 (q13.run (q19.run (q25.run
                                       (q29.run i))))⟩, Prop⟩) (fun i => q14 (q19.run (q25.run (q29.run i))) ∘ q20 (q25.run (q29.run i))) q41 q40 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ P.obj _ (fun i => q2
                                       (q13.run (q19.run (q25.run (q29.run i))))) q35 q34 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr P.obj P.obj) _ g _ (fun i => q26 (q29.run i)) q45 (Rep.reidx q27 q29) :);
                                       have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) P.obj _ q28 _ q30 q46 q31 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 P.obj P.obj g q28) _ q47 :);
                                       have q49 := (@Transfer.Prog.models_push q29.stage ((ρ : (_ : (_ : PUnit.{1}) × Type 3) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) P.obj (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type 3) × Type)
                                       (fun ρ => ρ.1.2 → ρ.2) (Arr P.obj q10) q43 (icomp p f)) (ieval g q28) (fun i => ⟨⟨⟨PUnit.unit, q2 (q13.run (q19.run (q25.run (q29.run i))))⟩, Prop⟩, q14 (q19.run (q25.run (q29.run i))) ∘ q20 (q25.run
                                       (q29.run i))⟩) (fun i => q26 (q29.run i) (q30 i)) q44 q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Prop) q10 _ (ieval (icomp p f) (ieval g q28)) _ (fun i => (q14 (q19.run (q25.run
                                       (q29.run i))) ∘ q20 (q25.run (q29.run i))) (q26 (q29.run i) (q30 i))) (@Transfer.Prog.models_empty q29.stage) (Transfer.Prog.rep_read _ _ _ _ _ q32 _ q49) :); have q51 := (Transfer.Prog.tr_readProp _
                                       (fun ρ => ρ.2) _ _ q50 :); (Transfer.tr_not (ieval g q28 ∈ icomp p f) _ q51 :) :); have q53 := (@Transfer.tr_all q25.stage P.obj (fun i => q2 (q13.run (q19.run (q25.run i)))) (fun i =>
                                       ieval g i ∉ icomp p f) (fun i i_1 => ¬(q14 (q19.run (q25.run i)) ∘ q20 (q25.run i)) (q26 i i_1)) (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q19) q25) q52 :); have q106 := (fun (q54 : Reidx q25.stage)
                                       (q55 : ∀ (i : ShelfModel.Sample) (i_1 : q2 (q13.run (q19.run (q25.run (q54.run i))))), ¬(q14 (q19.run (q25.run (q54.run i))) ∘ q20 (q25.run (q54.run i))) (q26 (q54.run i) i_1)) =>
                                       have q56 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q19) q25) q54 :); have q88 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q13) q19) q25) q54 :); have q101 := (fun
                                       (q57 : Obj.El P.obj) (q58 : Reidx q54.stage) (q59 : (i : ShelfModel.Sample) → q2 (q13.run (q19.run (q25.run (q54.run (q58.run i)))))) (q60 : Rep q58.stage q57 q59) => have q61 := (@ieval._proof_1 I q10
                                       (otherSide p) (ieval f (ieval g q57)) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q7 _ I _ (fun i => q5 (q13.run (q19.run (q25.run (q54.run (q58.run i))))))
                                       (@Transfer.Prog.models_empty q58.stage) (@Rep.reidx _ q7 _ I _ (@Rep.reidx _ q7 _ I _ (Rep.reidx (Rep.reidx (Rep.reidx q6 q13) q19) q25) q54) q58) :); have q63 := (Transfer.Prog.models_push _ (fun ρ =>
                                       Type) q9 _ q10 _ (fun i => Prop) q62 (@Transfer.tr_std q58.stage Type Prop) :); have q82 := (Rep.reidx (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p q14 q15 q19) q25) q54) q58 :);
                                       have q83 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ p _ (fun i => q14 (q19.run (q25.run (q54.run (q58.run i))))) q62 q82 :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _
                                       (Transfer.doneClose _ _ q81) _ q83 :); have q86 := (@Transfer.Prog.models_push q58.stage ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I q10) q85 (otherSide p) (fun i =>
                                       ⟨⟨PUnit.unit, q5 (q13.run (q19.run (q25.run (q54.run (q58.run i)))))⟩, Prop⟩) (fun i i_1 => ¬q14 (q19.run (q25.run (q54.run (q58.run i)))) i_1) q63 q84 :); have q87 := (Transfer.Prog.models_push _
                                       (fun ρ => Type 3) q4 _ P.obj _ (fun i => q2 (q13.run (q19.run (q25.run (q54.run (q58.run i)))))) (@Transfer.Prog.models_empty q58.stage) (@Rep.reidx _ q4 _ P.obj _ q56 q58) :);
                                       have q89 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q7 _ I _ (fun i => q5 (q13.run (q19.run (q25.run (q54.run (q58.run i)))))) q87 (Rep.reidx q88 q58) :); have q90 := (Rep.reidx
                                       (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q20 q21 q25) q54) q58 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr P.obj I) _ f _ (fun i => q20 (q25.run (q54.run
                                       (q58.run i)))) q89 q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ P.obj _ (fun i => q2 (q13.run (q19.run (q25.run (q54.run (q58.run i)))))) q87
                                       (@Rep.reidx _ q4 _ P.obj _ q56 q58) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr P.obj P.obj) _ g _ (fun i => q26 (q54.run (q58.run i))) q92 (Rep.reidx
                                       (@Rep.reidx _ _ _ g q26 q27 q54) q58) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) P.obj _ q57 _ q59 q93 q60 :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _
                                       (@ieval._proof_1 P.obj P.obj g q57) _ q94 :); have q96 := (@Transfer.Prog.models_push q58.stage ((ρ : (_ : (_ : PUnit.{1}) × Type 3) × Type u_1) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) P.obj
                                       (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type 3) × Type u_1) (fun ρ => ρ.1.2 → ρ.2) (Arr P.obj I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => Type u_1) q7 q42 I) f) (ieval g q57)
                                       (fun i => ⟨⟨⟨PUnit.unit, q2 (q13.run (q19.run (q25.run (q54.run (q58.run i)))))⟩, q5 (q13.run (q19.run (q25.run (q54.run (q58.run i)))))⟩, q20 (q25.run (q54.run (q58.run i)))⟩) (fun i => q26 (q54.run
                                       (q58.run i)) (q59 i)) q91 q95 :); have q97 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 P.obj I f (ieval g q57)) _ q96 :); have q98 := (@Transfer.Prog.models_push q58.stage
                                       ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I q10) q85 (otherSide p))
                                       (ieval f (ieval g q57)) (fun i => ⟨⟨⟨PUnit.unit, q5 (q13.run (q19.run (q25.run (q54.run (q58.run i)))))⟩, Prop⟩, fun i_1 => ¬q14 (q19.run (q25.run (q54.run (q58.run i)))) i_1⟩) (fun i => q20 (q25.run
                                       (q54.run (q58.run i))) (q26 (q54.run (q58.run i)) (q59 i))) q86 q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Prop) q10 _ (ieval (otherSide p) (ieval f (ieval g q57))) _ (fun i => ¬q14
                                       (q19.run (q25.run (q54.run (q58.run i)))) (q20 (q25.run (q54.run (q58.run i))) (q26 (q54.run (q58.run i)) (q59 i)))) (@Transfer.Prog.models_empty q58.stage)
                                       (Transfer.Prog.rep_read _ _ _ _ _ q61 _ q98) :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q99 :) :); have q102 := (@Transfer.tr_all q54.stage P.obj (fun i => q2 (q13.run (q19.run (q25.run
                                       (q54.run i))))) (fun j => ieval f (ieval g j) ∈ otherSide p) (fun i j => ¬q14 (q19.run (q25.run (q54.run i))) (q20 (q25.run (q54.run i)) (q26 (q54.run i) j))) q56 q101 :); have q104 := (fun
                                       (q103 : ShelfModel.Sample) => q0 _ _ _ _ (q55 q103) :); (Transfer.doneBase q54.stage _ (Transfer.finish _ _ q102 q104) :) :); (Transfer.dischargeProof _ _ _ h _ q53 q106 :) :); (Transfer.discharge _ _
                                       (Arr P.obj P.obj) _ _ q24 q107 :) :); (Transfer.discharge _ _ (Arr P.obj I) _ _ q18 q109 :) :); (Transfer.discharge _ _ (IPred I) _ _ q12 q111 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                       (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q112 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q114 :)
                                     exact Transfer.doneClose _ _ q116); rename_i qc0; clear I α qc0 p x l r f hf aux g h; intro capture I p f g h); exact h)

/-- A plot space for families on arbitrary internal domains (in the
allowed universe). Like the probe plot formalism: closure under internal pullback
and binary internal patching. -/
structure RSpace where
  carrier : Type u
  live : ∀ {I : Obj.{3}}, (I → carrier) → Prop
  pull {I J : Obj.{3}} {x : I → carrier} (f : J → I) :
    live x → IsInternal f → live (fun j => x (f j))
  split {I : Obj.{3}} (p : IPred I) {x : I → carrier} :
    live (fun j : ISub p => x (ival j)) →
    live (fun j : ISub (otherSide p) => x (ival j)) → live x

/-- Specifies testing for rich families (possibly dependent). Like
`Law`, by mapping into a plot space. -/
class RLaw (α : Type u) (U : outParam RSpace.{v}) where
  mark : α → U.carrier

/-- Qualified for large-domain methods: legal + passes large plots.
The latter is an additional condition (which could still be weaker
than having a single internal representative in a token presentation).
In important examples it's automatic if petit, under mild conditions;
we'd rather not impose that axiomatically. -/
structure Richly {I : Obj.{3}} {α : I → Type u} {S : Space} [∀ i, Law (α i) S]
    {U : RSpace} [∀ i, RLaw (α i) U] (x : ∀ i, α i) : Prop where
  legal : Legal x
  live : U.live (fun i => RLaw.mark (x i))

section
variable {I J : Obj.{3}} {α : I → Type u} {S : Space} [∀ i, Law (α i) S]
    {U : RSpace} [∀ i, RLaw (α i) U] {x : ∀ i, α i}

theorem Richly.pull (h : Richly x) (f : J → I) (hf : IsInternal f) :
    Richly (fun j => x (f j)) := by
  refine ⟨legal_fun fun _ _ _ => h.legal.map ?_, U.pull f h.live hf⟩
  obtain ⟨_,rfl⟩ := hf
  rename_i p4_1 p4_2 p4_3 p4_4 p4_5 p4_6
  exact Plot.app (legal_ieval_const p4_6 p4_3) (Plot.app (Plot.asLegal ‹Plot p4_4› p4_3) (plot_id p4_3))

theorem Richly.split (p : IPred I)
    (l : Richly (fun j : ISub p => x (ival j)))
    (r : Richly (fun j : ISub (otherSide p) => x (ival j))) : Richly x :=
  ⟨.split p l.legal r.legal,U.split p l.live r.live⟩

end

@[implicit_reducible] def RLaw.pull {α : Type u} {β : Type v} {U : RSpace}
    [RLaw β U] (f : α → β) : RLaw α U :=
  ⟨fun x => RLaw.mark (f x)⟩

instance {α : Type u} {U : RSpace} [RLaw α U] (p : α → Prop) :
    RLaw (Subtype p) U := RLaw.pull Subtype.val

end OAI.NumberTheory.RankCircuits.NSA

namespace OAI.NumberTheory.RankCircuits.NSA
universe u

set_option maxHeartbeats 4000000 in
theorem OnKernel.split {I : Obj} {R : I → I → Prop} (p : IPred I)
    (l : OnKernel (fun i j : ISub p => R (ival i) (ival j)))
    (r : OnKernel (fun i j : ISub (otherSide p) => R (ival i) (ival j))) :
    OnKernel R := by
  obtain ⟨P,f,h⟩ := l; obtain ⟨Q,g,k⟩ := r
  let S : Obj := Transfer.Prog.readType ((_ : (_ : PUnit.{1}) × Type 3) × Type 3) (fun ρ => (delta% (delta% ρ.1).2) ⊕ (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => Type 3) (GermKit.U.standard (Type 3))
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty (delta% P.1)) (delta% Q.1))
  have hp : HFinite P := Testable.finite
  have hq : HFinite Q := Testable.finite
  have : HFinite S := by unfold S; (suffices q0 : ∀ (capture : Type 3), Finite capture → ∀ (capture_1 : Type 3), Finite capture_1 → Finite (capture ⊕ capture_1) from (by
                                       set_option backward.isDefEq.respectTransparency false in
                                       let q15 := Transfer.Prog.readType ((_ : (_ : PUnit.{1}) × Type 3) × Type 3) (fun ρ => ρ.1.2 ⊕ ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => Type 3) (GermKit.U.standard (Type 3))
                                         (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty P.obj) Q.obj)
                                       have q27 := fun (q1 : ShelfModel.Stage) => have q25 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 P.obj q2) => have q4 := (Transfer.tr_fact (IsHFinite P.obj) _
                                         (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q24 := (fun (q5 : Reidx q1)
                                         (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q22 := (fun (q7 : ShelfModel.Sample → Type 3) (q8 : Rep q5.stage Q.obj q7) => have q9 := (Transfer.tr_fact (IsHFinite Q.obj) _
                                         (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ q7 (@Transfer.Prog.models_empty _) q8)) :); have q21 := (fun (q10 : Reidx q5.stage)
                                         (q11 : ∀ (i : ShelfModel.Sample), Finite (q7 (q10.run i))) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q2 (q5.run (q10.run i)))
                                         (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q5) q10) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ Q.obj _ (fun i => q7
                                         (q10.run i)) q12 (Rep.reidx q8 q10) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ⊕ ρ.2) _ _ q13 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                         (Type 3)) _ q15 _ (fun i => q2 (q5.run (q10.run i)) ⊕ q7 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) q14 :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q16 :);
                                         have q19 := (fun (q18 : ShelfModel.Sample) => q0 _ (q6 (q10.run q18)) _ (q11 q18) :); have q20 := (Transfer.finish _ _ (Transfer.tr_fact (IsHFinite q15) _ q17) q19 :);
                                         (Transfer.doneBase q10.stage _ q20 :) :); (Transfer.dischargeProof _ _ _ hq _ q9 q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage (Type 4) (Type 3)) q22 :) :);
                                         (Transfer.dischargeProof _ _ _ hp _ q4 q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q25 :)
                                       exact Transfer.doneClose _ _ q27); clear hp hq; intro capture hp capture hq); infer_instance
  have : Testable S := by
    have : (hcard S : ℝˢ) = (hcard P : ℝˢ) + hcard Q := by
      unfold S; (suffices q0 : ∀ (capture : Type 3), Finite capture → ∀ (capture_1 : Type 3), Finite capture_1 → Nat.cast (Nat.card (capture ⊕ capture_1)) = HAdd.hAdd (α := ℝ) (Nat.cast (Nat.card capture)) (Nat.cast
                   (Nat.card capture_1)) from (by
                    set_option backward.isDefEq.respectTransparency false in
                    let q12 := Transfer.Prog.readType ((_ : (_ : PUnit.{1}) × Type 3) × Type 3) (fun ρ => ρ.1.2 ⊕ ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => Type 3) (GermKit.U.standard (Type 3))
                      (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty P.obj) Q.obj)
                    let q13 := hcard q12
                    have q21 := @instAddHy._proof_1 ℝ Real.instAdd (hnatCast (hcard P.obj)) (hnatCast (hcard Q.obj))
                    have q22 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard P.obj)
                    have q27 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard Q.obj)
                    have q42 := fun (q1 : ShelfModel.Stage) => have q40 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 P.obj q2) => have q4 := (Transfer.tr_fact (IsHFinite P.obj) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _
                      (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q39 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q37 := (fun
                      (q7 : ShelfModel.Sample → Type 3) (q8 : Rep q5.stage Q.obj q7) => have q9 := (Transfer.tr_fact (IsHFinite Q.obj) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ q7
                      (@Transfer.Prog.models_empty _) q8)) :); have q36 := (fun (q10 : Reidx q5.stage) (q11 : ∀ (i : ShelfModel.Sample), Finite (q7 (q10.run i))) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                      (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q2 (q5.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q5) q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                      (GermKit.U.standard (Type 3)) _ Q.obj _ (fun i => q7 (q10.run i)) q14 (Rep.reidx q8 q10) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ⊕ ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _
                      (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q12 _ (fun i => q2 (q5.run (q10.run i)) ⊕ q7 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) q16 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _
                      (hcard._proof_1 q12) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i => Nat.card (q2 (q5.run (q10.run i)) ⊕ q7 (q10.run i))) (@Transfer.Prog.models_empty q10.stage) q18 :);
                      have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q13) _ q19 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q2
                      (q5.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q5) q10) :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 P.obj) _ q23 :);
                      have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard P.obj) _ (fun i => Nat.card (q2 (q5.run (q10.run i)))) (@Transfer.Prog.models_empty q10.stage) q24 :); have q26 := (Transfer.Prog.models_push _
                      (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hcard P.obj)) _ (fun i => Nat.cast (Nat.card (q2 (q5.run (q10.run i))))) (@Transfer.Prog.models_empty q10.stage) (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q25) :);
                      have q28 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ Q.obj _ (fun i => q7 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q8 q10) :);
                      have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 Q.obj) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard Q.obj) _ (fun i => Nat.card (q7 (q10.run i)))
                      (@Transfer.Prog.models_empty q10.stage) q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hcard Q.obj)) _ (fun i => Nat.cast (Nat.card (q7 (q10.run i)))) q26
                      (Transfer.Prog.rep_read _ _ _ _ _ q27 _ q30) :); have q32 := (Transfer.tr_eq _ _ (hnatCast q13) _ _ _ q20 (Transfer.Prog.rep_read _ _ _ _ _ q21 _ q31) :); have q34 := (fun (q33 : ShelfModel.Sample) => q0 _ (q6
                      (q10.run q33)) _ (q11 q33) :); (Transfer.doneBase q10.stage _ (Transfer.finish _ _ q32 q34) :) :); (Transfer.dischargeProof _ _ _ hq _ q9 q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage
                      (Type 4) (Type 3)) q37 :) :); (Transfer.dischargeProof _ _ _ hp _ q4 q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q40 :)
                    exact Transfer.doneClose _ _ q42); clear hp hq; intro capture hp capture hq); simp
    rw [testable_iff_card,this]; (set_option backward.isDefEq.respectTransparency false in
                                  let q2 : (Hy ℝ) := hnatCast (hcard P.obj) + hnatCast (hcard Q.obj)
                                  have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                  have q7 := fun (q3 : Tropic.Good q5 false false (Tropic.Step.one q5)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                  let q9 := Tropic.Step.two q5
                                  have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast (hcard Q.obj)) fun h => hnatCast
                                    (hcard P.obj)) }) 3 (hnatCast (hcard P.obj)) 7 rfl rfl
                                  have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast (hcard Q.obj)) fun h => hnatCast
                                    (hcard P.obj)) }) 2 (hnatCast (hcard Q.obj)) 7 rfl rfl
                                  have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast (hcard Q.obj)) fun h => hnatCast
                                    (hcard P.obj)) }) 1 q2 7 rfl rfl
                                  have q13 := Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 (@Eq.refl (Obj.El (fixed ℝ)) q2)
                                  have q14 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q13)
                                  have q24 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast (hcard Q.obj)) fun h => hnatCast
                                    (hcard P.obj)) }) 0 (Tropic.Step.one q5) 7 rfl rfl
                                  have q27 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast (hcard Q.obj)) fun h => hnatCast
                                    (hcard P.obj)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                  have q29 := fun (q1 : ¬Growth.Grow horizonH q2 1) => have q18 := (fun (q15 : Tropic.Cmp q5 q9 q2 (hnatCast (hcard P.obj))) => have q16 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ _ _ _ _ q10 _ _
                                    (@Tropic.spot_intro q5 _ 0 _ 7 rfl rfl) (@testable_card _ (@Probe.test P)) (@Tropic.Step.cmp_link q5 q9 q2 _ q15 (@Tropic.Step.cmp_z q5 _ q2 _ q1)) (@Tropic.Mag.rootMark q5 _)) _
                                    (@Tropic.Mag.weak q5 _ _ q9 q2 _ q12 _ _ q10 q15 (@Tropic.Step.cmp_z q5 _ q2 _ q1) (@Tropic.Mag.twoMark q5 _)) :); have q17 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                    (@Tropic.spot_intro q5 _ 0 _ 7 rfl rfl) _ _ q12 q1 q7 _ q16 (@Tropic.checked q5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q17 :) :); have q20 := (Tropic.Step.cmp_z q5 horizonH q2
                                    (Tropic.Step.one q5) q1 :); have q22 := (fun (q8 : ¬Tropic.Cmp q5 q9 q2 (hnatCast (hcard Q.obj))) => have q19 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3))
                                    (Tropic.Lin.ofSmall _ _ false _ false _ _ q10 q18) (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q11 q8) :); (Tropic.Lin.finish _ _ _ _ false _
                                    (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q14 _ q19) 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q20 :) :); have q23 := (Tropic.Step.cmp_link _ _ _ _
                                    (Classical.byContradiction q22) q20 :); have q25 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q24 (@testable_card _ (Probe.test Q)) q23 (Tropic.Mag.rootMark q5 horizonH) :);
                                    have q26 := (Tropic.Mag.plus _ _ _ _ q25 _ (@Tropic.Mag.weak q5 _ _ q9 q2 _ q12 _ _ q11 (Classical.byContradiction q22) q20 (@Tropic.Mag.twoMark q5 _)) :);
                                    have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q12 q1 q7 _ q26 q27 :); (Tropic.Mag.finish _ _ q28 :)
                                  exact Classical.byContradiction q29)
  obtain ⟨t,e⟩ : ∃ t : I ⟶ᵢ S, ∀ i j, t i = t j →
      (∃ a b, ival a = i ∧ ival b = j ∧ f a = f b) ∨
      (∃ a b, ival a = i ∧ ival b = j ∧ g a = g b) := by
    unfold S; (suffices q0 : ∀ {I : Type u_1} (capture capture_1 : Type 3) (p : I → Prop) (f : Subtype p → capture) (g : { i : I // ¬p i } → capture_1), ∃ (t : I → capture ⊕ capture_1), ∀ (i j : I), t i = t j → (∃ (a : Subtype p)
                 (b : Subtype p), a.val = i ∧ b.val = j ∧ f a = f b) ∨ ∃ (a : { i : I // ¬p i }) (b : { i : I // ¬p i }), a.val = i ∧ b.val = j ∧ g a = g b from (by
                  set_option backward.isDefEq.respectTransparency false in
                  let q4 := GermKit.U.standard (Type u_1)
                  let q7 := GermKit.U.standard (Type 3)
                  have q43 := fun (q26 : ShelfModel.Stage) => have q41 := (fun (q27 : ShelfModel.Sample → Type u_1) (q28 : Rep q26 I q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ q27
                    (@Transfer.Prog.models_empty q26) q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q29 (@Transfer.tr_std q26 Type Prop) :);
                    have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :); have q40 := (fun (q32 : Reidx q26) (q33 : (i : ShelfModel.Sample) → q27 (q32.run i) → Prop) (q34 : Rep q32.stage p q33) =>
                    have q35 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q27 (q32.run i)) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx q28 q32) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type)
                    (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q35 (@Transfer.tr_std q32.stage Type Prop) :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q36 :);
                    have q38 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ p _ q33 q35 q34 :); have q39 := (@Transfer.Prog.fits q32.stage ((ρ : (_ : PUnit.{1}) × Type u_1) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop)
                    (fun ρ i => ¬ρ.2 i) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) p) (IPred I) (fun i => ⟨⟨PUnit.unit, q27
                    (q32.run i)⟩, q33 i⟩) q38 q37 :); (Transfer.doneBase q32.stage _ q39 :) :); (Transfer.discharge _ _ (IPred I) _ _ q31 q40 :) :);
                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 (Type (u_1 + 1)) (Type u_1)) q41 :)
                  let q45 := otherSide p
                  let q48 := ISub q45
                  let q59 := Transfer.Prog.readType ((_ : (_ : PUnit.{1}) × Type 3) × Type 3) (fun ρ => ρ.1.2 ⊕ ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => Type 3) q7 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                    Type 3) q7 Transfer.Prog.empty P.obj) Q.obj)
                  let q63 := Arr I q59
                  have q185 := fun (q1 : ShelfModel.Stage) => have q183 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ q2
                    (@Transfer.Prog.models_empty q1) q3 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q10 (@Transfer.tr_std q1 Type Prop) :);
                    have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q181 := (fun (q5 : ShelfModel.Sample → Type 3) (q6 : Rep q1 P.obj q5) => have q179 := (fun (q8 : ShelfModel.Sample → Type 3)
                    (q9 : Rep q1 Q.obj q8) => have q178 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → q2 (q13.run i) → Prop) (q15 : Rep q13.stage p q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _
                    (fun i => q2 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q3 q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ p _ q14 q16 q15 :);
                    have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ (ISub p) _ (fun i => Subtype (q14 i))
                    (@Transfer.Prog.models_empty q13.stage) q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q7 _ P.obj _ (fun i => q5 (q13.run i)) q19 (Rep.reidx q6 q13) :); have q21 := (Transfer.Prog.rep_readType _
                    (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q176 := (fun (q22 : Reidx q13.stage) (q23 : (i : ShelfModel.Sample) → Subtype (q14 (q22.run i)) → q5 (q13.run (q22.run i))) (q24 : Rep q22.stage f q23) =>
                    have q25 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q2 (q13.run (q22.run i))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx q3 q13) q22) :);
                    have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q43) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ q25 (@Rep.reidx _ _ _ p q14 q15 q22)) :); have q46 := (@Transfer.Prog.models_push q22.stage
                    ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) q45 (fun i => ⟨PUnit.unit, q2 (q13.run (q22.run i))⟩) (fun i i_1 => ¬q14
                    (q22.run i) i_1) q25 q44 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q46 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ q48 _ (fun i => { i_1 // ¬q14 (q22.run i) i_1 })
                    (@Transfer.Prog.models_empty q22.stage) q47 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q7 _ Q.obj _ (fun i => q8 (q13.run (q22.run i))) q49 (Rep.reidx (Rep.reidx q9 q13) q22) :);
                    have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q50 :); have q174 := (fun (q52 : Reidx q22.stage) (q53 : (i : ShelfModel.Sample) → { i_1 // ¬q14 (q22.run (q52.run i)) i_1 } → q8 (q13.run (q22.run
                    (q52.run i)))) (q54 : Rep q52.stage g q53) => have q55 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q2 (q13.run (q22.run (q52.run i)))) (@Transfer.Prog.models_empty q52.stage) (Rep.reidx
                    (Rep.reidx (Rep.reidx q3 q13) q22) q52) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q7 _ P.obj _ (fun i => q5 (q13.run (q22.run (q52.run i)))) (@Transfer.Prog.models_empty q52.stage) (Rep.reidx
                    (Rep.reidx (Rep.reidx q6 q13) q22) q52) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q7 _ Q.obj _ (fun i => q8 (q13.run (q22.run (q52.run i)))) q56 (Rep.reidx (Rep.reidx (Rep.reidx q9 q13) q22) q52) :);
                    have q58 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ⊕ ρ.2) _ _ q57 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q7 _ q59 _ (fun i => q5 (q13.run (q22.run (q52.run i))) ⊕ q8 (q13.run (q22.run
                    (q52.run i)))) q55 q58 :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q60 :); have q167 := (fun (q62 : Obj.El q63) (q64 : Reidx q52.stage) (q65 : (i : ShelfModel.Sample) → q2 (q13.run (q22.run
                    (q52.run (q64.run i)))) → q5 (q13.run (q22.run (q52.run (q64.run i)))) ⊕ q8 (q13.run (q22.run (q52.run (q64.run i))))) (q66 : Rep q64.stage q62 q65) => have q67 := (Rep.reidx (Rep.reidx (Rep.reidx
                    (Rep.reidx q3 q13) q22) q52) q64 :); have q165 := (fun (q68 : Obj.El I) (q69 : Reidx q64.stage) (q70 : (i : ShelfModel.Sample) → q2 (q13.run (q22.run (q52.run (q64.run (q69.run i)))))) (q71 : Rep q69.stage q68 q70) =>
                    have q87 := (Rep.reidx (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p q14 q15 q22) q52) q64) q69 :); have q162 := (fun (q72 : Obj.El I) (q73 : Reidx q69.stage) (q74 : (i : ShelfModel.Sample) → q2
                    (q13.run (q22.run (q52.run (q64.run (q69.run (q73.run i))))))) (q75 : Rep q73.stage q72 q74) => have q76 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q7 _ P.obj _ (fun i => q5 (q13.run (q22.run (q52.run (q64.run
                    (q69.run (q73.run i))))))) (@Transfer.Prog.models_empty q73.stage) (@Rep.reidx _ q7 _ P.obj _ (@Rep.reidx _ q7 _ P.obj _ (@Rep.reidx _ q7 _ P.obj _ (Rep.reidx (Rep.reidx (Rep.reidx q6 q13) q22) q52) q64) q69) q73) :);
                    have q77 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q7 _ Q.obj _ (fun i => q8 (q13.run (q22.run (q52.run (q64.run (q69.run (q73.run i))))))) q76 (@Rep.reidx _ q7 _ Q.obj _ (@Rep.reidx _ q7 _ Q.obj _
                    (@Rep.reidx _ q7 _ Q.obj _ (Rep.reidx (Rep.reidx (Rep.reidx q9 q13) q22) q52) q64) q69) q73) :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ⊕ ρ.2) _ _ q77 :); have q79 := (Transfer.Prog.models_push _
                    (fun ρ => Type u_1) q4 _ I _ (fun i => q2 (q13.run (q22.run (q52.run (q64.run (q69.run (q73.run i))))))) (@Transfer.Prog.models_empty q73.stage) (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ q67 q69) q73) :);
                    have q80 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q7 _ q59 _ (fun i => q5 (q13.run (q22.run (q52.run (q64.run (q69.run (q73.run i)))))) ⊕ q8 (q13.run (q22.run (q52.run (q64.run (q69.run
                    (q73.run i))))))) q79 q78 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q63 _ q62 _ (fun i => q65 (q69.run (q73.run i))) q80 (@Rep.reidx _ q63 _ q62 _ (@Rep.reidx _ q63 _ q62 q65 q66 q69) q73) :);
                    have q82 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q68 _ (fun i => q70 (q73.run i)) q81 (@Rep.reidx _ I _ q68 q70 q71 q73) :); have q83 := (Transfer.Prog.rep_read _ _ _ _ _
                    (@ieval._proof_1 I q59 q62 q68) _ q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q72 _ q74 q81 q75 :); have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q59 q62 q72) _ q84 :);
                    have q86 := (Transfer.tr_eq _ _ (ieval q62 q68) (ieval q62 q72) _ _ q83 q85 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ p _ (fun i => q14 (q22.run (q52.run (q64.run (q69.run
                    (q73.run i)))))) q79 (Rep.reidx q87 q73) :); have q89 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q88 :); have q112 := (Rep.reidx (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f _
                    (@Rep.reidx _ _ _ f q23 q24 q52) q64) q69) q73 :); have q121 := (fun (q90 : Obj.El (ISub p)) (q91 : Reidx q73.stage) (q92 : (i : ShelfModel.Sample) → Subtype (q14 (q22.run (q52.run (q64.run (q69.run (q73.run
                    (q91.run i)))))))) (q93 : Rep q91.stage q90 q92) => have q94 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q2 (q13.run (q22.run (q52.run (q64.run (q69.run (q73.run (q91.run i))))))))
                    (@Transfer.Prog.models_empty q91.stage) (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ q67 q69) q73) q91) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ p _ (fun i =>
                    q14 (q22.run (q52.run (q64.run (q69.run (q73.run (q91.run i))))))) q94 (@Rep.reidx _ _ _ p _ (Rep.reidx q87 q73) q91) :); have q96 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q95 :);
                    have q109 := (Rep.reidx (@Rep.reidx _ q7 _ P.obj _ (@Rep.reidx _ q7 _ P.obj _ (@Rep.reidx _ q7 _ P.obj _ (Rep.reidx (Rep.reidx (Rep.reidx q6 q13) q22) q52) q64) q69) q73) q91 :); have q119 := (fun (q97 : Obj.El (ISub p))
                    (q98 : Reidx q91.stage) (q99 : (i : ShelfModel.Sample) → Subtype (q14 (q22.run (q52.run (q64.run (q69.run (q73.run (q91.run (q98.run i))))))))) (q100 : Rep q98.stage q97 q99) => have q101 := (Rep.reidx
                    (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ q67 q69) q73) q91) q98 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q2 (q13.run (q22.run (q52.run (q64.run
                    (q69.run (q73.run (q91.run (q98.run i))))))))) (@Transfer.Prog.models_empty q98.stage) q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ p _ (fun i => q14 (q22.run (q52.run (q64.run
                    (q69.run (q73.run (q91.run (q98.run i)))))))) q102 (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (Rep.reidx q87 q73) q91) q98) :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Subtype ρ.2) (ISub p) _ q90 _ (fun i =>
                    q92 (q98.run i)) q103 (@Rep.reidx _ _ _ q90 q92 q93 q98) :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 I p q90) _ q104 :); have q106 := (Transfer.tr_eq _ _ (ival q90) _ _ _ q105
                    (@Rep.reidx _ I _ q68 _ (@Rep.reidx _ I _ q68 _ (@Rep.reidx _ I _ q68 q70 q71 q73) q91) q98) :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 I p q97) _
                    (@Transfer.Prog.models_push _ _ _ _ _ q97 _ q99 q103 q100) :); have q108 := (Transfer.tr_eq _ _ (ival q97) _ _ _ q107 (@Rep.reidx _ I _ q72 _ (@Rep.reidx _ I _ q72 q74 q75 q91) q98) :);
                    have q110 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ (ISub p) _ (fun i => Subtype (q14 (q22.run (q52.run (q64.run (q69.run (q73.run (q91.run (q98.run i))))))))) (@Transfer.Prog.models_empty q98.stage)
                    (@Transfer.Prog.rep_readType _ _ _ _ _ q103) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q7 _ P.obj _ (fun i => q5 (q13.run (q22.run (q52.run (q64.run (q69.run (q73.run (q91.run
                    (q98.run i))))))))) q110 (Rep.reidx q109 q98) :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (ISub p) P.obj) _ f _ (fun i => q23 (q52.run (q64.run (q69.run (q73.run (q91.run
                    (q98.run i))))))) q111 (Rep.reidx (Rep.reidx q112 q91) q98) :); have q114 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (ISub p) _ q90 _ (fun i => q92 (q98.run i)) q113 (@Rep.reidx _ _ _ q90 q92 q93 q98) :);
                    have q115 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (ISub p) P.obj f q90) _ q114 :); have q116 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (ISub p) P.obj f q97) _
                    (@Transfer.Prog.models_push _ _ _ _ _ q97 _ q99 q113 q100) :); have q117 := (Transfer.tr_eq _ _ (ieval f q90) (ieval f q97) _ _ q115 q116 :); (Transfer.tr_and _ _ _ _ q106 (Transfer.tr_and _ _ _ _ q108 q117) :) :);
                    (@Transfer.tr_ex q91.stage (ISub p) (fun i => Subtype (q14 (q22.run (q52.run (q64.run (q69.run (q73.run (q91.run i)))))))) (fun b => ival q90 = q68 ∧ ival b = q72 ∧ ieval f q90 = ieval f b) (fun i b => (q92 i).val = q70
                    (q73.run (q91.run i)) ∧ b.val = q74 (q91.run i) ∧ q23 (q52.run (q64.run (q69.run (q73.run (q91.run i))))) (q92 i) = q23 (q52.run (q64.run (q69.run (q73.run (q91.run i))))) b) q96 q119 :) :); have q122 := (Transfer.tr_ex
                    (ISub p) _ (fun a => ∃ b, ival a = q68 ∧ ival b = q72 ∧ ieval f a = ieval f b) (fun i a => ∃ b, a.val = q70 (q73.run i) ∧ b.val = q74 i ∧ q23 (q52.run (q64.run (q69.run (q73.run i)))) a = q23 (q52.run (q64.run (q69.run
                    (q73.run i)))) b) q89 q121 :); have q156 := (fun (q123 : Obj.El q48) (q124 : Reidx q73.stage) (q125 : (i : ShelfModel.Sample) → { i_1 // ¬q14 (q22.run (q52.run (q64.run (q69.run (q73.run (q124.run i)))))) i_1 })
                    (q126 : Rep q124.stage q123 q125) => have q127 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q2 (q13.run (q22.run (q52.run (q64.run (q69.run (q73.run (q124.run i))))))))
                    (@Transfer.Prog.models_empty q124.stage) (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ q67 q69) q73) q124) :); have q128 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q43) _
                    (@Transfer.Prog.models_push _ _ _ _ _ p _ _ q127 (@Rep.reidx _ _ _ p _ (Rep.reidx q87 q73) q124)) :); have q129 := (@Transfer.Prog.models_push q124.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (IPred I)
                    (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) q45 (fun i => ⟨PUnit.unit, q2 (q13.run (q22.run (q52.run (q64.run (q69.run (q73.run (q124.run i)))))))⟩) (fun i i_1 => ¬q14 (q22.run (q52.run
                    (q64.run (q69.run (q73.run (q124.run i)))))) i_1) q127 q128 :); have q130 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q129 :); have q144 := (Rep.reidx (@Rep.reidx _ q7 _ Q.obj _ (@Rep.reidx _ q7 _ Q.obj _
                    (@Rep.reidx _ q7 _ Q.obj _ (Rep.reidx (Rep.reidx (Rep.reidx q9 q13) q22) q52) q64) q69) q73) q124 :); have q147 := (Rep.reidx (@Rep.reidx _ _ _ g _ (@Rep.reidx _ _ _ g _
                    (@Rep.reidx _ _ _ g q53 q54 q64) q69) q73) q124 :); have q154 := (fun (q131 : Obj.El q48) (q132 : Reidx q124.stage)
                    (q133 : (i : ShelfModel.Sample) → { i_1 // ¬q14 (q22.run (q52.run (q64.run (q69.run (q73.run (q124.run (q132.run i))))))) i_1 }) (q134 : Rep q132.stage q131 q133) => have q135 := (Rep.reidx (@Rep.reidx _ q4 _ I _
                    (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ q67 q69) q73) q124) q132 :); have q136 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ I _ (fun i => q2 (q13.run (q22.run (q52.run (q64.run (q69.run (q73.run
                    (q124.run (q132.run i))))))))) (@Transfer.Prog.models_empty q132.stage) q135 :); have q137 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q43) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ q136
                    (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (Rep.reidx q87 q73) q124) q132)) :); have q138 := (@Transfer.Prog.models_push q132.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (IPred I)
                    (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) q4 Transfer.Prog.empty I) q45 (fun i => ⟨PUnit.unit, q2 (q13.run (q22.run (q52.run (q64.run (q69.run (q73.run (q124.run (q132.run i))))))))⟩) (fun i i_1 => ¬q14 (q22.run
                    (q52.run (q64.run (q69.run (q73.run (q124.run (q132.run i))))))) i_1) q136 q137 :); have q139 := (Transfer.Prog.models_push _ (fun ρ => Subtype ρ.2) q48 _ q123 _ (fun i => q125 (q132.run i)) q138
                    (@Rep.reidx _ q48 _ q123 q125 q126 q132) :); have q140 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 I q45 q123) _ q139 :); have q141 := (Transfer.tr_eq _ _ (ival q123) _ _ _ q140 (@Rep.reidx _ I _ q68 _
                    (@Rep.reidx _ I _ q68 _ (@Rep.reidx _ I _ q68 q70 q71 q73) q124) q132) :); have q142 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 I q45 q131) _ (@Transfer.Prog.models_push _ _ _ q48 _ q131 _ q133 q138 q134) :);
                    have q143 := (Transfer.tr_eq _ _ (ival q131) _ _ _ q142 (@Rep.reidx _ I _ q72 _ (@Rep.reidx _ I _ q72 q74 q75 q124) q132) :); have q145 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) q4 _ q48 _ (fun i =>
                    { i_1 // ¬q14 (q22.run (q52.run (q64.run (q69.run (q73.run (q124.run (q132.run i))))))) i_1 }) (@Transfer.Prog.models_empty q132.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q138) :);
                    have q146 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q7 _ Q.obj _ (fun i => q8 (q13.run (q22.run (q52.run (q64.run (q69.run (q73.run (q124.run (q132.run i))))))))) q145 (Rep.reidx q144 q132) :);
                    have q148 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q48 Q.obj) _ g _ (fun i => q53 (q64.run (q69.run (q73.run (q124.run (q132.run i)))))) q146 (Rep.reidx q147 q132) :);
                    have q149 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q48 _ q123 _ (fun i => q125 (q132.run i)) q148 (@Rep.reidx _ q48 _ q123 q125 q126 q132) :); have q150 := (Transfer.Prog.rep_read _ _ _ _ _
                    (@ieval._proof_1 q48 Q.obj g q123) _ q149 :); have q151 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q48 Q.obj g q131) _ (@Transfer.Prog.models_push _ _ _ q48 _ q131 _ q133 q148 q134) :);
                    have q152 := (Transfer.tr_eq _ _ (ieval g q123) (ieval g q131) _ _ q150 q151 :); (Transfer.tr_and _ _ _ _ q141 (Transfer.tr_and _ _ _ _ q143 q152) :) :); (@Transfer.tr_ex q124.stage q48 (fun i =>
                    { i_1 // ¬q14 (q22.run (q52.run (q64.run (q69.run (q73.run (q124.run i)))))) i_1 }) (fun b => ival q123 = q68 ∧ ival b = q72 ∧ ieval g q123 = ieval g b) (fun i b => (q125 i).val = q70 (q73.run (q124.run i)) ∧ b.val = q74
                    (q124.run i) ∧ q53 (q64.run (q69.run (q73.run (q124.run i)))) (q125 i) = q53 (q64.run (q69.run (q73.run (q124.run i)))) b) q130 q154 :) :); have q157 := (Transfer.Prog.rep_read _ _ _ _ _
                    (Transfer.doneClose _ _ q43) _ q88 :); have q158 := (@Transfer.Prog.models_push q73.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                    Type u_1) q4 Transfer.Prog.empty I) q45 (fun i => ⟨PUnit.unit, q2 (q13.run (q22.run (q52.run (q64.run (q69.run (q73.run i))))))⟩) (fun i i_1 => ¬q14 (q22.run (q52.run (q64.run (q69.run (q73.run i))))) i_1) q79 q157 :);
                    have q159 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q158 :); have q160 := (Transfer.tr_ex q48 _ (fun a => ∃ b, ival a = q68 ∧ ival b = q72 ∧ ieval g a = ieval g b) (fun i a => ∃ b, a.val = q70
                    (q73.run i) ∧ b.val = q74 i ∧ q53 (q64.run (q69.run (q73.run i))) a = q53 (q64.run (q69.run (q73.run i))) b) q159 q156 :); (Transfer.tr_arrow _ _ _ _ q86 (Transfer.tr_or _ _ _ _ q122 q160) :) :);
                    have q163 := (Rep.reidx q67 q69 :); (@Transfer.tr_all ((q69.stage : ShelfModel.Stage) :) ((I : Obj) :) (((fun i => q2 (q13.run (q22.run (q52.run (q64.run (q69.run i)))))) : (ShelfModel.Sample → Type u_1)) :) (((fun j =>
                    ieval q62 q68 = ieval q62 j → (∃ a b, ival a = q68 ∧ ival b = j ∧ ieval f a = ieval f b) ∨ ∃ a b, ival a = q68 ∧ ival b = j ∧ ieval g a = ieval g b) : (Obj.El I → Prop)) :) (((fun i j => q65 (q69.run i) (q70 i) = q65
                    (q69.run i) j → (∃ a b, a.val = q70 i ∧ b.val = j ∧ q23 (q52.run (q64.run (q69.run i))) a = q23 (q52.run (q64.run (q69.run i))) b) ∨ ∃ a b, a.val = q70 i ∧ b.val = j ∧ q53 (q64.run (q69.run i)) a = q53 (q64.run
                    (q69.run i)) b) : ((i : ShelfModel.Sample) → q2 (q13.run (q22.run (q52.run (q64.run (q69.run i))))) → Prop)) :) q163 q162 :) :); (@Transfer.tr_all ((q64.stage : ShelfModel.Stage) :) ((I : Obj) :) (((fun i => q2 (q13.run
                    (q22.run (q52.run (q64.run i))))) : (ShelfModel.Sample → Type u_1)) :) (((fun i =>
                    ∀ (j : Obj.El I), ieval q62 i = ieval q62 j → (∃ a b, ival a = i ∧ ival b = j ∧ ieval f a = ieval f b) ∨ ∃ a b, ival a = i ∧ ival b = j ∧ ieval g a = ieval g b) : (Obj.El I → Prop)) :) (((fun i i_1 => ∀ (j : q2 (q13.run
                    (q22.run (q52.run (q64.run i))))), q65 i i_1 = q65 i j → (∃ a b, a.val = i_1 ∧ b.val = j ∧ q23 (q52.run (q64.run i)) a = q23 (q52.run (q64.run i)) b) ∨ ∃ a b, a.val = i_1 ∧ b.val = j ∧ q53 (q64.run i) a = q53
                    (q64.run i) b) : ((i : ShelfModel.Sample) → q2 (q13.run (q22.run (q52.run (q64.run i)))) → Prop)) :) q67 q165 :) :); have q168 := (@Transfer.tr_ex ((q52.stage : ShelfModel.Stage) :) ((q63 : Obj) :) (((fun i => q2
                    (q13.run (q22.run (q52.run i))) → q5 (q13.run (q22.run (q52.run i))) ⊕ q8 (q13.run (q22.run (q52.run i)))) : (ShelfModel.Sample → Type (max 3 u_1))) :) (((fun t =>
                    ∀ (i j : Obj.El I), ieval t i = ieval t j → (∃ a b, ival a = i ∧ ival b = j ∧ ieval f a = ieval f b) ∨ ∃ a b, ival a = i ∧ ival b = j ∧ ieval g a = ieval g b) : (Obj.El q63 → Prop)) :) (((fun i t => ∀ (i_1 j : q2
                    (q13.run (q22.run (q52.run i)))), t i_1 = t j → (∃ a b, a.val = i_1 ∧ b.val = j ∧ q23 (q52.run i) a = q23 (q52.run i) b) ∨ ∃ a b, a.val = i_1 ∧ b.val = j ∧ q53 i a = q53 i b) : ((i : ShelfModel.Sample) → (q2 (q13.run
                    (q22.run (q52.run i))) → q5 (q13.run (q22.run (q52.run i))) ⊕ q8 (q13.run (q22.run (q52.run i)))) → Prop)) :) q61 q167 :);
                    have q172 : (∀ (q169 : ShelfModel.Sample), ∃ (t : q2 (q13.run (q22.run (q52.run q169))) → q5 (q13.run (q22.run (q52.run q169))) ⊕ q8 (q13.run (q22.run (q52.run q169)))), ∀ (i j : q2 (q13.run (q22.run
                      (q52.run q169)))), t i = t j → (∃ (a : Subtype (q14 (q22.run (q52.run q169)))) (b : Subtype (q14 (q22.run (q52.run q169)))), a.val = i ∧ b.val = j ∧ q23 (q52.run q169) a = q23
                      (q52.run q169) b) ∨ ∃ (a : { i : q2 (q13.run (q22.run (q52.run q169))) // ¬q14 (q22.run (q52.run q169)) i })
                      (b : { i : q2 (q13.run (q22.run (q52.run q169))) // ¬q14 (q22.run (q52.run q169)) i }), a.val = i ∧ b.val = j ∧ q53 q169 a = q53 q169 b) := (fun (q169 : ShelfModel.Sample) => let q170 := (q13.run (q22.run
                    (q52.run q169)) :); (@q0 (q2 q170) (q5 q170) (q8 q170) (q14 (q22.run (q52.run q169))) (q23 (q52.run q169)) (q53 q169) :) :); (Transfer.doneBase q52.stage _ (Transfer.finish _ _ q168 q172) :) :); (Transfer.discharge _ _
                    (Arr q48 Q.obj) _ _ q51 q174 :) :); (Transfer.discharge _ _ (Arr (ISub p) P.obj) _ _ q21 q176 :) :); (Transfer.discharge _ _ (IPred I) _ _ q12 q178 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4)
                    (Type 3)) q179 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q181 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q183 :)
                  exact Transfer.doneClose _ _ q185); clear I R p f h g k; intro I capture capture p f g)
    classical
    refine ⟨fun i => if m : p i then .inl (f ⟨i,m⟩) else .inr (g ⟨i,m⟩), fun i j => ?_⟩
    dsimp; split_ifs
    · exact fun e => .inl ⟨_,_,rfl,rfl,Sum.inl.inj e⟩
    · simp
    · simp
    · exact fun e => .inr ⟨_,_,rfl,rfl,Sum.inr.inj e⟩
  refine ⟨⟨S,this⟩,t,fun i j z => ?_⟩

  rcases e i j z with ⟨a,b,rfl,rfl,m⟩|⟨a,b,rfl,rfl,m⟩
  · exact h _ _ m
  · exact k _ _ m

theorem Petit.split {I : Obj} {α : I → Type u} {S : Space} [∀ i, Law (α i) S]
    (p : IPred I) {x : ∀ i, α i}
    (l : Petit (fun j : ISub p => x (ival j)))
    (r : Petit (fun j : ISub (otherSide p) => x (ival j))) : Petit x :=
  ⟨.split p l.legal r.legal,.split p l.small r.small⟩

end OAI.NumberTheory.RankCircuits.NSA
