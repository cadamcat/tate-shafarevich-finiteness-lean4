-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.Horizon

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

/-- Representable by an internal function. -/
def IsInternal {A : Obj.{u}} {B : Obj.{v}} (f : A → B) : Prop :=
  ∃ g : A ⟶ᵢ B, f = g

theorem isInternal_arr {A : Obj.{u}} {B : Obj.{v}} (f : A ⟶ᵢ B) :
    IsInternal (fun i => f i) := ⟨f,rfl⟩

structure Space where
  Carrier : Type u
  plot {I : Probe} : (I → Carrier) → Prop
  empty {I : Probe} (h : ¬Nonempty I) (x : I → Carrier) : plot x
  reindex {I J : Probe} {x : I → Carrier} (h : plot x)
    (r : J ⟶ᵢ I) : plot (fun j => x (r j))
  patch {I : Probe} (p : IPred I) {x y z : I → Carrier}
    (hx : plot x) (hy : plot y)
    (hl : ∀ i, i ∈ p → z i = x i)
    (hr : ∀ i, i ∉ p → z i = y i) : plot z


instance : CoeSort Space (Type u) := ⟨Space.Carrier⟩

theorem Space.locality (S : Space) {I : Probe} (p : IPred I)
    {x : I → S}
    (yes : ∀ r : I ⟶ᵢ I, (∀ i, r i ∈ p) → S.plot (fun i => x (r i)))
    (no : ∀ r : I ⟶ᵢ I, (∀ i, r i ∉ p) → S.plot (fun i => x (r i))) :
    S.plot x := by
  by_cases h : ∀ i, i ∈ p
  · simpa using yes (iid I) (fun _ => h _)
  by_cases g : ∀ i, i ∉ p
  · simpa using no (iid I) (fun _ => g _)
  obtain ⟨ry,hy,ey⟩ : ∃ r : I ⟶ᵢ I, (∀ i, r i ∈ p) ∧ (∀ i, i ∈ p → r i = i) := by
    (suffices q0 : ∀ (capture : Type 3) (p : capture → Prop), (¬∀ (i : capture), ¬p i) → ∃ (r : capture → capture), (∀ (i : capture), p (r i)) ∧ ∀ (i : capture), p i → r i = i from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := GermKit.U.standard (Type 3)
        let q6 := fixed Prop
        let q18 := Arr I.obj q6
        let q32 := Arr I.obj I.obj
        have q85 := fun (q1 : ShelfModel.Stage) => have q83 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 I.obj q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I.obj _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q6 _ (fun i => Prop) q5 (@Transfer.tr_std q1 Type Prop) :); have q8 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q82 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → Prop) (q11 : Rep q9.stage p q10) => have q24 := (fun (q12 : Obj.El I.obj) (q13 : Reidx q9.stage)
          (q14 : (i : ShelfModel.Sample) → q2 (q9.run (q13.run i))) (q15 : Rep q13.stage q12 q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I.obj _ (fun i => q2 (q9.run (q13.run i)))
          (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q9) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q6 _ (fun i => Prop) q16 (@Transfer.tr_std q13.stage Type Prop) :);
          have q19 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q18 _ p _ (fun i => q10 (q13.run i)) q17 (Rep.reidx q11 q13) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I.obj _ q12 _ q14 q19 q15 :);
          have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I.obj q6 p q12) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Prop) q6 _ (ieval p q12) _ (fun i => q10 (q13.run i) (q14 i))
          (@Transfer.Prog.models_empty q13.stage) q21 :); have q23 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q22 :); (Transfer.tr_not (q12 ∈ p) _ q23 :) :); have q25 := (@Transfer.tr_all q9.stage I.obj (fun i => q2 (q9.run i))
          (fun i => i ∉ p) (fun i i_1 => ¬q10 i i_1) (Rep.reidx q3 q9) q24 :); have q80 := (fun (q26 : Reidx q9.stage) (q27 : ∀ (i : ShelfModel.Sample), ¬∀ (i_1 : q2 (q9.run (q26.run i))), ¬q10 (q26.run i) i_1) =>
          have q28 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I.obj _ (fun i => q2 (q9.run (q26.run i))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx q3 q9) q26) :); have q29 := (Transfer.Prog.models_push _
          (fun ρ => Type 3) q4 _ I.obj _ (fun i => q2 (q9.run (q26.run i))) q28 (Rep.reidx (Rep.reidx q3 q9) q26) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q29 :); have q75 := (fun (q31 : Obj.El q32)
          (q33 : Reidx q26.stage) (q34 : (i : ShelfModel.Sample) → q2 (q9.run (q26.run (q33.run i))) → q2 (q9.run (q26.run (q33.run i)))) (q35 : Rep q33.stage q31 q34) => have q53 := (fun (q36 : Obj.El I.obj) (q37 : Reidx q33.stage)
          (q38 : (i : ShelfModel.Sample) → q2 (q9.run (q26.run (q33.run (q37.run i))))) (q39 : Rep q37.stage q36 q38) => have q40 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q26) q33) q37 :);
          have q41 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I.obj _ (fun i => q2 (q9.run (q26.run (q33.run (q37.run i))))) (@Transfer.Prog.models_empty q37.stage) q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) (GermKit.U.standard Type) _ q6 _ (fun i => Prop) q41 (@Transfer.tr_std q37.stage Type Prop) :); have q43 := (Rep.reidx (Rep.reidx (Rep.reidx q11 q26) q33) q37 :); have q44 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2 → ρ.2) q18 _ p _ (fun i => q10 (q26.run (q33.run (q37.run i)))) q42 q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I.obj _ (fun i => q2 (q9.run (q26.run (q33.run (q37.run i))))) q41 q40 :);
          have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q32 _ q31 _ (fun i => q34 (q37.run i)) q45 (Rep.reidx q35 q37) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I.obj _ q36 _ q38 q46 q39 :);
          have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I.obj I.obj q31 q36) _ q47 :); have q49 := (@Transfer.Prog.models_push q37.stage ((ρ : (_ : (_ : PUnit.{1}) × Type 3) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I.obj
          (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type 3) × Type) (fun ρ => ρ.1.2 → ρ.2) q18 (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type 3) q4 Transfer.Prog.empty I.obj) q6) p) (ieval q31 q36) (fun i => ⟨⟨⟨PUnit.unit, q2 (q9.run (q26.run (q33.run (q37.run i))))⟩, Prop⟩, q10 (q26.run (q33.run (q37.run i)))⟩) (fun i => q34 (q37.run i) (q38 i)) q44 q48 :);
          have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I.obj q6 p (ieval q31 q36)) _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Prop) q6 _ (ieval p (ieval q31 q36)) _ (fun i => q10 (q26.run (q33.run
          (q37.run i))) (q34 (q37.run i) (q38 i))) (@Transfer.Prog.models_empty q37.stage) q50 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q51 :) :); have q54 := (@Transfer.tr_all q33.stage I.obj (fun i => q2 (q9.run (q26.run
          (q33.run i)))) (fun i => ieval q31 i ∈ p) (fun i i_1 => q10 (q26.run (q33.run i)) (q34 i i_1)) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q26) q33) q53 :); have q73 := (fun (q55 : Obj.El I.obj) (q56 : Reidx q33.stage)
          (q57 : (i : ShelfModel.Sample) → q2 (q9.run (q26.run (q33.run (q56.run i))))) (q58 : Rep q56.stage q55 q57) => have q59 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q26) q33) q56 :);
          have q60 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I.obj _ (fun i => q2 (q9.run (q26.run (q33.run (q56.run i))))) (@Transfer.Prog.models_empty q56.stage) q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) (GermKit.U.standard Type) _ q6 _ (fun i => Prop) q60 (@Transfer.tr_std q56.stage Type Prop) :); have q62 := (Rep.reidx (Rep.reidx (Rep.reidx q11 q26) q33) q56 :); have q63 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2 → ρ.2) q18 _ p _ (fun i => q10 (q26.run (q33.run (q56.run i)))) q61 q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I.obj _ q55 _ q57 q63 q58 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 I.obj q6 p q55) _ q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Prop) q6 _ (ieval p q55) _ (fun i => q10 (q26.run (q33.run (q56.run i))) (q57 i)) (@Transfer.Prog.models_empty q56.stage) q65 :);
          have q67 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I.obj _ (fun i => q2 (q9.run (q26.run (q33.run (q56.run i))))) q60 q59 :);
          have q69 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q32 _ q31 _ (fun i => q34 (q56.run i)) q68 (Rep.reidx q35 q56) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I.obj _ q55 _ q57 q69 q58 :);
          have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I.obj I.obj q31 q55) _ q70 :); (Transfer.tr_arrow (q55 ∈ p) _ _ _ q67 (Transfer.tr_eq _ _ (ieval q31 q55) _ _ _ q71 q58) :) :); have q74 := (Transfer.tr_all _ _
          (fun i => i ∈ p → ieval q31 i = i) (fun i i_1 => q10 (q26.run (q33.run i)) i_1 → q34 i i_1 = i_1) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q26) q33) q73 :); (Transfer.tr_and _ _ _ _ q54 q74 :) :);
          have q76 := (@Transfer.tr_ex q26.stage q32 (fun i => q2 (q9.run (q26.run i)) → q2 (q9.run (q26.run i))) (fun r => (∀ (i : Obj.El I.obj), ieval r i ∈ p) ∧ ∀ i ∈ p, ieval r i = i) (fun i r => (∀ (i_1 : q2 (q9.run (q26.run i))), q10
          (q26.run i) (r i_1)) ∧ ∀ (i_1 : q2 (q9.run (q26.run i))), q10 (q26.run i) i_1 → r i_1 = i_1) q30 q75 :); have q78 := (fun (q77 : ShelfModel.Sample) => q0 _ _ (q27 q77) :); (Transfer.doneBase q26.stage _
          (Transfer.finish _ _ q76 q78) :) :); (Transfer.dischargeProof _ _ _ g _ (Transfer.tr_not _ _ q25) q80 :) :); (Transfer.discharge _ _ (IPred I.obj) _ _ q8 q82 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q83 :)
        exact Transfer.doneClose _ _ q85); clear p yes no h g; intro capture p g)
    classical
    push Not at g
    obtain ⟨j,hj⟩ := g
    exact ⟨fun i => if p i then i else j,
      fun i => by dsimp; split <;> assumption, fun _ h => if_pos h⟩
  obtain ⟨rn,hn,en⟩ : ∃ r : I ⟶ᵢ I, (∀ i, r i ∉ p) ∧ (∀ i, i ∉ p → r i = i) := by
    (suffices q0 : ∀ (capture : Type 3) (p : capture → Prop), (¬∀ (i : capture), p i) → ∃ (r : capture → capture), (∀ (i : capture), ¬p (r i)) ∧ ∀ (i : capture), ¬p i → r i = i from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := GermKit.U.standard (Type 3)
        let q6 := fixed Prop
        let q18 := Arr I.obj q6
        let q32 := Arr I.obj I.obj
        have q85 := fun (q1 : ShelfModel.Stage) => have q83 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 I.obj q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I.obj _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q6 _ (fun i => Prop) q5 (@Transfer.tr_std q1 Type Prop) :); have q8 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q82 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → Prop) (q11 : Rep q9.stage p q10) => have q24 := (fun (q12 : Obj.El I.obj) (q13 : Reidx q9.stage)
          (q14 : (i : ShelfModel.Sample) → q2 (q9.run (q13.run i))) (q15 : Rep q13.stage q12 q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I.obj _ (fun i => q2 (q9.run (q13.run i)))
          (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q9) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q6 _ (fun i => Prop) q16 (@Transfer.tr_std q13.stage Type Prop) :);
          have q19 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q18 _ p _ (fun i => q10 (q13.run i)) q17 (Rep.reidx q11 q13) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I.obj _ q12 _ q14 q19 q15 :);
          have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I.obj q6 p q12) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Prop) q6 _ (ieval p q12) _ (fun i => q10 (q13.run i) (q14 i))
          (@Transfer.Prog.models_empty q13.stage) q21 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q22 :) :); have q25 := (Transfer.tr_all _ _ (fun i => i ∈ p) _ (Rep.reidx q3 q9) q24 :); have q80 := (fun (q26 : Reidx q9.stage)
          (q27 : ∀ (i : ShelfModel.Sample), ¬∀ (i_1 : q2 (q9.run (q26.run i))), q10 (q26.run i) i_1) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I.obj _ (fun i => q2 (q9.run (q26.run i)))
          (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx q3 q9) q26) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I.obj _ (fun i => q2 (q9.run (q26.run i))) q28 (Rep.reidx (Rep.reidx q3 q9) q26) :);
          have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q29 :); have q75 := (fun (q31 : Obj.El q32) (q33 : Reidx q26.stage) (q34 : (i : ShelfModel.Sample) → q2 (q9.run (q26.run (q33.run i))) → q2 (q9.run (q26.run
          (q33.run i)))) (q35 : Rep q33.stage q31 q34) => have q53 := (fun (q36 : Obj.El I.obj) (q37 : Reidx q33.stage) (q38 : (i : ShelfModel.Sample) → q2 (q9.run (q26.run (q33.run (q37.run i))))) (q39 : Rep q37.stage q36 q38) =>
          have q40 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q26) q33) q37 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I.obj _ (fun i => q2 (q9.run (q26.run (q33.run (q37.run i)))))
          (@Transfer.Prog.models_empty q37.stage) q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q6 _ (fun i => Prop) q41 (@Transfer.tr_std q37.stage Type Prop) :); have q43 := (Rep.reidx
          (Rep.reidx (Rep.reidx q11 q26) q33) q37 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q18 _ p _ (fun i => q10 (q26.run (q33.run (q37.run i)))) q42 q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ =>
          Type 3) q4 _ I.obj _ (fun i => q2 (q9.run (q26.run (q33.run (q37.run i))))) q41 q40 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q32 _ q31 _ (fun i => q34 (q37.run i)) q45 (Rep.reidx q35 q37) :);
          have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I.obj _ q36 _ q38 q46 q39 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I.obj I.obj q31 q36) _ q47 :);
          have q49 := (@Transfer.Prog.models_push q37.stage ((ρ : (_ : (_ : PUnit.{1}) × Type 3) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I.obj (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type 3) × Type) (fun ρ => ρ.1.2 → ρ.2) q18
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) q4 Transfer.Prog.empty I.obj) q6) p) (ieval q31 q36) (fun i => ⟨⟨⟨PUnit.unit, q2 (q9.run
          (q26.run (q33.run (q37.run i))))⟩, Prop⟩, q10 (q26.run (q33.run (q37.run i)))⟩) (fun i => q34 (q37.run i) (q38 i)) q44 q48 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I.obj q6 p (ieval q31 q36)) _ q49 :);
          have q51 := (Transfer.Prog.models_push _ (fun ρ => Prop) q6 _ (ieval p (ieval q31 q36)) _ (fun i => q10 (q26.run (q33.run (q37.run i))) (q34 (q37.run i) (q38 i))) (@Transfer.Prog.models_empty q37.stage) q50 :);
          have q52 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q51 :); (Transfer.tr_not (ieval q31 q36 ∈ p) _ q52 :) :); have q54 := (@Transfer.tr_all q33.stage I.obj (fun i => q2 (q9.run (q26.run (q33.run i)))) (fun i =>
          ieval q31 i ∉ p) (fun i i_1 => ¬q10 (q26.run (q33.run i)) (q34 i i_1)) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q26) q33) q53 :); have q73 := (fun (q55 : Obj.El I.obj) (q56 : Reidx q33.stage) (q57 : (i : ShelfModel.Sample) → q2
          (q9.run (q26.run (q33.run (q56.run i))))) (q58 : Rep q56.stage q55 q57) => have q59 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q26) q33) q56 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I.obj _
          (fun i => q2 (q9.run (q26.run (q33.run (q56.run i))))) (@Transfer.Prog.models_empty q56.stage) q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q6 _ (fun i => Prop) q60
          (@Transfer.tr_std q56.stage Type Prop) :); have q62 := (Rep.reidx (Rep.reidx (Rep.reidx q11 q26) q33) q56 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q18 _ p _ (fun i => q10 (q26.run (q33.run
          (q56.run i)))) q61 q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I.obj _ q55 _ q57 q63 q58 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I.obj q6 p q55) _ q64 :);
          have q66 := (Transfer.Prog.models_push _ (fun ρ => Prop) q6 _ (ieval p q55) _ (fun i => q10 (q26.run (q33.run (q56.run i))) (q57 i)) (@Transfer.Prog.models_empty q56.stage) q65 :); have q67 := (Transfer.Prog.tr_readProp _
          (fun ρ => ρ.2) _ _ q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I.obj _ (fun i => q2 (q9.run (q26.run (q33.run (q56.run i))))) q60 q59 :); have q69 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2 → ρ.2) q32 _ q31 _ (fun i => q34 (q56.run i)) q68 (Rep.reidx q35 q56) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I.obj _ q55 _ q57 q69 q58 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 I.obj I.obj q31 q55) _ q70 :); (Transfer.tr_arrow _ _ _ _ (Transfer.tr_not (q55 ∈ p) _ q67) (Transfer.tr_eq _ _ (ieval q31 q55) _ _ _ q71 q58) :) :); have q74 := (Transfer.tr_all _ _ (fun i =>
          i ∉ p → ieval q31 i = i) (fun i i_1 => ¬q10 (q26.run (q33.run i)) i_1 → q34 i i_1 = i_1) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q26) q33) q73 :); (Transfer.tr_and _ _ _ _ q54 q74 :) :); have q76 := (@Transfer.tr_ex q26.stage q32
          (fun i => q2 (q9.run (q26.run i)) → q2 (q9.run (q26.run i))) (fun r => (∀ (i : Obj.El I.obj), ieval r i ∉ p) ∧ ∀ i ∉ p, ieval r i = i) (fun i r => (∀ (i_1 : q2 (q9.run (q26.run i))), ¬q10 (q26.run i) (r i_1)) ∧ ∀ (i_1 : q2 (q9.run
          (q26.run i))), ¬q10 (q26.run i) i_1 → r i_1 = i_1) q30 q75 :); have q78 := (fun (q77 : ShelfModel.Sample) => q0 _ _ (q27 q77) :); (Transfer.doneBase q26.stage _ (Transfer.finish _ _ q76 q78) :) :);
          (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_not _ _ q25) q80 :) :); (Transfer.discharge _ _ (IPred I.obj) _ _ q8 q82 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q83 :)
        exact Transfer.doneClose _ _ q85); clear p yes no h g hy ey; intro capture p h)
    classical
    push Not at h
    obtain ⟨j,hj⟩ := h
    exact ⟨fun i => if p i then j else i,
      fun i => by dsimp; split <;> assumption, fun _ h => if_neg h⟩


  exact S.patch p (yes ry hy) (no rn hn)
    (fun _ h => congrArg x (ey _ h).symm) (fun _ h => congrArg x (en _ h).symm)

/-- Plot semantics on α via map to a space. -/
class Law (α : Sort u) (S : outParam Space.{v}) where
  code : α → S

def Plot {I : Probe} {α : I → Sort u} {S : Space.{v}} [∀ i, Law (α i) S]
    (x : ∀ i, α i) : Prop := S.plot (fun i => Law.code (x i))

def Legal {α : Sort u} {S : Space.{v}} [Law α S] (x : α) : Prop :=
  ∀ (I : Probe), Plot (fun _ : I => x)

class AllLegal (α : Sort u) {S : Space.{v}} [Law α S] : Prop where
  legal_all : ∀ x : α, Legal x

export AllLegal (legal_all)

theorem Legal.plot {α : Sort u} {S : Space} [Law α S] {x : α} (h : Legal x)
    {I : Probe} : Plot (fun _ : I => x) := h I

section
variable {I : Probe} {α : I → Sort u} {S : Space} [∀ i, Law (α i) S]

theorem Plot.reindex {x : ∀ i, α i} (hx : Plot x) {J : Probe} (r : J ⟶ᵢ I) :
    Plot (fun j => x (r j)) := S.reindex hx r


theorem Plot.legal {x : ∀ i, α i} (hx : Plot x) (i : I) : Legal (x i) := by
  intro J
  have h := S.reindex hx (iconst J i)
  have eq : (fun j : J => Law.code (x (iconst J i j))) =
      fun _ => Law.code (x i) :=
    funext fun j => congrArg (fun k => Law.code (x k)) (iconst_apply ..)
  exact (congrArg S.plot eq).mp h

theorem plot_locality (p : IPred I) {x : ∀ i, α i}
    (yes : ∀ r : I ⟶ᵢ I, (∀ i, r i ∈ p) → Plot (fun i => x (r i)))
    (no : ∀ r : I ⟶ᵢ I, (∀ i, r i ∉ p) → Plot (fun i => x (r i))) :
    Plot x :=
  S.locality p (x := fun i => Law.code (x i)) yes no

end

def trivialSpace (α : Type u) : Space where
  Carrier := α
  plot _ := True
  empty _ _ := trivial
  reindex _ _ := trivial
  patch := by intros; trivial

/-- Law declaring all families plots (use with care). -/
@[implicit_reducible] def Law.trivial (α : Sort u) : Law α (trivialSpace Unit) := ⟨fun _ => ()⟩

instance (p : Prop) : Law p (trivialSpace Unit) := Law.trivial p
instance (p : Prop) : AllLegal p := ⟨fun _ _ => trivial⟩

theorem plot_proof {I : Probe} {p : I → Prop} (h : ∀ i, p i) : Plot h := trivial


@[implicit_reducible] def Law.pull {α : Sort u} {β : Sort v} {S : Space}
    [Law β S] (f : α → β) : Law α S :=
  ⟨fun x => Law.code (f x)⟩

instance {α : Sort u} {S : Space} [Law α S] (p : α → Prop) :
    Law (Subtype p) S := Law.pull Subtype.val

instance {α : Sort u} {S : Space} [Law α S] [AllLegal α] (p : α → Prop) :
    AllLegal (Subtype p) := ⟨fun x => legal_all x.val⟩

instance {α : Sort u} {S : Space} [Law α S] :
    AllLegal {x : α // Legal x} := ⟨fun x => x.property⟩

def Space.prod (S : Space.{u}) (T : Space.{v}) : Space where
  Carrier := S × T
  plot x := S.plot (fun i => (x i).1) ∧ T.plot (fun i => (x i).2)
  empty h _ := ⟨S.empty h _,T.empty h _⟩
  reindex h r := ⟨S.reindex h.1 r,T.reindex h.2 r⟩
  patch := by
    intro I p x y z hx hy hl hr
    exact ⟨S.patch p hx.1 hy.1 (fun _ h => congrArg Prod.fst (hl _ h))
        (fun _ h => congrArg Prod.fst (hr _ h)),
      T.patch p hx.2 hy.2 (fun _ h => congrArg Prod.snd (hl _ h))
        (fun _ h => congrArg Prod.snd (hr _ h))⟩


instance {α : Type u} {β : Type v} {S : Space} {T : Space} [Law α S] [Law β T] :
    Law (α × β) (S.prod T) := ⟨fun x => (Law.code x.1, Law.code x.2)⟩


instance {α : Type u} {β : Type v} {S : Space} {T : Space}
    [Law α S] [Law β T] [AllLegal α] [AllLegal β] :
    AllLegal (α × β) :=
  ⟨fun x I => ⟨legal_all x.1 I,legal_all x.2 I⟩⟩

instance {α : Type u} {β : α → Type v} {S : Space} {T : Space}
    [Law α S] [∀ x, Law (β x) T] :
    Law (Sigma β) (S.prod T) := ⟨fun x => (Law.code x.1, Law.code x.2)⟩

instance {α : Type u} {β : α → Type v} {S : Space} {T : Space}
    [Law α S] [∀ x, Law (β x) T] [AllLegal α] [∀ x, AllLegal (β x)] :
    AllLegal (Sigma β) :=
  ⟨fun x I => ⟨legal_all x.1 I,legal_all x.2 I⟩⟩


/-- Relation space for encoding functions. A family is a plot if,
also after reindexing, *any* permitted outputs form a plot when
inputs do. -/
def Space.hom (S : Space.{u}) (T : Space.{v}) : Space where
  Carrier := S → T → Prop
  plot {I} f :=
    ∀ (J : Probe) (r : J ⟶ᵢ I) (x : J → S) (y : J → T),
      S.plot x → (∀ j, f (r j) (x j) (y j)) → T.plot y
  empty h _ _ r _ _ _ _ := T.empty (fun ⟨j⟩ => h ⟨r j⟩) _
  reindex h r J e x y hx hxy :=
    h J (icomp r e) x y hx (fun j => by rw [icomp_apply]; exact hxy j)
  patch := by
    intro I p f g h hf hg hl hr J r x y hx hxy
    apply T.locality (icomp p r)
    · intro e he
      refine hf J (icomp r e) _ _ (S.reindex hx e) fun j => ?_
      have hy : r (e j) ∈ p := by
        change Truth _
        rw [← icomp_apply]
        exact he j
      rw [icomp_apply, ← hl _ hy]
      exact hxy _
    · intro e he
      refine hg J (icomp r e) _ _ (S.reindex hx e) fun j => ?_
      have hy : r (e j) ∉ p := by
        change ¬Truth _
        rw [← icomp_apply]
        exact he j
      rw [icomp_apply, ← hr _ hy]
      exact hxy _


instance {α : Sort u} {β : α → Type v} {S : Space} {T : Space}
    [Law α S] [∀ x, Law (β x) T] :
    Law (∀ x, β x) (S.hom T) :=
  ⟨fun f a b => ∃ x, Law.code x = a ∧ Law.code (f x) = b⟩

section
variable {I : Probe} {α : I → Sort u} {β : ∀ i, α i → Type v}
variable {S : Space} {T : Space}
variable [∀ i, Law (α i) S] [∀ i x, Law (β i x) T]

theorem plot_fun {f : ∀ i x, β i x}
    (h : ∀ (J : Probe) (r : J ⟶ᵢ I) (x : ∀ j, α (r j)), Plot x →
      Plot (fun j => f (r j) (x j))) :
    Plot f := by
  intro J r a b ha hab
  change ∀ j, ∃ x, Law.code x = a j ∧ Law.code (f (r j) x) = b j at hab
  have hs : ∃ x : ∀ j, α (r j), (∀ j, Law.code (x j) = a j) ∧
      (∀ j, Law.code (f (r j) (x j)) = b j) := by
    -- Choice for Sort u
    choose x hx hy using hab
    exact ⟨x,hx,hy⟩
  obtain ⟨x,hx,hy⟩ := hs
  rw [← funext hx] at ha
  rw [← funext hy]
  exact h J r x ha


theorem Plot.app {f : ∀ i x, β i x} (hf : Plot f) {x : ∀ i, α i} (hx : Plot x) :
    Plot (fun i => f i (x i)) :=
  hf I (iid I) _ _ hx (by
    intro i
    rw [iid_apply]
    exact ⟨_,rfl,rfl⟩)

end

section
variable {α : Sort u} {β : α → Type v} {S : Space} {T : Space}
variable [Law α S] [∀ x, Law (β x) T]

theorem legal_fun {f : ∀ x, β x}
    (h : ∀ (I : Probe) (x : I → α), Plot x → Plot (fun i => f (x i))) :
    Legal f :=
  fun _ => plot_fun (fun J _ => h J)

theorem Legal.app {f : ∀ x, β x} (hf : Legal f) {x : α} (hx : Legal x) :
    Legal (f x) :=
  fun _ => Plot.app hf.plot hx.plot

theorem Legal.map {f : ∀ x, β x} (hf : Legal f) {I : Probe} {x : I → α} (hx : Plot x) :
    Plot (fun i => f (x i)) :=
  Plot.app hf.plot hx

end


/-- Space for quotient constructions: encode via possible representatives.
A family is a plot if witnessed by a plot. -/
def Space.witness (S : Space.{u}) : Space where
  Carrier := S → Prop
  plot {I} c := ∃ w : I → S, S.plot w ∧ ∀ i, c i (w i)
  empty h _ :=
    ⟨fun i => (h ⟨i⟩).elim, S.empty h _, fun i => (h ⟨i⟩).elim⟩
  reindex h r :=
    let ⟨_,hw,hc⟩ := h
    ⟨_,S.reindex hw r,fun _ => hc _⟩
  patch := by
    classical
    rintro I p x y z ⟨a,ha,hxa⟩ ⟨b,hb,hyb⟩ hl hr
    refine ⟨fun i => if i ∈ p then a i else b i,
      S.patch p ha hb (fun _ h => if_pos h) (fun _ h => if_neg h), fun i => ?_⟩
    dsimp
    split
    · rename_i h
      rw [hl _ h]
      exact hxa _
    · rename_i h
      rw [hr _ h]
      exact hyb _

/-- Law from a representation relation with a type with law. -/
@[implicit_reducible] def Law.present {α : Sort u} {β : Sort v}
    {S : Space} [Law α S] (R : α → β → Prop) : Law β S.witness :=
  ⟨fun b w => ∃ a, Law.code a = w ∧ R a b⟩


theorem plot_present {I : Probe} {α : I → Sort u} {β : I → Sort v}
    {S : Space} [∀ i, Law (α i) S] (R : ∀ i, α i → β i → Prop) (b : ∀ i, β i) :
    @Plot I β _ (fun i => Law.present (R i)) b ↔
      ∃ a, Plot a ∧ ∀ i, R i (a i) (b i) := by
  constructor
  · rintro ⟨w,hw,h⟩
    change ∀ i, ∃ x, Law.code x = w i ∧ R i x (b i) at h
    choose a ha hab using h
    rw [← funext ha] at hw
    exact ⟨_,hw,hab⟩
  · rintro ⟨a,ha,h⟩
    exact ⟨_,ha,fun i => ⟨a i,rfl,h i⟩⟩

theorem legal_present {α : Sort u} {β : Sort v} {S : Space} [Law α S]
    {R : α → β → Prop} {a b} (ha : Legal a) (h : R a b) :
    @Legal β _ (Law.present R) b :=
  fun _ => (plot_present (fun _ => R) _).mpr ⟨_,ha.plot,fun _ => h⟩

end OAI.NumberTheory.RankCircuits.NSA
