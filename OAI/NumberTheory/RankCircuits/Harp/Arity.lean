-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.RankCircuits.NSA.RSumMore

/-!
# Indexing books and sums

Two helpers for the spectral NS proof.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp

open NSA Growth

variable {I J K : Obj.{0}} {G : Scale}

/-- Index by a disjoint union. -/
def UnionObj (I J : Obj.{0}) : Obj := Transfer.Prog.readType ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => (delta% (delta% ρ.1).2) ⊕ (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
  (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) J)

namespace UnionObj

def left (i : I) : UnionObj I J := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (delta% (delta% ρ.1).2)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) ⊕ (delta% (delta% ρ.1).2)) (fun ρ => Sum.inl (delta% ρ.2))
  (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => (delta% (delta% ρ.1).2)) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
  (GermKit.U.standard Type) Transfer.Prog.empty I) J) i) (UnionObj I J) (by
                                       (set_option backward.isDefEq.respectTransparency false in
                                        have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q16 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2 (q4.run i))
                                          (q6 : Rep q4.stage i q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                          (Rep.reidx q3 q4) :); have q14 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q4.stage J q7) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                          (GermKit.U.standard Type) _ J _ q7 q9 q8 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q5 q10 q6 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                          ρ.1.2 ⊕ ρ.2) _ _ q10 :); have q13 := (@Transfer.Prog.fits q4.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.1.2 ⊕ ρ.1.2) (fun ρ => Sum.inl ρ.2) (Transfer.Prog.push
                                          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                          (GermKit.U.standard Type) Transfer.Prog.empty I) J) i) (UnionObj I J) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run i)⟩, q7 i⟩, q5 i⟩) q11 q12 :); (Transfer.doneBase q4.stage _ q13 :) :);
                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage (Type 1) Type) q14 :) :); (Transfer.discharge _ _ _ _ _ q3 q16 :) :);
                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q17 :)
                                        exact Transfer.doneClose _ _ q19))
def right (j : J) : UnionObj I J := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (delta% ρ.2)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) ⊕ (delta% (delta% ρ.1).2)) (fun ρ => Sum.inr (delta% ρ.2)) (Transfer.Prog.push
  ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => (delta% ρ.2)) J (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
  (GermKit.U.standard Type) Transfer.Prog.empty I) J) j) (UnionObj I J) (by
                                        (set_option backward.isDefEq.respectTransparency false in
                                         have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 J q2) => have q16 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2 (q4.run i))
                                           (q6 : Rep q4.stage j q5) => have q14 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q4.stage I q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q7
                                           (@Transfer.Prog.models_empty q4.stage) q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q2 (q4.run i)) q9 (Rep.reidx q3 q4) :);
                                           have q11 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) J _ j _ q5 q10 q6 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ⊕ ρ.2) _ _ q10 :); have q13 := (@Transfer.Prog.fits q4.stage
                                           ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.2) (fun ρ => ρ.1.1.2 ⊕ ρ.1.2) (fun ρ => Sum.inr ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2) J (Transfer.Prog.push
                                           ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) J) j) (UnionObj I J) (fun i =>
                                           ⟨⟨⟨PUnit.unit, q7 i⟩, q2 (q4.run i)⟩, q5 i⟩) q11 q12 :); (Transfer.doneBase q4.stage _ q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage (Type 1) Type) q14 :) :);
                                           (Transfer.discharge _ _ _ _ _ q3 q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q17 :)
                                         exact Transfer.doneClose _ _ q19))
def elim (a : I ⟶ᵢ K) (b : J ⟶ᵢ K) : UnionObj I J ⟶ᵢ K := Transfer.Prog.read
  ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × ((delta% (delta% (delta% ρ.1).1).2) → (delta% ρ.2))) × ((delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2))) (fun ρ =>
  (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) ⊕ (delta% (delta% (delta% (delta% ρ.1).1).1).2) → (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Sum.elim (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
  ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × ((delta% (delta% (delta% ρ.1).1).2) → (delta% ρ.2))) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2)) (Arr J K) (Transfer.Prog.push
  ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → (delta% ρ.2)) (Arr I K) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type)
  (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) J) K) a) b) (Arr (UnionObj I J) K) (by
                                                              (set_option backward.isDefEq.respectTransparency false in
                                                               have q37 := fun (q1 : ShelfModel.Stage) => have q35 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                 (GermKit.U.standard Type) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q33 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 K q4) =>
                                                                 have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ K _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :);
                                                                 have q32 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → q4 (q9.run i)) (q11 : Rep q9.stage a q10) => have q30 := (fun
                                                                 (q12 : ShelfModel.Sample → Type) (q13 : Rep q9.stage J q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ q12
                                                                 (@Transfer.Prog.models_empty q9.stage) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ K _ (fun i => q4 (q9.run i)) q14
                                                                 (Rep.reidx q5 q9) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q29 := (fun (q17 : Reidx q9.stage) (q18 : (i : ShelfModel.Sample) → q12
                                                                 (q17.run i) → q4 (q9.run (q17.run i))) (q19 : Rep q17.stage b q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2
                                                                 (q9.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q3 q9) q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                 (GermKit.U.standard Type) _ J _ (fun i => q12 (q17.run i)) q20 (Rep.reidx q13 q17) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ K _
                                                                 (fun i => q4 (q9.run (q17.run i))) q21 (Rep.reidx (Rep.reidx q5 q9) q17) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.2) (Arr I K) _ a _ (fun i => q10
                                                                 (q17.run i)) q22 (Rep.reidx q11 q17) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2) (Arr J K) _ b _ q18 q23 q19 :);
                                                                 have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (UnionObj I J) _ (fun i => q2 (q9.run (q17.run i)) ⊕ q12 (q17.run i))
                                                                 (@Transfer.Prog.models_empty q17.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q21) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                 (GermKit.U.standard Type) _ K _ (fun i => q4 (q9.run (q17.run i))) q25 (Rep.reidx (Rep.reidx q5 q9) q17) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                 ρ.1.2 → ρ.2) _ _ q26 :); have q28 := (@Transfer.Prog.fits q17.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 → ρ.2)) × (ρ.1.1.2 → ρ.1.2))
                                                                 (fun ρ => ρ.1.1.1.1.2 ⊕ ρ.1.1.1.2 → ρ.1.1.2) (fun ρ => Sum.elim ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 → ρ.2))
                                                                 (fun ρ => ρ.1.1.2 → ρ.1.2) (Arr J K) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 → ρ.2) (Arr I K) (Transfer.Prog.push
                                                                 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                                                 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) J) K) a) b) (Arr (UnionObj I J) K) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q9.run
                                                                 (q17.run i))⟩, q12 (q17.run i)⟩, q4 (q9.run (q17.run i))⟩, q10 (q17.run i)⟩, q18 i⟩) q24 q27 :); (Transfer.doneBase q17.stage _ q28 :) :); (Transfer.discharge _ _
                                                                 (Arr J K) _ _ q16 q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage (Type 1) Type) q30 :) :); (Transfer.discharge _ _ (Arr I K) _ _ q8 q32 :) :);
                                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q35 :)
                                                               exact Transfer.doneClose _ _ q37))

theorem cases (k : UnionObj I J) : (∃ i, k = left i) ∨ ∃ j, k = right j := by
  (suffices q0 : ∀ {I J : Type} (k : I ⊕ J), (∃ i, k = Sum.inl i) ∨ ∃ j, k = Sum.inr j from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q29 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) J
      have q83 := fun (q1 : ShelfModel.Stage) => have q81 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q79 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 J q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ⊕ ρ.2) _ _ q8 :);
        have q78 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → q2 (q10.run i) ⊕ q5 (q10.run i)) (q12 : Rep q10.stage k q11) => have q42 := (fun (q13 : Obj.El I) (q14 : Reidx q10.stage) (q15 : (i : ShelfModel.Sample) → q2
        (q10.run (q14.run i))) (q16 : Rep q14.stage q13 q15) => have q36 := (fun (q17 : ShelfModel.Stage) => have q34 := (fun (q18 : ShelfModel.Sample → Type) (q19 : Rep q17 I q18) => have q33 := (fun (q20 : Reidx q17)
        (q21 : (i : ShelfModel.Sample) → q18 (q20.run i)) (q22 : Rep q20.stage q13 q21) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q18 (q20.run i)) (@Transfer.Prog.models_empty q20.stage)
        (Rep.reidx q19 q20) :); have q31 := (fun (q23 : ShelfModel.Sample → Type) (q24 : Rep q20.stage J q23) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q23 q25 q24 :); have q27 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2) I _ q13 _ q21 q26 q22 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ⊕ ρ.2) _ _ q26 :); have q30 := (@Transfer.Prog.fits q20.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ =>
        ρ.1.1.2 ⊕ ρ.1.2) (fun ρ => Sum.inl ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) I q29 q13) (UnionObj I J) (fun i => ⟨⟨⟨PUnit.unit, q18 (q20.run i)⟩, q23 i⟩, q21 i⟩) q27 q28 :);
        (Transfer.doneBase q20.stage _ q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20.stage (Type 1) Type) q31 :) :); (Transfer.discharge _ _ _ _ _ q19 q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17
        (Type 1) Type) q34 :) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q10.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q3 q10) q14) :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q5 (q10.run (q14.run i))) q37 (Rep.reidx (Rep.reidx q6 q10) q14) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q13 _ q15 q38 q16 :);
        have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q36) _ q39 :); (Transfer.tr_eq _ _ _ (left q13) _ _ (Rep.reidx q12 q14) q40 :) :); have q43 := (Transfer.tr_ex _ _ (fun i => k = left i) (fun i i_1 =>
        q11 i = Sum.inl i_1) (Rep.reidx q3 q10) q42 :); have q72 := (fun (q44 : Obj.El J) (q45 : Reidx q10.stage) (q46 : (i : ShelfModel.Sample) → q5 (q10.run (q45.run i))) (q47 : Rep q45.stage q44 q46) => have q66 := (fun
        (q48 : ShelfModel.Stage) => have q64 := (fun (q49 : ShelfModel.Sample → Type) (q50 : Rep q48 J q49) => have q63 := (fun (q51 : Reidx q48) (q52 : (i : ShelfModel.Sample) → q49 (q51.run i)) (q53 : Rep q51.stage q44 q52) =>
        have q61 := (fun (q54 : ShelfModel.Sample → Type) (q55 : Rep q51.stage I q54) => have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q54 (@Transfer.Prog.models_empty q51.stage) q55 :);
        have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q49 (q51.run i)) q56 (Rep.reidx q50 q51) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) J _ q44 _ q52 q57 q53 :);
        have q59 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ⊕ ρ.2) _ _ q57 :); have q60 := (@Transfer.Prog.fits q51.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.2) (fun ρ => ρ.1.1.2 ⊕ ρ.1.2) (fun ρ => Sum.inr ρ.2)
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2) J q29 q44) (UnionObj I J) (fun i => ⟨⟨⟨PUnit.unit, q54 i⟩, q49 (q51.run i)⟩, q52 i⟩) q58 q59 :); (Transfer.doneBase q51.stage _ q60 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q51.stage (Type 1) Type) q61 :) :); (Transfer.discharge _ _ _ _ _ q50 q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q48 (Type 1) Type) q64 :) :);
        have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q10.run (q45.run i))) (@Transfer.Prog.models_empty q45.stage) (Rep.reidx (Rep.reidx q3 q10) q45) :); have q68 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ J _ (fun i => q5 (q10.run (q45.run i))) q67 (Rep.reidx (Rep.reidx q6 q10) q45) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) J _ q44 _ q46 q68 q47 :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q66) _ q69 :); (Transfer.tr_eq _ _ _ (right q44) _ _ (Rep.reidx q12 q45) q70 :) :); have q73 := (Transfer.tr_ex _ _ (fun j => k = right j) (fun i j => q11 i = Sum.inr j) (Rep.reidx q6 q10) q72 :);
        have q76 := (fun (q74 : ShelfModel.Sample) => @q0 (q2 (q10.run q74)) (q5 (q10.run q74)) (q11 q74) :); have q77 := (Transfer.finish _ _ (Transfer.tr_or _ _ _ _ q43 q73) q76 :); (Transfer.doneBase q10.stage _ q77 :) :);
        (Transfer.discharge _ _ (UnionObj I J) _ _ q9 q78 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q79 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q81 :)
      exact Transfer.doneClose _ _ q83); clear I J cases k; intro I J k)
  cases k
  · exact .inl ⟨_,rfl⟩
  · exact .inr ⟨_,rfl⟩

@[simp] theorem elim_left (a : I ⟶ᵢ K) (b : J ⟶ᵢ K) (i : I) :
    elim a b (left i) = a i := by (suffices q0 : ∀ {K I J : Type} (a : I → K) (b : J → K) (i : I), Sum.elim a b (Sum.inl i) = a i from (by
                                      set_option backward.isDefEq.respectTransparency false in
                                      let q4 := GermKit.U.standard Type
                                      let q24 := UnionObj I J
                                      let q57 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) J
                                      have q67 := fun (q30 : ShelfModel.Stage) => have q65 := (fun (q31 : ShelfModel.Sample → Type) (q32 : Rep q30 I q31) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q31
                                        (@Transfer.Prog.models_empty q30) q32 :); have q63 := (fun (q33 : ShelfModel.Sample → Type) (q34 : Rep q30 K q33) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ K _ q33 q35 q34 :);
                                        have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q36 :); have q62 := (fun (q38 : Reidx q30) (q39 : (i : ShelfModel.Sample) → q31 (q38.run i) → q33 (q38.run i))
                                        (q40 : Rep q38.stage a q39) => have q60 := (fun (q41 : ShelfModel.Sample → Type) (q42 : Rep q38.stage J q41) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q41
                                        (@Transfer.Prog.models_empty q38.stage) q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ K _ (fun i => q33 (q38.run i)) q43 (Rep.reidx q34 q38) :);
                                        have q45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q44 :); have q59 := (fun (q46 : Reidx q38.stage) (q47 : (i : ShelfModel.Sample) → q41 (q46.run i) → q33 (q38.run (q46.run i)))
                                        (q48 : Rep q46.stage b q47) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q31 (q38.run (q46.run i))) (@Transfer.Prog.models_empty q46.stage) (Rep.reidx
                                        (Rep.reidx q32 q38) q46) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q41 (q46.run i)) q49 (Rep.reidx q42 q46) :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
                                        Type) q4 _ K _ (fun i => q33 (q38.run (q46.run i))) q50 (Rep.reidx (Rep.reidx q34 q38) q46) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.2) (Arr I K) _ a _ (fun i => q39
                                        (q46.run i)) q51 (Rep.reidx q40 q46) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2) (Arr J K) _ b _ q47 q52 q48 :); have q54 := (Transfer.Prog.models_push _ (fun ρ =>
                                        Type) q4 _ q24 _ (fun i => q31 (q38.run (q46.run i)) ⊕ q41 (q46.run i)) (@Transfer.Prog.models_empty q46.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q50) :); have q55 := (Transfer.Prog.models_push _
                                        (fun ρ => Type) q4 _ K _ (fun i => q33 (q38.run (q46.run i))) q54 (Rep.reidx (Rep.reidx q34 q38) q46) :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q55 :);
                                        have q58 := (@Transfer.Prog.fits q46.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 → ρ.2)) × (ρ.1.1.2 → ρ.1.2)) (fun ρ => ρ.1.1.1.1.2 ⊕ ρ.1.1.1.2 → ρ.1.1.2) (fun ρ =>
                                        Sum.elim ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 → ρ.2)) (fun ρ => ρ.1.1.2 → ρ.1.2) (Arr J K) (Transfer.Prog.push
                                        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 → ρ.2) (Arr I K) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 q57 K) a) b) (Arr q24 K) (fun i =>
                                        ⟨⟨⟨⟨⟨PUnit.unit, q31 (q38.run (q46.run i))⟩, q41 (q46.run i)⟩, q33 (q38.run (q46.run i))⟩, q39 (q46.run i)⟩, q47 i⟩) q53 q56 :); (Transfer.doneBase q46.stage _ q58 :) :); (Transfer.discharge _ _
                                        (Arr J K) _ _ q45 q59 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q38.stage (Type 1) Type) q60 :) :); (Transfer.discharge _ _ (Arr I K) _ _ q37 q62 :) :);
                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 (Type 1) Type) q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 (Type 1) Type) q65 :)
                                      let q72 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q24) K
                                      have q92 := fun (q74 : ShelfModel.Stage) => have q90 := (fun (q75 : ShelfModel.Sample → Type) (q76 : Rep q74 I q75) => have q89 := (fun (q77 : Reidx q74) (q78 : (i : ShelfModel.Sample) → q75
                                        (q77.run i)) (q79 : Rep q77.stage i q78) => have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q75 (q77.run i)) (@Transfer.Prog.models_empty q77.stage) (Rep.reidx q76 q77) :);
                                        have q87 := (fun (q80 : ShelfModel.Sample → Type) (q81 : Rep q77.stage J q80) => have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q80 q82 q81 :);
                                        have q84 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q78 q83 q79 :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ⊕ ρ.2) _ _ q83 :);
                                        have q86 := (@Transfer.Prog.fits q77.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.1.2 ⊕ ρ.1.2) (fun ρ => Sum.inl ρ.2) (Transfer.Prog.push
                                        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) I q57 i) q24 (fun i => ⟨⟨⟨PUnit.unit, q75 (q77.run i)⟩, q80 i⟩, q78 i⟩) q84 q85 :); (Transfer.doneBase q77.stage _ q86 :) :);
                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q77.stage (Type 1) Type) q87 :) :); (Transfer.discharge _ _ _ _ _ q76 q89 :) :);
                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q74 (Type 1) Type) q90 :)
                                      have q117 := fun (q1 : ShelfModel.Stage) => have q115 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 K q2) => have q113 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 I q5) =>
                                        have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ K _ q2 q9 q3 :);
                                        have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q111 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q1 J q7) => have q110 := (fun (q12 : Reidx q1)
                                        (q13 : (i : ShelfModel.Sample) → q5 (q12.run i) → q2 (q12.run i)) (q14 : Rep q12.stage a q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q7 (q12.run i))
                                        (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q8 q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ K _ (fun i => q2 (q12.run i)) q15 (Rep.reidx q3 q12) :);
                                        have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :); have q109 := (fun (q18 : Reidx q12.stage) (q19 : (i : ShelfModel.Sample) → q7 (q12.run (q18.run i)) → q2 (q12.run
                                        (q18.run i))) (q20 : Rep q18.stage b q19) => have q107 := (fun (q21 : Reidx q18.stage) (q22 : (i : ShelfModel.Sample) → q5 (q12.run (q18.run (q21.run i)))) (q23 : Rep q21.stage i q22) =>
                                        have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q12.run (q18.run (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx
                                        (Rep.reidx q6 q12) q18) q21) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q7 (q12.run (q18.run (q21.run i)))) q25 (Rep.reidx (Rep.reidx
                                        (Rep.reidx q8 q12) q18) q21) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ⊕ ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q24 _ (fun i => q5 (q12.run
                                        (q18.run (q21.run i))) ⊕ q7 (q12.run (q18.run (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ K _ (fun i => q2 (q12.run
                                        (q18.run (q21.run i)))) q28 (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q18) q21) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ K _ (fun i => q2 (q12.run (q18.run (q21.run i)))) q26
                                        (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q18) q21) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.2) (Arr I K) _ a _ (fun i => q13 (q18.run (q21.run i))) q68 (Rep.reidx
                                        (Rep.reidx q14 q18) q21) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2) (Arr J K) _ b _ (fun i => q19 (q21.run i)) q69 (Rep.reidx q20 q21) :);
                                        have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q67) _ q70 :); have q73 := (@Transfer.Prog.models_push q21.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2)
                                        (Arr q24 K) q72 (elim a b) (fun i => ⟨⟨PUnit.unit, q5 (q12.run (q18.run (q21.run i))) ⊕ q7 (q12.run (q18.run (q21.run i)))⟩, q2 (q12.run (q18.run (q21.run i)))⟩) (fun i => Sum.elim (q13 (q18.run
                                        (q21.run i))) (q19 (q21.run i))) q29 q71 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q22 q26 q23 :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _
                                        (Transfer.doneClose _ _ q92) _ q93 :); have q95 := (@Transfer.Prog.models_push q21.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q24 (Transfer.Prog.push
                                        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q24 K) q72 (elim a b)) (left i) (fun i => ⟨⟨⟨PUnit.unit, q5 (q12.run (q18.run (q21.run i))) ⊕ q7 (q12.run (q18.run (q21.run i)))⟩, q2
                                        (q12.run (q18.run (q21.run i)))⟩, Sum.elim (q13 (q18.run (q21.run i))) (q19 (q21.run i))⟩) (fun i => Sum.inl (q22 i)) q73 q94 :); have q96 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q24 K
                                        (elim a b) (left i)) _ q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ K _ (fun i => q2 (q12.run (q18.run (q21.run i)))) q25 (Rep.reidx (Rep.reidx
                                        (Rep.reidx q3 q12) q18) q21) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I K) _ a _ (fun i => q13 (q18.run (q21.run i))) q97 (Rep.reidx (Rep.reidx q14 q18) q21) :);
                                        have q99 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q22 q98 q23 :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I K a i) _ q99 :); have q101 := (Transfer.tr_eq _ _
                                        (ieval (elim a b) (left i)) (ieval a i) _ _ q96 q100 :); have q105 : (∀ (q102 : ShelfModel.Sample), Sum.elim (q13 (q18.run (q21.run q102))) (q19 (q21.run q102)) (Sum.inl (q22 q102)) = q13 (q18.run
                                                                                                   (q21.run q102)) (q22 q102)) := (fun (q102 : ShelfModel.Sample) => let q103 := (q12.run (q18.run (q21.run q102)) :); (@q0 (q2 q103) (q5 q103)
                                        (q7 q103) (q13 (q18.run (q21.run q102))) (q19 (q21.run q102)) (q22 q102) :) :); (Transfer.doneBase q21.stage _ (Transfer.finish _ _ q101 q105) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx
                                        (Rep.reidx q6 q12) q18) q107 :) :); (Transfer.discharge _ _ (Arr J K) _ _ q17 q109 :) :); (Transfer.discharge _ _ (Arr I K) _ _ q11 q110 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
                                        (Type 1) Type) q111 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q113 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q115 :)
                                      exact Transfer.doneClose _ _ q117); clear I J K elim_left a b i; intro K I J a b i); rfl
@[simp] theorem elim_right (a : I ⟶ᵢ K) (b : J ⟶ᵢ K) (j : J) :
    elim a b (right j) = b j := by (suffices q0 : ∀ {K I J : Type} (a : I → K) (b : J → K) (j : J), Sum.elim a b (Sum.inr j) = b j from (by
                                       set_option backward.isDefEq.respectTransparency false in
                                       let q4 := GermKit.U.standard Type
                                       let q24 := UnionObj I J
                                       let q57 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) J
                                       have q67 := fun (q30 : ShelfModel.Stage) => have q65 := (fun (q31 : ShelfModel.Sample → Type) (q32 : Rep q30 I q31) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q31
                                         (@Transfer.Prog.models_empty q30) q32 :); have q63 := (fun (q33 : ShelfModel.Sample → Type) (q34 : Rep q30 K q33) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ K _ q33 q35 q34 :);
                                         have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q36 :); have q62 := (fun (q38 : Reidx q30) (q39 : (i : ShelfModel.Sample) → q31 (q38.run i) → q33 (q38.run i))
                                         (q40 : Rep q38.stage a q39) => have q60 := (fun (q41 : ShelfModel.Sample → Type) (q42 : Rep q38.stage J q41) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q41
                                         (@Transfer.Prog.models_empty q38.stage) q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ K _ (fun i => q33 (q38.run i)) q43 (Rep.reidx q34 q38) :);
                                         have q45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q44 :); have q59 := (fun (q46 : Reidx q38.stage) (q47 : (i : ShelfModel.Sample) → q41 (q46.run i) → q33 (q38.run (q46.run i)))
                                         (q48 : Rep q46.stage b q47) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q31 (q38.run (q46.run i))) (@Transfer.Prog.models_empty q46.stage) (Rep.reidx
                                         (Rep.reidx q32 q38) q46) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q41 (q46.run i)) q49 (Rep.reidx q42 q46) :); have q51 := (Transfer.Prog.models_push _
                                         (fun ρ => Type) q4 _ K _ (fun i => q33 (q38.run (q46.run i))) q50 (Rep.reidx (Rep.reidx q34 q38) q46) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.2) (Arr I K) _ a _ (fun i =>
                                         q39 (q46.run i)) q51 (Rep.reidx q40 q46) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2) (Arr J K) _ b _ q47 q52 q48 :); have q54 := (Transfer.Prog.models_push _ (fun ρ =>
                                         Type) q4 _ q24 _ (fun i => q31 (q38.run (q46.run i)) ⊕ q41 (q46.run i)) (@Transfer.Prog.models_empty q46.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q50) :);
                                         have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ K _ (fun i => q33 (q38.run (q46.run i))) q54 (Rep.reidx (Rep.reidx q34 q38) q46) :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                         ρ.1.2 → ρ.2) _ _ q55 :); have q58 := (@Transfer.Prog.fits q46.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 → ρ.2)) × (ρ.1.1.2 → ρ.1.2)) (fun ρ =>
                                         ρ.1.1.1.1.2 ⊕ ρ.1.1.1.2 → ρ.1.1.2) (fun ρ => Sum.elim ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 → ρ.2)) (fun ρ => ρ.1.1.2 → ρ.1.2) (Arr J K)
                                         (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 → ρ.2) (Arr I K) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 q57 K) a) b)
                                         (Arr q24 K) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q31 (q38.run (q46.run i))⟩, q41 (q46.run i)⟩, q33 (q38.run (q46.run i))⟩, q39 (q46.run i)⟩, q47 i⟩) q53 q56 :); (Transfer.doneBase q46.stage _ q58 :) :);
                                         (Transfer.discharge _ _ (Arr J K) _ _ q45 q59 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q38.stage (Type 1) Type) q60 :) :); (Transfer.discharge _ _ (Arr I K) _ _ q37 q62 :) :);
                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 (Type 1) Type) q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 (Type 1) Type) q65 :)
                                       let q72 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q24) K
                                       have q92 := fun (q74 : ShelfModel.Stage) => have q90 := (fun (q75 : ShelfModel.Sample → Type) (q76 : Rep q74 J q75) => have q89 := (fun (q77 : Reidx q74) (q78 : (i : ShelfModel.Sample) → q75
                                         (q77.run i)) (q79 : Rep q77.stage j q78) => have q87 := (fun (q80 : ShelfModel.Sample → Type) (q81 : Rep q77.stage I q80) => have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q80
                                         (@Transfer.Prog.models_empty q77.stage) q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q75 (q77.run i)) q82 (Rep.reidx q76 q77) :);
                                         have q84 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) J _ j _ q78 q83 q79 :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ⊕ ρ.2) _ _ q83 :); have q86 := (@Transfer.Prog.fits q77.stage
                                         ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.2) (fun ρ => ρ.1.1.2 ⊕ ρ.1.2) (fun ρ => Sum.inr ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2) J q57 j) q24 (fun i =>
                                         ⟨⟨⟨PUnit.unit, q80 i⟩, q75 (q77.run i)⟩, q78 i⟩) q84 q85 :); (Transfer.doneBase q77.stage _ q86 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q77.stage (Type 1) Type) q87 :) :);
                                         (Transfer.discharge _ _ _ _ _ q76 q89 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q74 (Type 1) Type) q90 :)
                                       have q118 := fun (q1 : ShelfModel.Stage) => have q116 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 K q2) => have q114 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 I q5) =>
                                         have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ K _ q2 q9 q3 :);
                                         have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q112 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q1 J q7) => have q111 := (fun (q12 : Reidx q1)
                                         (q13 : (i : ShelfModel.Sample) → q5 (q12.run i) → q2 (q12.run i)) (q14 : Rep q12.stage a q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q7 (q12.run i))
                                         (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q8 q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ K _ (fun i => q2 (q12.run i)) q15 (Rep.reidx q3 q12) :);
                                         have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :); have q110 := (fun (q18 : Reidx q12.stage) (q19 : (i : ShelfModel.Sample) → q7 (q12.run (q18.run i)) → q2 (q12.run
                                         (q18.run i))) (q20 : Rep q18.stage b q19) => have q108 := (fun (q21 : Reidx q18.stage) (q22 : (i : ShelfModel.Sample) → q7 (q12.run (q18.run (q21.run i)))) (q23 : Rep q21.stage j q22) =>
                                         have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q12.run (q18.run (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx
                                         (Rep.reidx q6 q12) q18) q21) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q7 (q12.run (q18.run (q21.run i)))) q25 (Rep.reidx (Rep.reidx
                                         (Rep.reidx q8 q12) q18) q21) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ⊕ ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q24 _ (fun i => q5 (q12.run
                                         (q18.run (q21.run i))) ⊕ q7 (q12.run (q18.run (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ K _ (fun i => q2 (q12.run
                                         (q18.run (q21.run i)))) q28 (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q18) q21) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ K _ (fun i => q2 (q12.run (q18.run (q21.run i)))) q26
                                         (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q18) q21) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.2) (Arr I K) _ a _ (fun i => q13 (q18.run (q21.run i))) q68 (Rep.reidx
                                         (Rep.reidx q14 q18) q21) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2) (Arr J K) _ b _ (fun i => q19 (q21.run i)) q69 (Rep.reidx q20 q21) :);
                                         have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q67) _ q70 :); have q73 := (@Transfer.Prog.models_push q21.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2)
                                         (Arr q24 K) q72 (elim a b) (fun i => ⟨⟨PUnit.unit, q5 (q12.run (q18.run (q21.run i))) ⊕ q7 (q12.run (q18.run (q21.run i)))⟩, q2 (q12.run (q18.run (q21.run i)))⟩) (fun i => Sum.elim (q13 (q18.run
                                         (q21.run i))) (q19 (q21.run i))) q29 q71 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) J _ j _ q22 q26 q23 :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _
                                         (Transfer.doneClose _ _ q92) _ q93 :); have q95 := (@Transfer.Prog.models_push q21.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q24 (Transfer.Prog.push
                                         ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q24 K) q72 (elim a b)) (right j) (fun i => ⟨⟨⟨PUnit.unit, q5 (q12.run (q18.run (q21.run i))) ⊕ q7 (q12.run (q18.run
                                         (q21.run i)))⟩, q2 (q12.run (q18.run (q21.run i)))⟩, Sum.elim (q13 (q18.run (q21.run i))) (q19 (q21.run i))⟩) (fun i => Sum.inr (q22 i)) q73 q94 :); have q96 := (Transfer.Prog.rep_read _ _ _ _ _
                                         (@ieval._proof_1 q24 K (elim a b) (right j)) _ q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q7 (q12.run (q18.run (q21.run i))))
                                         (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx (Rep.reidx q8 q12) q18) q21) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ K _ (fun i => q2 (q12.run (q18.run
                                         (q21.run i)))) q97 (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q18) q21) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr J K) _ b _ (fun i => q19 (q21.run i)) q98
                                         (Rep.reidx q20 q21) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ j _ q22 q99 q23 :); have q101 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J K b j) _ q100 :);
                                         have q102 := (Transfer.tr_eq _ _ (ieval (elim a b) (right j)) (ieval b j) _ _ q96 q101 :);
                                         have q106 : (∀ (q103 : ShelfModel.Sample), Sum.elim (q13 (q18.run (q21.run q103))) (q19 (q21.run q103)) (Sum.inr (q22 q103)) = q19 (q21.run q103) (q22 q103)) := (fun (q103 : ShelfModel.Sample) =>
                                         let q104 := (q12.run (q18.run (q21.run q103)) :); (@q0 (q2 q104) (q5 q104) (q7 q104) (q13 (q18.run (q21.run q103))) (q19 (q21.run q103)) (q22 q103) :) :); (Transfer.doneBase q21.stage _
                                         (Transfer.finish _ _ q102 q106) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q8 q12) q18) q108 :) :); (Transfer.discharge _ _ (Arr J K) _ _ q17 q110 :) :); (Transfer.discharge _ _
                                         (Arr I K) _ _ q11 q111 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q112 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q114 :) :);
                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q116 :)
                                       exact Transfer.doneClose _ _ q118); clear I J K elim_right a b j; intro K I J a b j); rfl

instance [fi : HFinite I] [fj : HFinite J] : HFinite (UnionObj I J) := by
  (suffices q0 : ∀ {I : Type} [fi : Finite I] {J : Type} [fj : Finite J], Finite (I ⊕ J) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q27 := fun (q1 : ShelfModel.Stage) => have q25 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q24 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q22 := (fun (q7 : ShelfModel.Sample → Type)
        (q8 : Rep q5.stage J q7) => have q9 := (Transfer.tr_fact (IsHFinite J) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ q7 (@Transfer.Prog.models_empty _) q8)) :); have q21 := (fun
        (q10 : Reidx q5.stage) (q11 : ∀ (i : ShelfModel.Sample), Finite (q7 (q10.run i))) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q10.run i)))
        (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q5) q10) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q7 (q10.run i)) q12 (Rep.reidx q8 q10) :);
        have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ⊕ ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (UnionObj I J) _ (fun i => q2 (q5.run (q10.run i)) ⊕ q7 (q10.run i))
        (@Transfer.Prog.models_empty q10.stage) q14 :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q15 :); have q17 := (Transfer.tr_fact (IsHFinite (UnionObj I J)) _ q16 :); have q19 := (fun
        (q18 : ShelfModel.Sample) => @q0 _ (q6 (q10.run q18)) _ (q11 q18) :); (Transfer.doneBase q10.stage _ (Transfer.finish _ _ q17 q19) :) :); (Transfer.dischargeProof _ _ _ fj _ q9 q21 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q5.stage (Type 1) Type) q22 :) :); (Transfer.dischargeProof _ _ _ fi _ q4 q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q25 :)
      exact Transfer.doneClose _ _ q27); clear I J instHFinite fi fj; intro I fi J fj); infer_instance

instance [G.Small I] [G.Small J] : G.Small (UnionObj I J) := by
  have fi := G.small_hFinite I
  have fj := G.small_hFinite J
  have : (hcard (UnionObj I J) : ℝˢ) = hcard I + hcard J := by
    (suffices q0 : ∀ {I : Type}, Finite I → ∀ {J : Type}, Finite J → Nat.cast (Nat.card (I ⊕ J)) = HAdd.hAdd (α := ℝ) (Nat.cast (Nat.card I)) (Nat.cast (Nat.card J)) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q12 := UnionObj I J
        have q13 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard q12)
        have q20 := @instAddHy._proof_1 ℝ Real.instAdd (hnatCast (hcard I)) (hnatCast (hcard J))
        have q40 := fun (q1 : ShelfModel.Stage) => have q38 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
          (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q37 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q35 := (fun (q7 : ShelfModel.Sample → Type)
          (q8 : Rep q5.stage J q7) => have q9 := (Transfer.tr_fact (IsHFinite J) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ q7 (@Transfer.Prog.models_empty _) q8)) :); have q34 := (fun
          (q10 : Reidx q5.stage) (q11 : ∀ (i : ShelfModel.Sample), Finite (q7 (q10.run i))) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q10.run i)))
          (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q5) q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q7 (q10.run i)) q14 (Rep.reidx q8 q10) :);
          have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ⊕ ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q12 _ (fun i => q2 (q5.run (q10.run i)) ⊕ q7 (q10.run i))
          (@Transfer.Prog.models_empty q10.stage) q16 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q12) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard q12) _ (fun i => Nat.card (q2
          (q5.run (q10.run i)) ⊕ q7 (q10.run i))) (@Transfer.Prog.models_empty q10.stage) q18 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 I) _ q14 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
          (hcard I) _ (fun i => Nat.card (q2 (q5.run (q10.run i)))) (@Transfer.Prog.models_empty q10.stage) q21 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard I)) _ q22 :);
          have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hcard I)) _ (fun i => Nat.cast (Nat.card (q2 (q5.run (q10.run i))))) (@Transfer.Prog.models_empty q10.stage) q23 :);
          have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q7 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q8 q10) :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _
          (hcard._proof_1 J) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard J) _ (fun i => Nat.card (q7 (q10.run i))) (@Transfer.Prog.models_empty q10.stage) q26 :);
          have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard J)) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hcard J)) _ (fun i => Nat.cast (Nat.card (q7
          (q10.run i)))) q24 q28 :); have q30 := (Transfer.tr_eq _ _ (hnatCast (hcard q12)) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q19) (Transfer.Prog.rep_read _ _ _ _ _ q20 _ q29) :); have q32 := (fun (q31 : ShelfModel.Sample) => q0
          (q6 (q10.run q31)) (q11 q31) :); (Transfer.doneBase q10.stage _ (Transfer.finish _ _ q30 q32) :) :); (Transfer.dischargeProof _ _ _ fj _ q9 q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage
          (Type 1) Type) q35 :) :); (Transfer.dischargeProof _ _ _ fi _ q4 q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q38 :)
        exact Transfer.doneClose _ _ q40); rename_i qc1 qc0; clear I J instSmall qc1 qc0 fi fj; intro I fi J fj); rw [Nat.card_sum,Nat.cast_add]
  exact ⟨inferInstance, this.symm ▸ (G.small_mod I).add (G.small_mod J)⟩

theorem sum [G.Small I] [G.Small J] {f : UnionObj I J → G.R} (hf : Legal f) :
    Scale.sum f = Scale.sum (fun i => f (left i)) + Scale.sum (fun j => f (right j)) := by
  have fi := G.small_hFinite I
  have fj := G.small_hFinite J
  obtain ⟨a,ha⟩ := hf.approxRes
  have e : hsum a = hsum (fun i => a (left i)) + hsum (fun j => a (right j)) := by
    (suffices q0 : ∀ {x12 : Type}, ∀ (x13 : Finite x12), ∀ {x14 : Type}, ∀ (x15 : Finite x14), ∀ (capture : Finite (x12 ⊕ x14)), ∀ (x17 : x12 ⊕ x14 → ℝ), @Eq ℝ (@FMeasure.eval (x12 ⊕ x14) (@FMeasure.count (x12 ⊕ x14) (@Finset.univ
       (x12 ⊕ x14) (@Fintype.ofFinite (x12 ⊕ x14) (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x12 ⊕ x14⟩, capture⟩)))) (fun x => x17 x)) (@HAdd.hAdd ℝ ℝ ℝ _ (@FMeasure.eval x12 (@FMeasure.count x12 (@Finset.univ x12 (@Fintype.ofFinite x12
       (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x12⟩, x13⟩)))) (fun i => x17 (Sum.inl i))) (@FMeasure.eval x14 (@FMeasure.count x14 (@Finset.univ x14 (@Fintype.ofFinite x14 (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x14⟩, x15⟩)))) (fun j => x17
       (Sum.inr j)))) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q29 := @instHFinite _ _ fi fj
        have q30 := @HMeasure.eval._proof_1 (UnionObj I J) (HMeasure.count (HFinset.univ (UnionObj I J))) (opackOn (HFinset.pred (HMeasure.supp (HMeasure.count (HFinset.univ (UnionObj I J))))) (ieval a))
        have q36 := @HMeasure.count._proof_1 (UnionObj I J) (HFinset.univ (UnionObj I J))
        have q59 := @instAddHy._proof_1 ℝ Real.instAdd (hsum fun i => ieval a (left i)) (hsum fun j => ieval a (right j))
        have q60 := @HMeasure.eval._proof_1 I (HMeasure.count (HFinset.univ I)) (opackOn (HFinset.pred (HMeasure.supp (HMeasure.count (HFinset.univ I)))) fun i => ieval a (left i))
        have q106 := @HMeasure.eval._proof_1 J (HMeasure.count (HFinset.univ J)) (opackOn (HFinset.pred (HMeasure.supp (HMeasure.count (HFinset.univ J)))) fun j => ieval a (right j))
        have q168 := fun (q1 : ShelfModel.Stage) => have q166 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
          (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q165 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q163 := (fun (q7 : ShelfModel.Sample → Type)
          (q8 : Rep q5.stage J q7) => have q9 := (Transfer.tr_fact (IsHFinite J) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ q7 (@Transfer.Prog.models_empty _) q8)) :); have q162 := (fun
          (q10 : Reidx q5.stage) (q11 : ∀ (i : ShelfModel.Sample), Finite (q7 (q10.run i))) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q10.run i)))
          (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q5) q10) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q7 (q10.run i)) q12 (Rep.reidx q8 q10) :);
          have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ⊕ ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (UnionObj I J) _ (fun i => q2 (q5.run (q10.run i)) ⊕ q7 (q10.run i))
          (@Transfer.Prog.models_empty q10.stage) q14 :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q15 :); have q17 := (Transfer.tr_fact (IsHFinite (UnionObj I J)) _ q16 :); have q160 := (fun
          (q18 : Reidx q10.stage) (q19 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run (q10.run (q18.run i))) ⊕ q7 (q10.run (q18.run i)))) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i =>
          q2 (q5.run (q10.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q10) q18) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q7
          (q10.run (q18.run i))) q20 (Rep.reidx (Rep.reidx q8 q10) q18) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ⊕ ρ.2) _ _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
          (UnionObj I J) _ (fun i => q2 (q5.run (q10.run (q18.run i))) ⊕ q7 (q10.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
          (fixed ℝ) _ (fun i => ℝ) q23 (@Transfer.tr_std q18.stage Type ℝ) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :); have q158 := (fun (q26 : Reidx q18.stage) (q27 : (i : ShelfModel.Sample) → q2
          (q5.run (q10.run (q18.run (q26.run i)))) ⊕ q7 (q10.run (q18.run (q26.run i))) → ℝ) (q28 : Rep q26.stage a q27) => have q31 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q10) q18) q26 :);
          have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q10.run (q18.run (q26.run i))))) (@Transfer.Prog.models_empty q26.stage) q31 :);
          have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q7 (q10.run (q18.run (q26.run i)))) q32 (Rep.reidx (Rep.reidx (Rep.reidx q8 q10) q18) q26) :);
          have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ⊕ ρ.2) _ _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (UnionObj I J) _ (fun i => q2 (q5.run (q10.run (q18.run
          (q26.run i)))) ⊕ q7 (q10.run (q18.run (q26.run i)))) (@Transfer.Prog.models_empty q26.stage) q34 :); have q38 := (fun (q37 : ShelfModel.Sample) => q19 (q26.run q37) :); have q39 := (@Transfer.Prog.models_assumeProof q26.stage
          ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (UnionObj I J)) q29 (fun i => ⟨PUnit.unit, q2 (q5.run (q10.run (q18.run
          (q26.run i)))) ⊕ q7 (q10.run (q18.run (q26.run i)))⟩) q38 q35 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ q29) _ q39 :); have q41 := (@Transfer.Prog.models_push q26.stage ((_ : PUnit.{1}) × Type)
          (fun ρ => Finset ρ.2) (HFinset (UnionObj I J)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (UnionObj I J)) (HFinset.univ (UnionObj I J)) (fun i => ⟨PUnit.unit, q2 (q5.run (q10.run
          (q18.run (q26.run i)))) ⊕ q7 (q10.run (q18.run (q26.run i)))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (q2 (q5.run (q10.run (q18.run (q26.run i)))) ⊕ q7 (q10.run (q18.run (q26.run i)))) (Fintype.ofFinite (q2 (q5.run (q10.run
          (q18.run (q26.run i)))) ⊕ q7 (q10.run (q18.run (q26.run i)))))) q35 q40 :); have q42 := (@Transfer.Prog.models_push q26.stage ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure (UnionObj I J))
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (UnionObj I J)) (HMeasure.count (HFinset.univ (UnionObj I J))) (fun i => ⟨PUnit.unit, q2 (q5.run (q10.run (q18.run (q26.run i)))) ⊕ q7
          (q10.run (q18.run (q26.run i)))⟩) (fun (i : ShelfModel.Sample) => @FMeasure.count (q2 (q5.run (q10.run (q18.run (q26.run i)))) ⊕ q7 (q10.run (q18.run (q26.run i)))) (@Finset.univ (q2 (q5.run (q10.run (q18.run (q26.run i)))) ⊕ q7
          (q10.run (q18.run (q26.run i)))) (Fintype.ofFinite (q2 (q5.run (q10.run (q18.run (q26.run i)))) ⊕ q7 (q10.run (q18.run (q26.run i))))))) q35 (Transfer.Prog.rep_read _ _ _ _ _ q36 _ q41) :); have q56 := (fun (q43 : Obj.El
          (UnionObj I J)) (q44 : Reidx q26.stage) (q45 : (i : ShelfModel.Sample) → q2 (q5.run (q10.run (q18.run (q26.run (q44.run i))))) ⊕ q7 (q10.run (q18.run (q26.run (q44.run i))))) (q46 : Rep q44.stage q43 q45) => have q47 := (Rep.reidx
          (Rep.reidx (Rep.reidx (Rep.reidx q8 q10) q18) q26) q44 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q10.run (q18.run (q26.run (q44.run i))))))
          (@Transfer.Prog.models_empty q44.stage) (@Rep.reidx _ _ _ I _ q31 q44) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q7 (q10.run (q18.run (q26.run
          (q44.run i))))) q48 q47 :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ⊕ ρ.2) _ _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (UnionObj I J) _ (fun i => q2 (q5.run
          (q10.run (q18.run (q26.run (q44.run i))))) ⊕ q7 (q10.run (q18.run (q26.run (q44.run i))))) (@Transfer.Prog.models_empty q44.stage) q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
          (fixed ℝ) _ (fun i => ℝ) q51 (@Transfer.tr_std q44.stage Type ℝ) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (UnionObj I J) (fixed ℝ)) _ a _ (fun i => q27 (q44.run i)) q52
          (@Rep.reidx _ _ _ a q27 q28 q44) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (UnionObj I J) _ q43 _ q45 q53 q46 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (UnionObj I J)
          (fixed ℝ) a q43) _ q54 :) :); have q57 := (opackOn_rep (UnionObj I J) _ (ieval a) _ _ _ q34 (@Transfer.tr_std q26.stage Type ℝ) q56 (HFinset.pred (HMeasure.supp (HMeasure.count (HFinset.univ (UnionObj I J))))) :);
          have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr (UnionObj I J) (fixed ℝ)) _ (opackOn (HFinset.pred (HMeasure.supp (HMeasure.count (HFinset.univ (UnionObj I J))))) (ieval a)) _ (fun i x => q27 i x) q42 q57 :);
          have q62 := (fun (q61 : ShelfModel.Sample) => q6 (q10.run (q18.run (q26.run q61))) :); have q63 := (@Transfer.Prog.models_assumeProof q26.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) fi (fun i => ⟨PUnit.unit, q2 (q5.run (q10.run (q18.run (q26.run i))))⟩) q62 q32 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _
          (@HFinset.univ._proof_2 _ fi) _ q63 :); have q65 := (@Transfer.Prog.models_push q26.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty I) (HFinset.univ I) (fun i => ⟨PUnit.unit, q2 (q5.run (q10.run (q18.run (q26.run i))))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (q2 (q5.run (q10.run (q18.run (q26.run i)))))
          (Fintype.ofFinite (q2 (q5.run (q10.run (q18.run (q26.run i))))))) q32 q64 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.count._proof_1 I (HFinset.univ I)) _ q65 :); have q67 := (@Transfer.Prog.models_push q26.stage
          ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (HMeasure.count (HFinset.univ I)) (fun i => ⟨PUnit.unit, q2 (q5.run
          (q10.run (q18.run (q26.run i))))⟩) (fun (i : ShelfModel.Sample) => @FMeasure.count (q2 (q5.run (q10.run (q18.run (q26.run i))))) (@Finset.univ (q2 (q5.run (q10.run (q18.run (q26.run i))))) (Fintype.ofFinite (q2 (q5.run (q10.run
          (q18.run (q26.run i)))))))) q32 q66 :); have q102 := (fun (q68 : Obj.El I) (q69 : Reidx q26.stage) (q70 : (i : ShelfModel.Sample) → q2 (q5.run (q10.run (q18.run (q26.run (q69.run i)))))) (q71 : Rep q69.stage q68 q70) =>
          have q72 := (@ieval._proof_1 (UnionObj I J) (fixed ℝ) a (left q68) :); have q73 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q8 q10) q18) q26) q69 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q10.run (q18.run (q26.run (q69.run i)))))) (@Transfer.Prog.models_empty q69.stage) (@Rep.reidx _ _ _ I _ q31 q69) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ J _ (fun i => q7 (q10.run (q18.run (q26.run (q69.run i))))) q74 q73 :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ⊕ ρ.2) _ _ q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) (GermKit.U.standard Type) _ (UnionObj I J) _ (fun i => q2 (q5.run (q10.run (q18.run (q26.run (q69.run i))))) ⊕ q7 (q10.run (q18.run (q26.run (q69.run i))))) (@Transfer.Prog.models_empty q69.stage) q76 :);
          have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q77 (@Transfer.tr_std q69.stage Type ℝ) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr
          (UnionObj I J) (fixed ℝ)) _ a _ (fun i => q27 (q69.run i)) q78 (@Rep.reidx _ _ _ a q27 q28 q69) :); have q98 := (fun (q80 : ShelfModel.Stage) => have q96 := (fun (q81 : ShelfModel.Sample → Type) (q82 : Rep q80 I q81) =>
          have q95 := (fun (q83 : Reidx q80) (q84 : (i : ShelfModel.Sample) → q81 (q83.run i)) (q85 : Rep q83.stage q68 q84) => have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q81
          (q83.run i)) (@Transfer.Prog.models_empty q83.stage) (Rep.reidx q82 q83) :); have q93 := (fun (q86 : ShelfModel.Sample → Type) (q87 : Rep q83.stage J q86) => have q89 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ J _ q86 q88 q87 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q68 _ q84 q89 q85 :); have q91 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ⊕ ρ.2) _ _ q89 :);
          have q92 := (@Transfer.Prog.fits q83.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.1.2 ⊕ ρ.1.2) (fun ρ => Sum.inl ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) I
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) J) q68) (UnionObj I J) (fun i =>
          ⟨⟨⟨PUnit.unit, q81 (q83.run i)⟩, q86 i⟩, q84 i⟩) q90 q91 :); (Transfer.doneBase q83.stage _ q92 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q83.stage (Type 1) Type) q93 :) :);
          (Transfer.discharge _ _ _ _ _ q82 q95 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q80 (Type 1) Type) q96 :) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q68 _ q70 q75 q71 :);
          have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q98) _ q99 :); have q101 := (@Transfer.Prog.models_push q69.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (UnionObj I J)
          (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (UnionObj I J) (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (UnionObj I J)) (fixed ℝ)) a) (left q68) (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q10.run (q18.run (q26.run (q69.run i))))) ⊕ q7 (q10.run
          (q18.run (q26.run (q69.run i))))⟩, ℝ⟩, q27 (q69.run i)⟩) (fun i => Sum.inl (q70 i)) q79 q100 :); (Transfer.Prog.rep_read _ _ _ _ _ q72 _ q101 :) :); have q103 := (opackOn_rep _ _ (fun i => ieval a (left i)) _ _ (fun i i_1 => q27 i
          (Sum.inl i_1)) q31 (@Transfer.tr_std q26.stage Type ℝ) q102 (HFinset.pred (HMeasure.supp (HMeasure.count (HFinset.univ I)))) :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr I (fixed ℝ)) _ (opackOn
          (HFinset.pred (HMeasure.supp (HMeasure.count (HFinset.univ I)))) fun i => ieval a (left i)) _ (fun i i_1 => q27 i (Sum.inl i_1)) q67 q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hsum fun i =>
          ieval a (left i)) _ (fun (i : ShelfModel.Sample) => @FMeasure.eval (q2 (q5.run (q10.run (q18.run (q26.run i))))) (@FMeasure.count (q2 (q5.run (q10.run (q18.run (q26.run i))))) (@Finset.univ (q2 (q5.run (q10.run (q18.run
          (q26.run i))))) (Fintype.ofFinite (q2 (q5.run (q10.run (q18.run (q26.run i)))))))) (fun i_1 => q27 i (Sum.inl i_1))) (@Transfer.Prog.models_empty q26.stage) (Transfer.Prog.rep_read _ _ _ _ _ q60 _ q104) :);
          have q107 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q7 (q10.run (q18.run (q26.run i)))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx (Rep.reidx q8 q10) q18) q26) :);
          have q109 := (fun (q108 : ShelfModel.Sample) => q11 (q18.run (q26.run q108)) :); have q110 := (@Transfer.Prog.models_assumeProof q26.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) (GermKit.U.standard Type) Transfer.Prog.empty J) fj (fun i => ⟨PUnit.unit, q7 (q10.run (q18.run (q26.run i)))⟩) q109 q107 :); have q111 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ fj) _ q110 :);
          have q112 := (@Transfer.Prog.models_push q26.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) (HFinset.univ J)
          (fun i => ⟨PUnit.unit, q7 (q10.run (q18.run (q26.run i)))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (q7 (q10.run (q18.run (q26.run i)))) (Fintype.ofFinite (q7 (q10.run (q18.run (q26.run i)))))) q107 q111 :);
          have q113 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.count._proof_1 J (HFinset.univ J)) _ q112 :); have q114 := (@Transfer.Prog.models_push q26.stage ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure J)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) (HMeasure.count (HFinset.univ J)) (fun i => ⟨PUnit.unit, q7 (q10.run (q18.run (q26.run i)))⟩) (fun (i : ShelfModel.Sample) =>
          @FMeasure.count (q7 (q10.run (q18.run (q26.run i)))) (@Finset.univ (q7 (q10.run (q18.run (q26.run i)))) (Fintype.ofFinite (q7 (q10.run (q18.run (q26.run i))))))) q107 q113 :); have q149 := (fun (q115 : Obj.El J)
          (q116 : Reidx q26.stage) (q117 : (i : ShelfModel.Sample) → q7 (q10.run (q18.run (q26.run (q116.run i))))) (q118 : Rep q116.stage q115 q117) => have q119 := (@ieval._proof_1 (UnionObj I J) (fixed ℝ) a (right q115) :);
          have q120 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q8 q10) q18) q26) q116 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q10.run (q18.run (q26.run
          (q116.run i)))))) (@Transfer.Prog.models_empty q116.stage) (@Rep.reidx _ _ _ I _ q31 q116) :); have q122 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q7 (q10.run (q18.run (q26.run
          (q116.run i))))) q121 q120 :); have q123 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ⊕ ρ.2) _ _ q122 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (UnionObj I J) _ (fun i => q2
          (q5.run (q10.run (q18.run (q26.run (q116.run i))))) ⊕ q7 (q10.run (q18.run (q26.run (q116.run i))))) (@Transfer.Prog.models_empty q116.stage) q123 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q124 (@Transfer.tr_std q116.stage Type ℝ) :); have q126 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (UnionObj I J) (fixed ℝ)) _ a _ (fun i => q27
          (q116.run i)) q125 (@Rep.reidx _ _ _ a q27 q28 q116) :); have q145 := (fun (q127 : ShelfModel.Stage) => have q143 := (fun (q128 : ShelfModel.Sample → Type) (q129 : Rep q127 J q128) => have q142 := (fun (q130 : Reidx q127)
          (q131 : (i : ShelfModel.Sample) → q128 (q130.run i)) (q132 : Rep q130.stage q115 q131) => have q140 := (fun (q133 : ShelfModel.Sample → Type) (q134 : Rep q130.stage I q133) => have q135 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) (GermKit.U.standard Type) _ I _ q133 (@Transfer.Prog.models_empty q130.stage) q134 :); have q136 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q128 (q130.run i)) q135
          (Rep.reidx q129 q130) :); have q137 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) J _ q115 _ q131 q136 q132 :); have q138 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ⊕ ρ.2) _ _ q136 :);
          have q139 := (@Transfer.Prog.fits q130.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.2) (fun ρ => ρ.1.1.2 ⊕ ρ.1.2) (fun ρ => Sum.inr ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2) J
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) J) q115) (UnionObj I J) (fun i =>
          ⟨⟨⟨PUnit.unit, q133 i⟩, q128 (q130.run i)⟩, q131 i⟩) q137 q138 :); (Transfer.doneBase q130.stage _ q139 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q130.stage (Type 1) Type) q140 :) :);
          (Transfer.discharge _ _ _ _ _ q129 q142 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q127 (Type 1) Type) q143 :) :); have q146 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) J _ q115 _ q117 q122 q118 :);
          have q147 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q145) _ q146 :); have q148 := (@Transfer.Prog.models_push q116.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2)
          (UnionObj I J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (UnionObj I J) (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (UnionObj I J)) (fixed ℝ)) a) (right q115) (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q10.run (q18.run (q26.run (q116.run i))))) ⊕ q7 (q10.run
          (q18.run (q26.run (q116.run i))))⟩, ℝ⟩, q27 (q116.run i)⟩) (fun i => Sum.inr (q117 i)) q126 q147 :); (Transfer.Prog.rep_read _ _ _ _ _ q119 _ q148 :) :); have q150 := (opackOn_rep _ _ (fun j => ieval a (right j)) _ _ (fun i j =>
          q27 i (Sum.inr j)) (Rep.reidx (Rep.reidx (Rep.reidx q8 q10) q18) q26) (@Transfer.tr_std q26.stage Type ℝ) q149 (HFinset.pred (HMeasure.supp (HMeasure.count (HFinset.univ J)))) :); have q151 := (Transfer.Prog.models_push _
          (fun ρ => ρ.1.2 → ℝ) (Arr J (fixed ℝ)) _ (opackOn (HFinset.pred (HMeasure.supp (HMeasure.count (HFinset.univ J)))) fun j => ieval a (right j)) _ (fun i j => q27 i (Sum.inr j)) q114 q150 :);
          have q152 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hsum fun j => ieval a (right j)) _ (fun (i : ShelfModel.Sample) => @FMeasure.eval (q7 (q10.run (q18.run (q26.run i)))) (@FMeasure.count (q7 (q10.run (q18.run
          (q26.run i)))) (@Finset.univ (q7 (q10.run (q18.run (q26.run i)))) (Fintype.ofFinite (q7 (q10.run (q18.run (q26.run i))))))) (fun j => q27 i (Sum.inr j))) q105 (Transfer.Prog.rep_read _ _ _ _ _ q106 _ q151) :);
          have q153 := (Transfer.tr_eq _ _ (hsum (ieval a)) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q30 _ q58) (Transfer.Prog.rep_read _ _ _ _ _ q59 _ q152) :); have q156 := (fun (q154 : ShelfModel.Sample) => q0 (q6 (q10.run (q18.run
          (q26.run q154)))) (q11 (q18.run (q26.run q154))) (q19 (q26.run q154)) (q27 q154) :); (Transfer.doneBase q26.stage _ (Transfer.finish _ _ q153 q156) :) :); (Transfer.discharge _ _ (Arr (UnionObj I J) (fixed ℝ)) _ _ q25 q158 :) :);
          (Transfer.dischargeProof _ _ _ (id (@instHFinite _ _ fi fj)) _ q17 q160 :) :); (Transfer.dischargeProof _ _ _ fj _ q9 q162 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage (Type 1) Type) q163 :) :);
          (Transfer.dischargeProof _ _ _ fi _ q4 q165 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q166 :)
        exact Transfer.doneClose _ _ q168); rename_i qc1 qc0; clear I J sum qc1 qc0 f hf fi fj a ha; intro I fi J fj capture a)
    let := Fintype.ofFinite I
    let := Fintype.ofFinite J
    simp only [FMeasure.eval_count]
    convert Fintype.sum_sum_type a using 2
    exact Finset.ext fun _ => by simp
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := UnionObj I J
   have q3 := @instSmall _ _ _ qi1 qi2
   let q4 := Scale.sum fun i => f (left i)
   let q5 := Scale.sum fun j => f (right j)
   let q6 := q4 + q5
   let q25 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) J
   have q34 := instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
   have q39 := fun (q7 : Probe) => have q37 := (fun (q8 : Probe) (q9 : Obj.El (Arr q8.obj q7.obj)) (q10 : Obj.El q8.obj → Obj.El J) (q11 : Plot q10) => have q33 := (fun (q12 : Obj.El q8.obj) => have q32 := (fun (q13 : ShelfModel.Stage) =>
     have q30 := (fun (q14 : ShelfModel.Sample → Type) (q15 : Rep q13 J q14) => have q29 := (fun (q16 : Reidx q13) (q17 : (i : ShelfModel.Sample) → q14 (q16.run i)) (q18 : Rep q16.stage (q10 q12) q17) => have q27 := (fun
     (q19 : ShelfModel.Sample → Type) (q20 : Rep q16.stage I q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q19 (@Transfer.Prog.models_empty q16.stage) q20 :);
     have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q14 (q16.run i)) q21 (Rep.reidx q15 q16) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) J _ (q10 q12) _ q17 q22 q18 :);
     have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ⊕ ρ.2) _ _ q22 :); have q26 := (@Transfer.Prog.fits q16.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.2) (fun ρ => ρ.1.1.2 ⊕ ρ.1.2) (fun ρ => Sum.inr ρ.2)
     (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2) J q25 (q10 q12)) q2 (fun i => ⟨⟨⟨PUnit.unit, q19 i⟩, q14 (q16.run i)⟩, q17 i⟩) q23 q24 :); (Transfer.doneBase q16.stage _ q26 :) :);
     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16.stage (Type 1) Type) q27 :) :); (Transfer.discharge _ _ _ _ _ q15 q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 (Type 1) Type) q30 :) :);
     (Transfer.doneClose _ _ q32 :) :); have q35 := (Transfer.Prog.plot_push _ (fun ρ => ρ.2) (@legal_auto _ _ _ q34 q25 q8) q11 :); (@Plot.app _ _ _ _ _ _ _ _ (@legal_ieval_const q2 (fixed ℝ) a q8) (fun i => right (q10 i))
     (@Transfer.Prog.plot_read _ _ _ _ _ _ q33 q35) :) :); (@plot_fun q7 (fun i => Obj.El J) (fun i x => Obj.El (fixed ℝ)) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn J) (fun i x => instLawElInternalSpaceDyn
                                                              (fixed ℝ)) (fun i j => ieval a (right j)) q37 :)
   have q41 := @Scale.sum_approx _ _ qi2 _ fj _ q39 (fun (q40 : Obj.El J) => ha (right q40))
   have q42 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q43 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q42 }
   let q44 := Tropic.Step.one q43
   let q45 := hsum fun j => ieval a (right j)
   let q46 := q45 - Scale.R.val q5
   have q47 := @Iff.mp _ (¬Tropic.Cmp q43 (Scale.v G) q44 q46) (@Iff.refl _) q41
   let q49 := Tropic.Step.two q43
   let q50 := Scale.R.val (Scale.sum f)
   let q51 := Scale.R.val q4 + Scale.R.val q5
   let q52 := Tropic.Op.sub q43 q50 q51
   let q53 := hsum fun i => ieval a (left i)
   let q54 := q53 + q45
   have q55 := @instHFinite _ _ fi fj
   let q56 := Tropic.Op.sub q43 (hsum (ieval a)) q54
   let q57 := hsum (ieval a) - q50
   let q58 := q53 - Scale.R.val q4
   let q59 : (Tropic.Basis q43) := { base := 27, env := Tropic.fork q43 6 (Tropic.fork q43 2 (Tropic.fork q43 0 (fun h => q46) (Tropic.fork q43 1 (fun h => q44) fun h => q52)) (Tropic.fork q43 4 (Tropic.fork q43 3 (fun h => Scale.R.val q4)
                                       fun h => Scale.R.val q5) (Tropic.fork q43 5 (fun h => q51) fun h => q50))) (Tropic.fork q43 9 (Tropic.fork q43 7 (fun h => q53) (Tropic.fork q43 8 (fun h => q45) fun h => q54)) (Tropic.fork q43 11
     (Tropic.fork q43 10 (fun h => q56) fun h => hsum (ieval a)) (Tropic.fork q43 12 (fun h => q57) fun h => q58))) }
   have q60 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q43 q59 2 q52 27 rfl rfl) _ _ (Tropic.spot_intro q43 q59 5 q51 27 rfl rfl) _ _ (Tropic.spot_intro q43 q59 6 q50 27 rfl rfl) (Tropic.Op.subRow q43 q50 q51)
   have q61 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q43 q59 7 q53 27 rfl rfl) _ _ (Tropic.spot_intro q43 q59 8 q45 27 rfl rfl) _ _ (Tropic.spot_intro q43 q59 9 q54 27 rfl rfl) (@Eq.refl (Hy ℝ) q54)
   have q62 := Tropic.Lin.rzNeg q43 q59 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9)))) q61
   have q63 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q43 _ _ _ (@Tropic.spot_intro q43 _ 3 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q43 _ 4 _ 27 rfl rfl) q51 _ (@Tropic.spot_intro q43 _ 5 q51 27 rfl rfl) rfl) _
     (Tropic.Lin.rzPlus _ _ _ q60 _ q62)
   have q64 := Tropic.spot_intro q43 q59 11 (hsum (ieval a)) 27 rfl rfl
   have q65 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q43 q59 12 q57 27 rfl rfl) _ _ (Tropic.spot_intro q43 q59 6 q50 27 rfl rfl) _ _ q64 (Tropic.Op.subRow q43 (hsum (ieval a)) q50)
   have q66 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q43 q59 _ (@Tropic.Lin.radd q43 q59 q56 _ (@Tropic.spot_intro q43 q59 10 q56 27 rfl rfl) q54 _ (Tropic.spot_intro q43 q59 9 q54 27 rfl rfl) _ _
     (@Tropic.spot_intro q43 q59 11 _ 27 rfl rfl) (@Tropic.Op.subRow q43 _ q54))) _ q65
   have q67 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q43 q59 _ (@Tropic.Lin.radd q43 q59 q58 _ (@Tropic.spot_intro q43 q59 13 q58 27 rfl rfl) _ _ (@Tropic.spot_intro q43 q59 3 _ 27 rfl rfl) q53 _
     (Tropic.spot_intro q43 q59 7 q53 27 rfl rfl) (@Tropic.Op.subRow q43 q53 _))) _ (@Tropic.Lin.rzNeg q43 q59 _ (@Tropic.Lin.radd q43 q59 q46 _ (@Tropic.spot_intro q43 q59 0 q46 27 rfl rfl) _ _
     (@Tropic.spot_intro q43 q59 4 _ 27 rfl rfl) q45 _ (Tropic.spot_intro q43 q59 8 q45 27 rfl rfl) (@Tropic.Op.subRow q43 q45 _)))
   have q68 := Tropic.Lin.rzPlus _ _ _ q63 _ (Tropic.Lin.rzPlus _ _ _ q66 _ q67)
   have q69 := @Iff.mp _ (Tropic.Good q43 false false q56) (Tropic.Op.eqSub q43 (hsum (ieval a)) q54) e
   have q70 := Tropic.Lin.ofGood _ _ _ q52 _ _ _ (Tropic.spot_intro q43 q59 10 q56 27 rfl rfl) q69
   have q71 := Tropic.Lin.plus q43 q59 false q52 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 6)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))))))
     (Tropic.Lin.ofZero _ _ false q52 _ q68) (Tropic.Pack.spot (Nat.pow 27 10)) q70
   have q74 := fun (q73 : Probe) => @legal_ieval_const q2 (fixed ℝ) a q73
   have q75 := @Iff.mp _ (¬Tropic.Cmp q43 (Scale.v G) q44 q57) (@Iff.refl _) (@Scale.sum_approx _ _ q3 _ q55 _ q74 ha)
   let q81 := Scale.R.val q6
   have q88 := Tropic.checked q43 q59 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))))) 27 rfl rfl
   have q123 := fun (q93 : Probe) => have q121 := (fun (q94 : Probe) (q95 : Obj.El (Arr q94.obj q93.obj)) (q96 : Obj.El q94.obj → Obj.El I) (q97 : Plot q96) => have q118 := (fun (q98 : Obj.El q94.obj) => have q117 := (fun
     (q99 : ShelfModel.Stage) => have q115 := (fun (q100 : ShelfModel.Sample → Type) (q101 : Rep q99 I q100) => have q114 := (fun (q102 : Reidx q99) (q103 : (i : ShelfModel.Sample) → q100 (q102.run i)) (q104 : Rep q102.stage
     (q96 q98) q103) => have q107 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q100 (q102.run i)) (@Transfer.Prog.models_empty q102.stage) (Rep.reidx q101 q102) :); have q112 := (fun
     (q105 : ShelfModel.Sample → Type) (q106 : Rep q102.stage J q105) => have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ q105 q107 q106 :); have q109 := (Transfer.Prog.models_push _ (fun ρ =>
     ρ.1.2) I _ (q96 q98) _ q103 q108 q104 :); have q110 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ⊕ ρ.2) _ _ q108 :); have q111 := (@Transfer.Prog.fits q102.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ =>
     ρ.1.1.2 ⊕ ρ.1.2) (fun ρ => Sum.inl ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) I q25 (q96 q98)) q2 (fun i => ⟨⟨⟨PUnit.unit, q100 (q102.run i)⟩, q105 i⟩, q103 i⟩) q109 q110 :);
     (Transfer.doneBase q102.stage _ q111 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q102.stage (Type 1) Type) q112 :) :); (Transfer.discharge _ _ _ _ _ q101 q114 :) :); (Transfer.dischargeFixed _ _ _ _ _
     (@Transfer.tr_std q99 (Type 1) Type) q115 :) :); (Transfer.doneClose _ _ q117 :) :); have q119 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q34 q25 q94) q97 :); (@Plot.app _ _ _ _ _ _ _ _ (@legal_ieval_const q2
     (fixed ℝ) a q94) (fun i => left (q96 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q118 q119) :) :);
     (@plot_fun q93 (fun i => Obj.El I) (fun i x => Obj.El (fixed ℝ)) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawElInternalSpaceDyn (fixed ℝ)) (fun i i_1 => ieval a (left i_1)) q121 :)
   have q125 := @Scale.sum_approx _ _ qi1 _ fi _ q123 (fun (q124 : Obj.El I) => ha (left q124))
   have q126 := @Iff.mp _ (¬Tropic.Cmp q43 (Scale.v G) q44 q58) (@Iff.refl _) q125
   have q137 := fun (q1 : ¬Scale.sum f = q6) => have q78 := (fun (q76 : Tropic.Good q43 false false q52) => q1 (@Iff.mpr _ _ (@RTrop.eq G _ q6) (@Iff.mpr _ _ (@Tropic.Op.eqSub q43 q50 q51) q76)) :); have q82 := (fun (q80 : q50 = q81) => q1
     (@Iff.mpr _ _ (@RTrop.eq G _ q6) q80) :); have q83 := (Tropic.Op.impApp _ _ (@Scale.R.gap G (Scale.sum f) q6) (Iff.mpr (@Iff.refl _) q82) :); have q85 := (fun (q79 : ¬Tropic.Cmp q43 (Scale.v G) q44 q52) => @Iff.mp _ (¬¬Grow
     (Scale.v G) 1 (q50 - q81)) (@Iff.refl _) q83 (@Iff.mpr _ _ (@Iff.refl _) q79) :); have q86 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q43 q59 1 q44 27 rfl rfl) _ _ (Tropic.spot_intro q43 q59 2 q52 27 rfl rfl)
     (Classical.byContradiction q85) (Tropic.Step.cmp_z _ _ _ _ q47) (Tropic.Mag.rootMark q43 (Scale.v G)) :); have q90 := (fun (q72 : Tropic.Cmp q43 q49 q52 q57) => have q87 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q43 q59 2 q52 27 rfl rfl) _ _ (Tropic.spot_intro q43 q59 12 q57 27 rfl rfl) q72 q78 (Tropic.Mag.twoMark q43 (Scale.v G)) :); have q89 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q43 q59 12 q57 27 rfl rfl) _ _ (Tropic.spot_intro q43 q59 1 q44 27 rfl rfl) q75 (Tropic.Step.cmp_link _ _ _ _ q72 q78) _ (Tropic.Mag.plus _ _ _ _ q86 _ q87) q88 :); (Tropic.Mag.finish _ _ q89 :) :);
     have q91 := (Tropic.Lin.ofSmall q43 q59 false q52 true q57 (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.spot_intro q43 q59 12 q57 27 rfl rfl) q90 :); have q128 := (fun (q92 : Tropic.Cmp q43 q49 q52 q58) =>
     have q127 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q43 q59 13 q58 27 rfl rfl) _ _ (Tropic.spot_intro q43 q59 1 q44 27 rfl rfl) q126 (Tropic.Step.cmp_link _ _ _ _ q92 q78) _ (@Tropic.Mag.plus q43 q59 _ _ q86 _
     (@Tropic.Mag.weak q43 q59 _ q49 q52 _ (Tropic.spot_intro q43 q59 2 q52 27 rfl rfl) q58 _ (Tropic.spot_intro q43 q59 13 q58 27 rfl rfl) q92 q78 (Tropic.Mag.twoMark q43 (Scale.v G)))) (@Tropic.checked q43 q59 _ 27 rfl rfl) :);
     (Tropic.Mag.finish _ _ q127 :) :); have q129 := (Tropic.Lin.ofSmall q43 q59 false q52 false q58 (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.spot_intro q43 q59 13 q58 27 rfl rfl) q128 :); have q134 := (fun
     (q48 : ¬Tropic.Cmp q43 q49 q52 q46) => have q130 := (Tropic.Lin.ofSmall q43 q59 false q52 false q46 (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.spot_intro q43 q59 0 q46 27 rfl rfl) q48 :); have q131 := (Tropic.Lin.plus q43 q59 false q52
     (Tropic.Pack.spot (Nat.pow 27 13)) q129 (Tropic.Pack.spot (Nat.pow 27 0)) q130 :); have q132 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) q91 _ q131 :); (Tropic.Lin.finish q43 q59 false q52 false
     (Tropic.Pack.spot (Nat.pow 27 2)) (@Tropic.spot_intro q43 _ 2 q52 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3))
     (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13))
     (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 8)))))))) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot
     (Nat.pow 27 0))))) (Tropic.Lin.plus _ _ _ _ _ q71 _ q132) 0 (@Tropic.checked q43 q59 _ 27 rfl rfl) q78 :) :); have q135 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q134) q78 :);
     have q136 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 27 rfl rfl) q47 q135 _ (@Tropic.Mag.plus q43 q59 _ _ q86 _ (@Tropic.Mag.weak q43 q59 _ q49 q52 _
     (Tropic.spot_intro q43 q59 2 q52 27 rfl rfl) q46 _ (Tropic.spot_intro q43 q59 0 q46 27 rfl rfl) (Classical.byContradiction q134) q78 (Tropic.Mag.twoMark q43 (Scale.v G)))) (@Tropic.checked q43 q59 _ 27 rfl rfl) :);
     (Tropic.Mag.finish _ _ q136 :)
   exact Classical.byContradiction q137)

end UnionObj

/-- Repeat each index according to a count function. -/
def Reps (k : I ⟶ᵢ ℕˢ) : Obj := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ℕ)) (fun ρ => (i : (delta% (delta% ρ.1).2)) × Fin ((delta% ρ.2) i)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
  (delta% ρ.2) → ℕ) (Arr I (fixed ℕ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) k)

def Reps.index {k : I ⟶ᵢ ℕˢ} (p : Reps k) : I := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ℕ)) × (i : (delta% (delta% ρ.1).2)) × Fin ((delta% ρ.2) i)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2)) (fun ρ =>
  (delta% ρ.2).fst) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ℕ)) (fun ρ => (i : (delta% (delta% ρ.1).2)) × Fin ((delta% ρ.2) i)) (Reps k) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2) → ℕ)
  (Arr I (fixed ℕ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) k) p) I (by
                                                     (set_option backward.isDefEq.respectTransparency false in
                                                      have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                        (GermKit.U.standard Type) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i =>
                                                        ℕ) q4 (@Transfer.tr_std q1 Type ℕ) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q21 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2
                                                        (q7.run i) → ℕ) (q9 : Rep q7.stage k q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q7.run i))
                                                        (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℕ) (Arr I (fixed ℕ)) _ k _ q8 q10 q9 :);
                                                        have q12 := (Transfer.Prog.rep_readType _ (fun ρ => (i : ρ.1.2) × Fin (ρ.2 i)) _ _ q11 :); have q20 := (fun (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → (i_1 : q2 (q7.run
                                                        (q13.run i))) × Fin (q8 (q13.run i) i_1)) (q15 : Rep q13.stage p q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q7.run
                                                        (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q7) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℕ) (Arr I (fixed ℕ)) _ k _
                                                        (fun i => q8 (q13.run i)) q16 (Rep.reidx q9 q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => (i : ρ.1.2) × Fin (ρ.2 i)) (Reps k) _ p _ q14 q17 q15 :);
                                                        have q19 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.fst) _ I _ q18 (Rep.reidx (Rep.reidx q3 q7) q13) :); (Transfer.doneBase q13.stage _ q19 :) :);
                                                        (Transfer.discharge _ _ (Reps k) _ _ q12 q20 :) :); (Transfer.discharge _ _ (Arr I (fixed ℕ)) _ _ q6 q21 :) :);
                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q23 :)
                                                      exact Transfer.doneClose _ _ q25))

def repeatBy (k : I ⟶ᵢ ℕˢ) (a : I ⟶ᵢ J) : Reps k ⟶ᵢ J :=
  Transfer.Prog.read ((ρ : (_ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ℕ)) × Type) × ((delta% (delta% (delta% ρ.1).1).2) → (delta% ρ.2))) (fun ρ => (i : (delta% (delta% (delta% (delta% ρ.1).1).1).2)) × Fin
    ((delta% (delta% (delta% ρ.1).1).2) i) → (delta% (delta% ρ.1).2)) (fun ρ p => (delta% ρ.2) p.fst) (Transfer.Prog.push ((_ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ℕ)) × Type) (fun ρ =>
    (delta% (delta% (delta% ρ.1).1).2) → (delta% ρ.2)) (Arr I J) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ℕ)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
    (delta% ρ.2) → ℕ) (Arr I (fixed ℕ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) k) J) a) (Arr (Reps k) J) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q33 := fun (q1 : ShelfModel.Stage) => have q31 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q29 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 J q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ q4 q6 q5 :);
         have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q28 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → q4 (q9.run i)) (q11 : Rep q9.stage a q10) =>
         have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q12 (@Transfer.tr_std q9.stage Type ℕ) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q26 := (fun (q15 : Reidx q9.stage)
         (q16 : (i : ShelfModel.Sample) → q2 (q9.run (q15.run i)) → ℕ) (q17 : Rep q15.stage k q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q9.run (q15.run i)))
         (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q9) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℕ) (Arr I (fixed ℕ)) _ k _ q16 q18 q17 :); have q20 := (Transfer.Prog.models_push _ (fun ρ =>
         Type) (GermKit.U.standard Type) _ J _ (fun i => q4 (q9.run (q15.run i))) q19 (Rep.reidx (Rep.reidx q5 q9) q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.2) (Arr I J) _ a _ (fun i => q10 (q15.run i)) q20
         (Rep.reidx q11 q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Reps k) _ (fun i => (i_1 : q2 (q9.run (q15.run i))) × Fin (q16 i i_1)) (@Transfer.Prog.models_empty q15.stage)
         (@Transfer.Prog.rep_readType _ _ _ _ _ q19) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q4 (q9.run (q15.run i))) q22 (Rep.reidx (Rep.reidx q5 q9) q15) :);
         have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q25 := (@Transfer.Prog.fits q15.stage ((ρ : (_ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℕ)) × Type) × (ρ.1.1.2 → ρ.2)) (fun ρ => (i : ρ.1.1.1.2) × Fin
         (ρ.1.1.2 i) → ρ.1.2) (fun ρ p => ρ.2 p.fst) (Transfer.Prog.push ((_ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℕ)) × Type) (fun ρ => ρ.1.1.2 → ρ.2) (Arr I J) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℕ)) (fun ρ =>
         Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℕ) (Arr I (fixed ℕ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) k) J) a) (Arr
         (Reps k) J) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q9.run (q15.run i))⟩, q16 i⟩, q4 (q9.run (q15.run i))⟩, q10 (q15.run i)⟩) q21 q24 :); (Transfer.doneBase q15.stage _ q25 :) :); (Transfer.discharge _ _ (Arr I (fixed ℕ)) _ _ q14 q26 :) :);
         (Transfer.discharge _ _ (Arr I J) _ _ q8 q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q31 :)
       exact Transfer.doneClose _ _ q33))

@[simp] theorem repeatBy_apply (k : I ⟶ᵢ ℕˢ) (a : I ⟶ᵢ J) (p) :
    repeatBy k a p = a (Reps.index p) := by (suffices q0 : ∀ {J I : Type} (k : I → ℕ) (a : I → J) (p : (i : I) × Fin (k i)), (fun p => a p.fst) p = a p.fst from (by
                                                set_option backward.isDefEq.respectTransparency false in
                                                let q4 := GermKit.U.standard Type
                                                let q13 := Arr I (fixed ℕ)
                                                have q62 := fun (q31 : ShelfModel.Stage) => have q60 := (fun (q32 : ShelfModel.Sample → Type) (q33 : Rep q31 I q32) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q32
                                                  (@Transfer.Prog.models_empty q31) q33 :); have q58 := (fun (q34 : ShelfModel.Sample → Type) (q35 : Rep q31 J q34) => have q37 := (Transfer.Prog.models_push _ (fun ρ =>
                                                  Type) q4 _ J _ q34 q36 q35 :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q37 :); have q57 := (fun (q39 : Reidx q31) (q40 : (i : ShelfModel.Sample) → q32
                                                  (q39.run i) → q34 (q39.run i)) (q41 : Rep q39.stage a q40) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q32 (q39.run i))
                                                  (@Transfer.Prog.models_empty q39.stage) (Rep.reidx q33 q39) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q42
                                                  (@Transfer.tr_std q39.stage Type ℕ) :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q43 :); have q56 := (fun (q45 : Reidx q39.stage)
                                                  (q46 : (i : ShelfModel.Sample) → q32 (q39.run (q45.run i)) → ℕ) (q47 : Rep q45.stage k q46) => have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q32 (q39.run
                                                  (q45.run i))) (@Transfer.Prog.models_empty q45.stage) (Rep.reidx (Rep.reidx q33 q39) q45) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℕ) q13 _ k _ q46 q48 q47 :);
                                                  have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q34 (q39.run (q45.run i))) q49 (Rep.reidx (Rep.reidx q35 q39) q45) :); have q51 := (Transfer.Prog.models_push _
                                                  (fun ρ => ρ.1.1.2 → ρ.2) (Arr I J) _ a _ (fun i => q40 (q45.run i)) q50 (Rep.reidx q41 q45) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Reps k) _ (fun i => (i_1 : q32
                                                  (q39.run (q45.run i))) × Fin (q46 i i_1)) (@Transfer.Prog.models_empty q45.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q49) :); have q53 := (Transfer.Prog.models_push _ (fun ρ =>
                                                  Type) q4 _ J _ (fun i => q34 (q39.run (q45.run i))) q52 (Rep.reidx (Rep.reidx q35 q39) q45) :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q53 :);
                                                  have q55 := (@Transfer.Prog.fits q45.stage ((ρ : (_ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℕ)) × Type) × (ρ.1.1.2 → ρ.2)) (fun ρ => (i : ρ.1.1.1.2) × Fin (ρ.1.1.2 i) → ρ.1.2) (fun ρ p =>
                                                  ρ.2 p.fst) (Transfer.Prog.push ((_ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℕ)) × Type) (fun ρ => ρ.1.1.2 → ρ.2) (Arr I J) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℕ))
                                                  (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℕ) q13 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) k) J) a) (Arr (Reps k) J)
                                                  (fun i => ⟨⟨⟨⟨PUnit.unit, q32 (q39.run (q45.run i))⟩, q46 i⟩, q34 (q39.run (q45.run i))⟩, q40 (q45.run i)⟩) q51 q54 :); (Transfer.doneBase q45.stage _ q55 :) :);
                                                  (Transfer.discharge _ _ q13 _ _ q44 q56 :) :); (Transfer.discharge _ _ (Arr I J) _ _ q38 q57 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 (Type 1) Type) q58 :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 (Type 1) Type) q60 :)
                                                have q90 := fun (q67 : ShelfModel.Stage) => have q88 := (fun (q68 : ShelfModel.Sample → Type) (q69 : Rep q67 I q68) => have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q68
                                                  (@Transfer.Prog.models_empty q67) q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q70 (@Transfer.tr_std q67 Type ℕ) :);
                                                  have q72 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q71 :); have q87 := (fun (q73 : Reidx q67) (q74 : (i : ShelfModel.Sample) → q68 (q73.run i) → ℕ)
                                                  (q75 : Rep q73.stage k q74) => have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q68 (q73.run i)) (@Transfer.Prog.models_empty q73.stage) (Rep.reidx q69 q73) :);
                                                  have q77 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℕ) q13 _ k _ q74 q76 q75 :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => (i : ρ.1.2) × Fin (ρ.2 i)) _ _ q77 :);
                                                  have q86 := (fun (q79 : Reidx q73.stage) (q80 : (i : ShelfModel.Sample) → (i_1 : q68 (q73.run (q79.run i))) × Fin (q74 (q79.run i) i_1)) (q81 : Rep q79.stage p q80) =>
                                                  have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q68 (q73.run (q79.run i))) (@Transfer.Prog.models_empty q79.stage) (Rep.reidx (Rep.reidx q69 q73) q79) :);
                                                  have q83 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℕ) q13 _ k _ (fun i => q74 (q79.run i)) q82 (Rep.reidx q75 q79) :); have q84 := (Transfer.Prog.models_push _ (fun ρ =>
                                                  (i : ρ.1.2) × Fin (ρ.2 i)) (Reps k) _ p _ q80 q83 q81 :); have q85 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.fst) _ I _ q84 (Rep.reidx (Rep.reidx q69 q73) q79) :);
                                                  (Transfer.doneBase q79.stage _ q85 :) :); (Transfer.discharge _ _ (Reps k) _ _ q78 q86 :) :); (Transfer.discharge _ _ q13 _ _ q72 q87 :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q67 (Type 1) Type) q88 :)
                                                have q108 := fun (q1 : ShelfModel.Stage) => have q106 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 J q2) => have q104 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 I q5) =>
                                                  have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i =>
                                                  ℕ) q7 (@Transfer.tr_std q1 Type ℕ) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q103 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → q5
                                                  (q10.run i) → ℕ) (q12 : Rep q10.stage k q11) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q10.run i)) (@Transfer.Prog.models_empty q10.stage)
                                                  (Rep.reidx q6 q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q2 (q10.run i)) q14 (Rep.reidx q3 q10) :); have q16 := (Transfer.Prog.rep_readType _
                                                  (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q102 := (fun (q17 : Reidx q10.stage) (q18 : (i : ShelfModel.Sample) → q5 (q10.run (q17.run i)) → q2 (q10.run (q17.run i)))
                                                  (q19 : Rep q17.stage a q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q10.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx
                                                  (Rep.reidx q6 q10) q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℕ) q13 _ k _ (fun i => q11 (q17.run i)) q20 (Rep.reidx q12 q17) :);
                                                  have q22 := (Transfer.Prog.rep_readType _ (fun ρ => (i : ρ.1.2) × Fin (ρ.2 i)) _ _ q21 :); have q101 := (fun (q23 : Reidx q17.stage) (q24 : (i : ShelfModel.Sample) → (i_1 : q5 (q10.run
                                                  (q17.run (q23.run i)))) × Fin (q11 (q17.run (q23.run i)) i_1)) (q25 : Rep q23.stage p q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q10.run (q17.run
                                                  (q23.run i)))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q10) q17) q23) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℕ) q13 _ k _ (fun i =>
                                                  q11 (q17.run (q23.run i))) q26 (Rep.reidx (Rep.reidx q12 q17) q23) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => (i : ρ.1.2) × Fin (ρ.2 i)) _ _ q27 :);
                                                  have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Reps k) _ (fun i => (i_1 : q5 (q10.run (q17.run (q23.run i)))) × Fin (q11 (q17.run (q23.run i)) i_1))
                                                  (@Transfer.Prog.models_empty q23.stage) q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q2 (q10.run (q17.run (q23.run i)))) q29 (Rep.reidx (Rep.reidx
                                                  (Rep.reidx q3 q10) q17) q23) :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q62) _ (@Transfer.Prog.models_push _ _ _ _ _ a _ _
                                                  (@Transfer.Prog.models_push _ _ _ q4 _ J _ _ q27 (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q17) q23)) (@Rep.reidx _ _ _ a q18 q19 q23)) :); have q64 := (@Transfer.Prog.models_push q23.stage
                                                  ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (Reps k) J) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                  Type) q4 Transfer.Prog.empty (Reps k)) J) (repeatBy k a) (fun i => ⟨⟨PUnit.unit, (i_1 : q5 (q10.run (q17.run (q23.run i)))) × Fin (q11 (q17.run (q23.run i)) i_1)⟩, q2 (q10.run (q17.run
                                                  (q23.run i)))⟩) (fun i p => q18 (q23.run i) p.fst) q30 q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Reps k) _ p _ q24 q64 q25 :);
                                                  have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Reps k) J (repeatBy k a) p) _ q65 :); have q91 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q90) _
                                                  (@Transfer.Prog.models_push _ _ _ _ _ p _ q24 q27 q25) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q2 (q10.run (q17.run (q23.run i)))) q26 (Rep.reidx
                                                  (Rep.reidx (Rep.reidx q3 q10) q17) q23) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I J) _ a _ (fun i => q18 (q23.run i)) q92 (Rep.reidx q19 q23) :);
                                                  have q94 := (@Transfer.Prog.models_push q23.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type)
                                                  (fun ρ => ρ.1.2 → ρ.2) (Arr I J) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) J) a) (Reps.index p)
                                                  (fun i => ⟨⟨⟨PUnit.unit, q5 (q10.run (q17.run (q23.run i)))⟩, q2 (q10.run (q17.run (q23.run i)))⟩, q18 (q23.run i)⟩) (fun i => (q24 i).fst) q93 q91 :);
                                                  have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I J a (Reps.index p)) _ q94 :); have q96 := (Transfer.tr_eq _ _ (ieval (repeatBy k a) p) (ieval a
                                                  (Reps.index p)) _ _ q66 q95 :); have q99 := (fun (q97 : ShelfModel.Sample) => @q0 (q2 (q10.run (q17.run (q23.run q97)))) (q5 (q10.run (q17.run (q23.run q97)))) (q11 (q17.run (q23.run q97)))
                                                  (q18 (q23.run q97)) (q24 q97) :); (Transfer.doneBase q23.stage _ (Transfer.finish _ _ q96 q99) :) :); (Transfer.discharge _ _ (Reps k) _ _ q22 q101 :) :); (Transfer.discharge _ _
                                                  (Arr I J) _ _ q16 q102 :) :); (Transfer.discharge _ _ q13 _ _ q9 q103 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q104 :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q106 :)
                                                exact Transfer.doneClose _ _ q108); clear I J repeatBy_apply k a p; intro J I k a p); rfl

instance [fi : HFinite I] (k : I ⟶ᵢ ℕˢ) : HFinite (Reps k) := by
  (suffices q0 : ∀ {I : Type} [fi : Finite I] (k : I → ℕ), Finite ((i : I) × Fin (k i)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q23 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q7
        (@Transfer.tr_std q5.stage Type ℕ) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q21 := (fun (q10 : Reidx q5.stage) (q11 : (i : ShelfModel.Sample) → q2 (q5.run (q10.run i)) → ℕ)
        (q12 : Rep q10.stage k q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q5) q10) :);
        have q14 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℕ) (Arr I (fixed ℕ)) _ k _ q11 q13 q12 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => (i : ρ.1.2) × Fin (ρ.2 i)) _ _ q14 :); have q16 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ (Reps k) _ (fun i => (i_1 : q2 (q5.run (q10.run i))) × Fin (q11 i i_1)) (@Transfer.Prog.models_empty q10.stage) q15 :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Finite ρ.2) _ _ q16 :); have q19 := (fun (q18 : ShelfModel.Sample) => @q0 _ (q6 (q10.run q18)) (q11 q18) :); have q20 := (Transfer.finish _ _ (Transfer.tr_fact (IsHFinite (Reps k)) _ q17) q19 :);
        (Transfer.doneBase q10.stage _ q20 :) :); (Transfer.discharge _ _ (Arr I (fixed ℕ)) _ _ q9 q21 :) :); (Transfer.dischargeProof _ _ _ fi _ q4 q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q24 :)
      exact Transfer.doneClose _ _ q26); clear I instHFiniteReps fi k; intro I fi k); infer_instance

theorem small_reps [G.Small I] {k : I ⟶ᵢ ℕˢ} (m : ∀ i, G.Mod (k i)) :
    G.Small (Reps k) := by
  have fi := G.small_hFinite I
  have e : (hcard (Reps k) : ℝˢ) = hsum (fun i => k i) := by
    (suffices q0 : ∀ {x7 : Type}, ∀ (x8 : Finite x7), ∀ {x9 : x7 → ℕ}, @Eq ℝ (Nat.cast (Nat.card ((i : x7) × Fin (x9 i)))) (@FMeasure.eval x7 (@FMeasure.count x7 (@Finset.univ x7 (@Fintype.ofFinite x7 (HFinset.univ._proof_1
       ⟨⟨PUnit.unit, x7⟩, x8⟩)))) (fun i => Nat.cast (x9 i))) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q13 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard (Reps k))
        let q20 := HMeasure.count (HFinset.univ I)
        let q21 : (Obj.El (Arr I (fixed ℝ))) := opackOn (HFinset.pred (HMeasure.supp q20)) fun i => hnatCast (ieval k i)
        have q53 := fun (q1 : ShelfModel.Stage) => have q51 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
          (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q50 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q7
          (@Transfer.tr_std q5.stage Type ℕ) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q48 := (fun (q10 : Reidx q5.stage) (q11 : (i : ShelfModel.Sample) → q2 (q5.run (q10.run i)) → ℕ)
          (q12 : Rep q10.stage k q11) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx
          (Rep.reidx q3 q5) q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℕ) (Arr I (fixed ℕ)) _ k _ q11 q14 q12 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => (i : ρ.1.2) × Fin (ρ.2 i)) _ _ q15 :);
          have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Reps k) _ (fun i => (i_1 : q2 (q5.run (q10.run i))) × Fin (q11 i i_1)) (@Transfer.Prog.models_empty q10.stage) q16 :);
          have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (Reps k)) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard (Reps k)) _ (fun i => Nat.card ((i_1 : q2 (q5.run (q10.run i))) × Fin
          (q11 i i_1))) (@Transfer.Prog.models_empty q10.stage) q18 :); have q23 := (fun (q22 : ShelfModel.Sample) => q6 (q10.run q22) :); have q24 := (@Transfer.Prog.models_assumeProof q10.stage ((_ : PUnit.{1}) × Type) (fun ρ =>
          Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) fi (fun i => ⟨PUnit.unit, q2 (q5.run (q10.run i))⟩) q23 q14 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _
          (@HFinset.univ._proof_2 _ fi) _ q24 :); have q26 := (@Transfer.Prog.models_push q10.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty I) (HFinset.univ I) (fun i => ⟨PUnit.unit, q2 (q5.run (q10.run i))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (q2 (q5.run (q10.run i))) (Fintype.ofFinite (q2 (q5.run
          (q10.run i))))) q14 q25 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.count._proof_1 I (HFinset.univ I)) _ q26 :); have q28 := (@Transfer.Prog.models_push q10.stage ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2)
          (HMeasure I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) q20 (fun i => ⟨PUnit.unit, q2 (q5.run (q10.run i))⟩) (fun (i : ShelfModel.Sample) => @FMeasure.count (q2 (q5.run
          (q10.run i))) (@Finset.univ (q2 (q5.run (q10.run i))) (Fintype.ofFinite (q2 (q5.run (q10.run i)))))) q14 q27 :); have q40 := (fun (q29 : Obj.El I) (q30 : Reidx q10.stage) (q31 : (i : ShelfModel.Sample) → q2 (q5.run (q10.run
          (q30.run i)))) (q32 : Rep q30.stage q29 q31) => have q33 := (@hnatCast._proof_1 ℝ Real.instNatCast (ieval k q29) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run
          (q10.run (q30.run i)))) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q10) q30) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i =>
          ℕ) q34 (@Transfer.tr_std q30.stage Type ℕ) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed ℕ)) _ k _ (fun i => q11 (q30.run i)) q35 (Rep.reidx q12 q30) :); have q37 := (Transfer.Prog.models_push _
          (fun ρ => ρ.1.1.2) I _ q29 _ q31 q36 q32 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed ℕ) k q29) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval k q29) _ (fun i =>
          q11 (q30.run i) (q31 i)) (@Transfer.Prog.models_empty q30.stage) q38 :); (Transfer.Prog.rep_read _ _ _ _ _ q33 _ q39 :) :); have q41 := (opackOn_rep _ _ (fun i => hnatCast (ieval k i)) _ _ (fun i i_1 => Nat.cast (q11 i i_1))
          (Rep.reidx (Rep.reidx q3 q5) q10) (@Transfer.tr_std q10.stage Type ℝ) q40 (HFinset.pred (HMeasure.supp q20)) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr I (fixed ℝ)) _ q21 _ (fun i i_1 => Nat.cast
          (q11 i i_1)) q28 q41 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.eval._proof_1 I q20 q21) _ q42 :); have q44 := (Transfer.tr_eq _ _ (hnatCast (hcard (Reps k))) (hsum fun i => hnatCast (ieval k i)) _ _
          (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q19) q43 :); have q46 := (fun (q45 : ShelfModel.Sample) => @q0 _ (q6 (q10.run q45)) (q11 q45) :); (Transfer.doneBase q10.stage _ (Transfer.finish _ _ q44 q46) :) :); (Transfer.discharge _ _
          (Arr I (fixed ℕ)) _ _ q9 q48 :) :); (Transfer.dischargeProof _ _ _ fi _ q4 q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q51 :)
        exact Transfer.doneClose _ _ q53); rename_i qc0; clear I small_reps qc0 k m fi; intro I fi k)
    let := Fintype.ofFinite I
    rw [Nat.card_sigma,Nat.cast_sum]
    simp only [Nat.card_fin]
    rfl
  refine ⟨inferInstance, ?_⟩
  rw [e]
  apply heval_mod _ _ (fun i _ => m i)
  exact fun I_1 =>
          plot_fun fun J r x a =>
            Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fun ρ => ↑ρ.2)
              (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J)
                (Plot.app (legal_ieval_const k J) ‹Plot x›))

set_option maxHeartbeats 4000000 in
theorem hsum_reps [fi : HFinite I] (k : I ⟶ᵢ ℕˢ) (a : I ⟶ᵢ ℝˢ) :
    hsum (fun p : Reps k => a (Reps.index p)) = hsum (fun i => (k i : ℝˢ) * a i) := by
  (suffices q0 : ∀ {x5 : Type}, ∀ [x6 : Finite x5], ∀ (x7 : x5 → ℕ), ∀ (capture : Finite ((i : x5) × Fin (x7 i))), ∀ (x9 : x5 → ℝ), @Eq ℝ (@FMeasure.eval ((i : x5) × Fin (x7 i)) (@FMeasure.count ((i : x5) × Fin (x7 i)) (@Finset.univ
     ((i : x5) × Fin (x7 i)) (@Fintype.ofFinite ((i : x5) × Fin (x7 i)) (HFinset.univ._proof_1 ⟨⟨PUnit.unit, (i : x5) × Fin (x7 i)⟩, capture⟩)))) (fun p => x9 p.fst)) (@FMeasure.eval x5 (@FMeasure.count x5 (@Finset.univ x5
     (@Fintype.ofFinite x5 (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x5⟩, x6⟩)))) (fun i => Nat.cast (x7 i) * x9 i)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q26 := @instHFiniteReps _ fi k
      have q27 := @HMeasure.eval._proof_1 (Reps k) (HMeasure.count (HFinset.univ (Reps k))) (opackOn (HFinset.pred (HMeasure.supp (HMeasure.count (HFinset.univ (Reps k))))) fun p => ieval a (Reps.index p))
      have q33 := @HMeasure.count._proof_1 (Reps k) (HFinset.univ (Reps k))
      have q78 := @HMeasure.eval._proof_1 I (HMeasure.count (HFinset.univ I)) (opackOn (HFinset.pred (HMeasure.supp (HMeasure.count (HFinset.univ I)))) fun i => hnatCast (ieval k i) * ieval a i)
      have q122 := fun (q1 : ShelfModel.Stage) => have q120 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q119 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q7
        (@Transfer.tr_std q5.stage Type ℕ) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q117 := (fun (q10 : Reidx q5.stage) (q11 : (i : ShelfModel.Sample) → q2 (q5.run (q10.run i)) → ℕ)
        (q12 : Rep q10.stage k q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q5) q10) :);
        have q14 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℕ) (Arr I (fixed ℕ)) _ k _ q11 q13 q12 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => (i : ρ.1.2) × Fin (ρ.2 i)) _ _ q14 :); have q16 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ (Reps k) _ (fun i => (i_1 : q2 (q5.run (q10.run i))) × Fin (q11 i i_1)) (@Transfer.Prog.models_empty q10.stage) q15 :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Finite ρ.2) _ _ q16 :); have q115 := (fun (q18 : Reidx q10.stage) (q19 : ∀ (i : ShelfModel.Sample), Finite ((i_1 : q2 (q5.run (q10.run (q18.run i)))) × Fin (q11 (q18.run i) i_1))) => have q20 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q10.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q10) q18) :); have q21 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q20 (@Transfer.tr_std q18.stage Type ℝ) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q113 := (fun (q23 : Reidx q18.stage)
        (q24 : (i : ShelfModel.Sample) → q2 (q5.run (q10.run (q18.run (q23.run i)))) → ℝ) (q25 : Rep q23.stage a q24) => have q28 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q10) q18) q23 :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q10.run (q18.run (q23.run i))))) (@Transfer.Prog.models_empty q23.stage) q28 :); have q30 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2 → ℕ) (Arr I (fixed ℕ)) _ k _ (fun i => q11 (q18.run (q23.run i))) q29 (Rep.reidx (Rep.reidx q12 q18) q23) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => (i : ρ.1.2) × Fin (ρ.2 i)) _ _ q30 :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Reps k) _ (fun i => (i_1 : q2 (q5.run (q10.run (q18.run (q23.run i))))) × Fin (q11 (q18.run (q23.run i)) i_1))
        (@Transfer.Prog.models_empty q23.stage) q31 :); have q35 := (fun (q34 : ShelfModel.Sample) => q19 (q23.run q34) :); have q36 := (@Transfer.Prog.models_assumeProof q23.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Reps k)) q26 (fun i => ⟨PUnit.unit, (i_1 : q2 (q5.run (q10.run (q18.run (q23.run i))))) × Fin (q11 (q18.run (q23.run i)) i_1)⟩) q35 q32 :);
        have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ q26) _ q36 :); have q38 := (@Transfer.Prog.models_push q23.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset (Reps k))
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Reps k)) (HFinset.univ (Reps k)) (fun i => ⟨PUnit.unit, (i_1 : q2 (q5.run (q10.run (q18.run (q23.run i))))) × Fin (q11 (q18.run
        (q23.run i)) i_1)⟩) (fun (i : ShelfModel.Sample) => @Finset.univ ((i_1 : q2 (q5.run (q10.run (q18.run (q23.run i))))) × Fin (q11 (q18.run (q23.run i)) i_1)) (Fintype.ofFinite ((i_1 : q2 (q5.run (q10.run (q18.run
        (q23.run i))))) × Fin (q11 (q18.run (q23.run i)) i_1)))) q32 q37 :); have q39 := (@Transfer.Prog.models_push q23.stage ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure (Reps k)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) (GermKit.U.standard Type) Transfer.Prog.empty (Reps k)) (HMeasure.count (HFinset.univ (Reps k))) (fun i => ⟨PUnit.unit, (i_1 : q2 (q5.run (q10.run (q18.run (q23.run i))))) × Fin (q11 (q18.run (q23.run i)) i_1)⟩) (fun
        (i : ShelfModel.Sample) => @FMeasure.count ((i_1 : q2 (q5.run (q10.run (q18.run (q23.run i))))) × Fin (q11 (q18.run (q23.run i)) i_1)) (@Finset.univ ((i_1 : q2 (q5.run (q10.run (q18.run (q23.run i))))) × Fin (q11 (q18.run
        (q23.run i)) i_1)) (Fintype.ofFinite ((i_1 : q2 (q5.run (q10.run (q18.run (q23.run i))))) × Fin (q11 (q18.run (q23.run i)) i_1))))) q32 (Transfer.Prog.rep_read _ _ _ _ _ q33 _ q38) :); have q75 := (fun (q40 : Obj.El (Reps k))
        (q41 : Reidx q23.stage) (q42 : (i : ShelfModel.Sample) → (i_1 : q2 (q5.run (q10.run (q18.run (q23.run (q41.run i)))))) × Fin (q11 (q18.run (q23.run (q41.run i))) i_1)) (q43 : Rep q41.stage q40 q42) =>
        have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q10.run (q18.run (q23.run (q41.run i)))))) (@Transfer.Prog.models_empty q41.stage) (@Rep.reidx _ _ _ I _ q28 q41) :);
        have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q44 (@Transfer.tr_std q41.stage Type ℝ) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I
        (fixed ℝ)) _ a _ (fun i => q24 (q41.run i)) q45 (Rep.reidx q25 q41) :); have q71 := (fun (q47 : ShelfModel.Stage) => have q69 := (fun (q48 : ShelfModel.Sample → Type) (q49 : Rep q47 I q48) => have q50 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ I _ q48 (@Transfer.Prog.models_empty q47) q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q50
        (@Transfer.tr_std q47 Type ℕ) :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q51 :); have q67 := (fun (q53 : Reidx q47) (q54 : (i : ShelfModel.Sample) → q48 (q53.run i) → ℕ) (q55 : Rep q53.stage k q54) =>
        have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q48 (q53.run i)) (@Transfer.Prog.models_empty q53.stage) (Rep.reidx q49 q53) :); have q57 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.2 → ℕ) (Arr I (fixed ℕ)) _ k _ q54 q56 q55 :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => (i : ρ.1.2) × Fin (ρ.2 i)) _ _ q57 :); have q66 := (fun (q59 : Reidx q53.stage) (q60 : (i : ShelfModel.Sample) → (i_1 : q48
        (q53.run (q59.run i))) × Fin (q54 (q59.run i) i_1)) (q61 : Rep q59.stage q40 q60) => have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q48 (q53.run (q59.run i)))
        (@Transfer.Prog.models_empty q59.stage) (Rep.reidx (Rep.reidx q49 q53) q59) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℕ) (Arr I (fixed ℕ)) _ k _ (fun i => q54 (q59.run i)) q62 (Rep.reidx q55 q59) :);
        have q64 := (Transfer.Prog.models_push _ (fun ρ => (i : ρ.1.2) × Fin (ρ.2 i)) (Reps k) _ q40 _ q60 q63 q61 :); have q65 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.fst) _ I _ q64 (Rep.reidx (Rep.reidx q49 q53) q59) :);
        (Transfer.doneBase q59.stage _ q65 :) :); (Transfer.discharge _ _ (Reps k) _ _ q58 q66 :) :); (Transfer.discharge _ _ (Arr I (fixed ℕ)) _ _ q52 q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q47
        (Type 1) Type) q69 :) :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q71) _ (@Transfer.Prog.models_push _ _ _ _ _ q40 _ q42 (@Transfer.Prog.models_push _ _ _ _ _ k _ _ q44 (@Rep.reidx _ _ _ k _ (Rep.reidx
        (Rep.reidx q12 q18) q23) q41)) q43) :); have q73 := (@Transfer.Prog.models_push q41.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type)
        (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I)
        (fixed ℝ)) a) (Reps.index q40) (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q10.run (q18.run (q23.run (q41.run i)))))⟩, ℝ⟩, q24 (q41.run i)⟩) (fun i => (q42 i).fst) q46 q72 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I
        (fixed ℝ) a (Reps.index q40)) _ q73 :) :); have q76 := (@opackOn_rep q23.stage (Reps k) (fixed ℝ) (fun p => ieval a (Reps.index p)) (fun i => (i_1 : q2 (q5.run (q10.run (q18.run (q23.run i))))) × Fin (q11 (q18.run (q23.run i)) i_1))
        (fun i => ℝ) (fun i p => q24 i p.fst) q31 (@Transfer.tr_std q23.stage Type ℝ) q75 (HFinset.pred (HMeasure.supp (HMeasure.count (HFinset.univ (Reps k))))) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr
        (Reps k) (fixed ℝ)) _ (opackOn (HFinset.pred (HMeasure.supp (HMeasure.count (HFinset.univ (Reps k))))) fun p => ieval a (Reps.index p)) _ (fun i p => q24 i p.fst) q39 q76 :); have q80 := (fun (q79 : ShelfModel.Sample) => q6 (q10.run
        (q18.run (q23.run q79))) :); have q81 := (@Transfer.Prog.models_assumeProof q23.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) fi
        (fun i => ⟨PUnit.unit, q2 (q5.run (q10.run (q18.run (q23.run i))))⟩) q80 q29 :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ fi) _ q81 :); have q83 := (@Transfer.Prog.models_push q23.stage
        ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (HFinset.univ I) (fun i => ⟨PUnit.unit, q2 (q5.run (q10.run (q18.run
        (q23.run i))))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (q2 (q5.run (q10.run (q18.run (q23.run i))))) (Fintype.ofFinite (q2 (q5.run (q10.run (q18.run (q23.run i))))))) q29 q82 :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _
        (@HMeasure.count._proof_1 I (HFinset.univ I)) _ q83 :); have q85 := (@Transfer.Prog.models_push q23.stage ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty I) (HMeasure.count (HFinset.univ I)) (fun i => ⟨PUnit.unit, q2 (q5.run (q10.run (q18.run (q23.run i))))⟩) (fun (i : ShelfModel.Sample) => @FMeasure.count (q2 (q5.run (q10.run (q18.run
        (q23.run i))))) (@Finset.univ (q2 (q5.run (q10.run (q18.run (q23.run i))))) (Fintype.ofFinite (q2 (q5.run (q10.run (q18.run (q23.run i)))))))) q29 q84 :); have q105 := (fun (q86 : Obj.El I) (q87 : Reidx q23.stage)
        (q88 : (i : ShelfModel.Sample) → q2 (q5.run (q10.run (q18.run (q23.run (q87.run i)))))) (q89 : Rep q87.stage q86 q88) => have q90 := (@instMulHy._proof_1 ℝ Real.instMul (hnatCast (ieval k q86)) (ieval a q86) :);
        have q91 := (@hnatCast._proof_1 ℝ Real.instNatCast (ieval k q86) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q10.run (q18.run (q23.run (q87.run i))))))
        (@Transfer.Prog.models_empty q87.stage) (@Rep.reidx _ _ _ I _ q28 q87) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q92 (@Transfer.tr_std q87.stage Type ℕ) :);
        have q94 := (Rep.reidx (Rep.reidx (Rep.reidx q12 q18) q23) q87 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed ℕ)) _ k _ (fun i => q11 (q18.run (q23.run (q87.run i)))) q93 q94 :);
        have q96 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q86 _ q88 q95 q89 :); have q97 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed ℕ) k q86) _ q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ (ieval k q86) _ (fun i => q11 (q18.run (q23.run (q87.run i))) (q88 i)) (@Transfer.Prog.models_empty q87.stage) q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (ieval k q86)) _
        (fun i => Nat.cast (q11 (q18.run (q23.run (q87.run i))) (q88 i))) (@Transfer.Prog.models_empty q87.stage) (Transfer.Prog.rep_read _ _ _ _ _ q91 _ q98) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q92 (@Transfer.tr_std q87.stage Type ℝ) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed ℝ)) _ a _ (fun i => q24 (q87.run i)) q100
        (Rep.reidx q25 q87) :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q86 _ q88 q101 q89 :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed ℝ) a q86) _ q102 :);
        have q104 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (ieval a q86) _ (fun i => q24 (q87.run i) (q88 i)) q99 q103 :); (Transfer.Prog.rep_read _ _ _ _ _ q90 _ q104 :) :); have q106 := (opackOn_rep _ _ (fun i => hnatCast
        (ieval k i) * ieval a i) _ _ (fun i i_1 => Nat.cast (q11 (q18.run (q23.run i)) i_1) * q24 i i_1) q28 (@Transfer.tr_std q23.stage Type ℝ) q105 (HFinset.pred (HMeasure.supp (HMeasure.count (HFinset.univ I)))) :);
        have q107 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr I (fixed ℝ)) _ (opackOn (HFinset.pred (HMeasure.supp (HMeasure.count (HFinset.univ I)))) fun i => hnatCast (ieval k i) * ieval a i) _ (fun i i_1 => Nat.cast (q11
        (q18.run (q23.run i)) i_1) * q24 i i_1) q85 q106 :); have q108 := (Transfer.tr_eq _ _ (hsum fun (p : Obj.El (Reps k)) => ieval a (Reps.index p)) (hsum fun i => hnatCast (ieval k i) * ieval a i) _ _
        (Transfer.Prog.rep_read _ _ _ _ _ q27 _ q77) (Transfer.Prog.rep_read _ _ _ _ _ q78 _ q107) :); have q111 := (fun (q109 : ShelfModel.Sample) => @q0 _ (q6 (q10.run (q18.run (q23.run q109)))) _ (q19 (q23.run q109)) (q24 q109) :);
        (Transfer.doneBase q23.stage _ (Transfer.finish _ _ q108 q111) :) :); (Transfer.discharge _ _ (Arr I (fixed ℝ)) _ _ q22 q113 :) :); (Transfer.dischargeProof _ _ _ (id (@instHFiniteReps _ fi k)) _ (Transfer.tr_fact (IsHFinite
        (Reps k)) _ q17) q115 :) :); (Transfer.discharge _ _ (Arr I (fixed ℕ)) _ _ q9 q117 :) :); (Transfer.dischargeProof _ _ _ fi _ q4 q119 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q120 :)
      exact Transfer.doneClose _ _ q122); clear I hsum_reps fi k a; intro I fi k capture a)
  let := Fintype.ofFinite I
  simp only [FMeasure.eval_count]
  convert (show (∑ p : Σ i, Fin (k i), a p.1) = ∑ i, (k i : ℝ) * a i by
    simp [Fintype.sum_sigma]) using 2
  exact Finset.ext fun _ => by simp

theorem sum_reps [G.Small I] {k : I ⟶ᵢ ℕˢ} (m : ∀ i, G.Mod (k i))
    {f : I → G.R} (hf : Legal f) :
    letI := small_reps m
    Scale.sum (fun p : Reps k => f (Reps.index p)) =
      Scale.sum (fun i => G.res (k i) * f i) := by
  let := small_reps m
  have fi := G.small_hFinite I
  obtain ⟨a,ha⟩ := hf.approxRes
  have h i : (k i : ℝˢ) * a i =ₐ[G.v] (G.res (k i) * f i).val := by
    rw [Scale.R.val_mul]
    exact (Scale.res_approx (m i)).mul (ha i) (m i) (by (set_option backward.isDefEq.respectTransparency false in
                                                         let q2 := ieval a i
                                                         have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                         let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                         let q5 := Tropic.Step.one q4
                                                         have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 (q2 - Scale.R.val (f i))) (@Iff.refl _) (ha i)
                                                         let q8 := Tropic.Step.two q4
                                                         have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val (f i)) fun h =>
                                                           Scale.R.val (f i)) }) 2 (q2 - Scale.R.val (f i)) 7 rfl rfl
                                                         have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val (f i)) fun h =>
                                                           Scale.R.val (f i)) }) 3 (Scale.R.val (f i)) 7 rfl rfl
                                                         have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val (f i)) fun h =>
                                                           Scale.R.val (f i)) }) 1 q2 7 rfl rfl
                                                         have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (Tropic.Op.subRow q4 q2 (Scale.R.val (f i)))
                                                         have q13 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q12)
                                                         have q22 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val (f i)) fun h =>
                                                           Scale.R.val (f i)) }) 0 q5 7 rfl rfl
                                                         have q25 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val (f i)) fun h =>
                                                           Scale.R.val (f i)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 7 1)))))) 7 rfl rfl
                                                         have q27 := fun (q1 : ¬Grow (Scale.v G) q2 1) => have q17 := (fun (q14 : Tropic.Cmp q4 q8 q2 (Scale.R.val (f i))) => have q15 := (Tropic.Mag.plus _ _ _ _
                                                           (@Tropic.Mag.weak q4 _ _ _ _ _ q10 q5 _ (@Tropic.spot_intro q4 _ 0 q5 7 rfl rfl) (@Scale.R.mod G _) (@Tropic.Step.cmp_link q4 q8 q2 _ q14 (@Tropic.Step.cmp_z q4 _ q2 q5 q1))
                                                           (@Tropic.Mag.rootMark q4 _)) _ (@Tropic.Mag.weak q4 _ _ q8 q2 _ q11 _ _ q10 q14 (@Tropic.Step.cmp_z q4 _ q2 q5 q1) (@Tropic.Mag.twoMark q4 _)) :);
                                                           have q16 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q5 7 rfl rfl) _ _ q11 q1 (Tropic.Step.cmp_z _ _ _ _ q6) _ q15 (@Tropic.checked q4 _ _ 7 rfl rfl) :);
                                                           (Tropic.Mag.finish _ _ q16 :) :); have q20 := (fun (q7 : ¬Tropic.Cmp q4 q8 q2 (q2 - Scale.R.val (f i))) => have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3))
                                                           (Tropic.Lin.ofSmall _ _ false _ false _ _ q10 q17) (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q9 q7) :); (Tropic.Lin.finish _ _ _ _ false _
                                                           (@Tropic.spot_intro q4 _ 1 q2 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q13 _ q18) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q4 (Scale.v G) q2 q5 q1) :) :);
                                                           have q21 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20) (Tropic.Step.cmp_z q4 (Scale.v G) q2 q5 q1) :); have q23 := (Tropic.Mag.strong _ _
                                                           (Scale.v G) _ _ _ q9 _ _ q22 q6 q21 :); have q24 := (Tropic.Mag.plus _ _ _ _ q23 _ (@Tropic.Mag.weak q4 _ _ q8 q2 _ q11 _ _ q9 (Classical.byContradiction q20) (Tropic.Step.cmp_z q4
                                                           (Scale.v G) q2 q5 q1) (@Tropic.Mag.twoMark q4 _)) :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ q11 q1 (Tropic.Step.cmp_z _ _ _ _ q6) _ q24 q25 :);
                                                           (Tropic.Mag.finish _ _ q26 :)
                                                         exact Classical.byContradiction q27))
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := @small_reps _ _ qi1 _ m
   let q3 := Scale.sum fun i => Scale.res G (hnatCast (ieval k i)) * f i
   have q36 := instAllLegalEl (fixed (Option ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℕ))))
   have q42 := fun (q4 : Probe) => have q40 := (fun (q5 : Probe) (q6 : Obj.El (Arr q5.obj q4.obj)) (q7 : Obj.El q5.obj → Obj.El (Reps k)) (q8 : Plot q7) => have q35 := (fun (q9 : Obj.El q5.obj) => have q34 := (fun
     (q10 : ShelfModel.Stage) => have q32 := (fun (q11 : ShelfModel.Sample → Type) (q12 : Rep q10 I q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q11
     (@Transfer.Prog.models_empty q10) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q13 (@Transfer.tr_std q10 Type ℕ) :); have q15 := (Transfer.Prog.rep_readType _
     (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q30 := (fun (q16 : Reidx q10) (q17 : (i : ShelfModel.Sample) → q11 (q16.run i) → ℕ) (q18 : Rep q16.stage k q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type)
     (GermKit.U.standard Type) _ I _ (fun i => q11 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q12 q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℕ) (Arr I (fixed ℕ)) _ k _ q17 q19 q18 :);
     have q21 := (Transfer.Prog.rep_readType _ (fun ρ => (i : ρ.1.2) × Fin (ρ.2 i)) _ _ q20 :); have q29 := (fun (q22 : Reidx q16.stage) (q23 : (i : ShelfModel.Sample) → (i_1 : q11 (q16.run (q22.run i))) × Fin (q17 (q22.run i) i_1))
     (q24 : Rep q22.stage (q7 q9) q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q11 (q16.run (q22.run i))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx
     (Rep.reidx q12 q16) q22) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℕ) (Arr I (fixed ℕ)) _ k _ (fun i => q17 (q22.run i)) q25 (Rep.reidx q18 q22) :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
     (i : ρ.1.2) × Fin (ρ.2 i)) (Reps k) _ (q7 q9) _ q23 q26 q24 :); have q28 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.fst) _ I _ q27 (Rep.reidx (Rep.reidx q12 q16) q22) :); (Transfer.doneBase q22.stage _ q28 :) :);
     (Transfer.discharge _ _ (Reps k) _ _ q21 q29 :) :); (Transfer.discharge _ _ (Arr I (fixed ℕ)) _ _ q15 q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type 1) Type) q32 :) :); (Transfer.doneClose _ _ q34 :) :);
     have q37 := (@legal_auto _ _ _ q36 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℕ) (Arr I (fixed ℕ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) k) q5 :);
     have q38 := (Transfer.Prog.plot_push _ (fun ρ => (i : ρ.1.2) × Fin (ρ.2 i)) q37 q8 :); (@Plot.app _ _ _ _ _ _ _ _ (@legal_ieval_const I (fixed ℝ) a q5) (fun i => Reps.index (q7 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q35 q38) :) :);
     (@plot_fun q4 (fun i => Obj.El (Reps k)) (fun i x => Obj.El (fixed ℝ)) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn (Reps k)) (fun i x => instLawElInternalSpaceDyn (fixed ℝ)) (fun i p => ieval a
        (Reps.index p)) q40 :)
   have q44 := fun (q43 : Obj.El (Reps k)) => ha (Reps.index q43)
   have q45 := @Scale.sum_approx _ _ this _ (@instHFiniteReps _ fi k) _ q42 q44
   have q46 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q47 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q46 }
   let q48 := Tropic.Step.one q47
   have q49 := @instHFiniteReps _ fi k
   let q50 := hsum fun (p : Obj.El (Reps k)) => ieval a (Reps.index p)
   let q51 := q50 - Scale.R.val (Scale.sum fun (p : Obj.El (Reps k)) => f (Reps.index p))
   have q52 := @Iff.mp _ (¬Tropic.Cmp q47 (Scale.v G) q48 q51) (@Iff.refl _) q45
   let q54 := Tropic.Step.two q47
   let q55 := Scale.R.val (Scale.sum fun (p : Obj.El (Reps k)) => f (Reps.index p))
   let q56 := Scale.R.val q3
   let q57 := Tropic.Op.sub q47 q55 q56
   let q58 := hsum fun i => hnatCast (ieval k i) * ieval a i
   let q59 := q58 - q56
   let q60 : (Tropic.Basis q47) := { base := nat_lit 17, env := Tropic.fork q47 (nat_lit 3) (Tropic.fork q47 (nat_lit 1) (Tropic.fork q47 (nat_lit 0) (fun (h : ℕ) => q51) fun (h : ℕ) => q48) (Tropic.fork q47 (nat_lit 2) (fun (h : ℕ) => q57)
                                       fun (h : ℕ) => q56)) (Tropic.fork q47 (nat_lit 5) (Tropic.fork q47 (nat_lit 4) (fun (h : ℕ) => q55) fun (h : ℕ) => Tropic.Op.sub q47 q50 q58) (Tropic.fork q47 (nat_lit 6) (fun (h : ℕ) => q58)
     (Tropic.fork q47 (nat_lit 7) (fun (h : ℕ) => q50) fun (h : ℕ) => q59))) }
   have q61 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q47 q60 2 q57 17 rfl rfl) _ _ (Tropic.spot_intro q47 q60 3 q56 17 rfl rfl) _ _ (Tropic.spot_intro q47 q60 4 q55 17 rfl rfl) (Tropic.Op.subRow q47 q55 q56)
   have q62 := Tropic.spot_intro q47 q60 5 (Tropic.Op.sub q47 q50 q58) 17 rfl rfl
   have q63 := Tropic.Lin.radd _ _ _ _ q62 _ _ (Tropic.spot_intro q47 q60 6 q58 17 rfl rfl) _ _ (Tropic.spot_intro q47 q60 7 q50 17 rfl rfl) (Tropic.Op.subRow q47 q50 q58)
   have q64 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q61) _ q63
   have q65 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q47 q60 8 q59 17 rfl rfl) _ _ (Tropic.spot_intro q47 q60 3 q56 17 rfl rfl) _ _ (Tropic.spot_intro q47 q60 6 q58 17 rfl rfl) (Tropic.Op.subRow q47 q58 q56)
   have q66 := Tropic.Lin.rzPlus _ _ _ q65 _ (@Tropic.Lin.rzNeg q47 q60 _ (@Tropic.Lin.radd q47 q60 q51 _ (@Tropic.spot_intro q47 q60 0 q51 17 rfl rfl) q55 _ (Tropic.spot_intro q47 q60 4 q55 17 rfl rfl) q50 _
     (Tropic.spot_intro q47 q60 7 q50 17 rfl rfl) (@Tropic.Op.subRow q47 q50 q55)))
   have q67 := Tropic.Lin.ofZero _ _ false q57 _ (Tropic.Lin.rzPlus _ _ _ q64 _ q66)
   have q68 := Tropic.Lin.ofGood _ _ false q57 true _ _ q62 (@Iff.mp _ _ (@Tropic.Op.eqSub q47 q50 q58) (@hsum_reps I fi k a))
   have q69 := Tropic.Lin.plus _ _ _ _ _ q67 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) q68
   have q90 := fun (q71 : Probe) => have q88 := (fun (q72 : Probe) (q73 : Obj.El (Arr q72.obj q71.obj)) (q74 : Obj.El q72.obj → Obj.El I) (q75 : Plot q74) => have q78 := (fun (q76 : Obj.El q72.obj) => @instMulHy._proof_1 ℝ Real.instMul
     (hnatCast (ieval k (q74 q76))) (ieval a (q74 q76)) :); have q79 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q72 :); have q82 := (fun (q80 : Obj.El q72.obj) => @hnatCast._proof_1 ℝ Real.instNatCast
     (ieval k (q74 q80)) :); have q83 := (Plot.app (@legal_ieval_const I (fixed ℕ) k q72) q75 :); have q84 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q82 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q79 q83) :);
     have q85 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => hnatCast (ieval k (q74 i))) q79 q84 :); have q86 := (Plot.app (@legal_ieval_const I (fixed ℝ) a q72) q75 :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q78
     (Transfer.Prog.plot_push _ (fun ρ => ℝ) q85 q86) :) :); (@plot_fun q71 (fun i => Obj.El I) (fun i x => Hy ℝ) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawElInternalSpaceDyn
                                                                (fixed ℝ)) (fun i i_1 => hnatCast (ieval k i_1) * ieval a i_1) q88 :)
   have q91 := @Iff.mp _ (¬Tropic.Cmp q47 (Scale.v G) q48 q59) (@Iff.refl _) (@Scale.sum_approx _ _ qi1 _ fi _ q90 h)
   have q96 := @Scale.R.gap G (Scale.sum fun (p : Obj.El (Reps k)) => f (Reps.index p)) q3
   have q113 := fun (q1 : ¬(Scale.sum fun (p : Obj.El (Reps k)) => f (Reps.index p)) = q3) => have q94 := (fun (q92 : Tropic.Good q47 false false q57) => q1 (@Iff.mpr _ _ (@RTrop.eq G _ q3) (@Iff.mpr _ _
     (@Tropic.Op.eqSub q47 q55 q56) q92)) :); have q98 := (fun (q97 : q55 = q56) => q1 (@Iff.mpr _ _ (@RTrop.eq G _ q3) q97) :); have q99 := (Tropic.Op.impApp _ _ q96 (Iff.mpr (@Iff.refl _) q98) :); have q101 := (fun (q95 : ¬Tropic.Cmp q47
     (Scale.v G) q48 q57) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q55 - q56)) (@Iff.refl _) q99 (@Iff.mpr _ _ (@Iff.refl _) q95) :); have q102 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q47 q60 1 q48 17 rfl rfl) _ _
     (Tropic.spot_intro q47 q60 2 q57 17 rfl rfl) (Classical.byContradiction q101) (Tropic.Step.cmp_z _ _ _ _ q52) (Tropic.Mag.rootMark q47 (Scale.v G)) :); have q105 := (fun (q70 : Tropic.Cmp q47 q54 q57 q59) =>
     have q103 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q47 q60 2 q57 17 rfl rfl) _ _ (Tropic.spot_intro q47 q60 8 q59 17 rfl rfl) q70 q94 (Tropic.Mag.twoMark q47 (Scale.v G)) :); have q104 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q47 q60 8 q59 17 rfl rfl) _ _ (Tropic.spot_intro q47 q60 1 q48 17 rfl rfl) q91 (Tropic.Step.cmp_link _ _ _ _ q70 q94) _ (Tropic.Mag.plus _ _ _ _ q102 _ q103) (@Tropic.checked q47 q60 _ 17 rfl rfl) :);
     (Tropic.Mag.finish _ _ q104 :) :); have q106 := (Tropic.Lin.ofSmall q47 q60 false q57 true q59 (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.spot_intro q47 q60 8 q59 17 rfl rfl) q105 :); have q110 := (fun
     (q53 : ¬Tropic.Cmp q47 q54 q57 q51) => have q107 := (Tropic.Lin.ofSmall q47 q60 false q57 false q51 (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.spot_intro q47 q60 0 q51 17 rfl rfl) q53 :); have q108 := (Tropic.Lin.plus q47 q60 false q57
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) q106 (Tropic.Pack.spot (Nat.pow 17 0)) q107 :); (Tropic.Lin.finish q47 q60 false q57 true (Tropic.Pack.spot (Nat.pow 17 2)) (@Tropic.spot_intro q47 _ 2 q57 17 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot
     (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.spot (Nat.pow 17 0))))
     (Tropic.Lin.plus _ _ _ _ _ q69 _ q108) 0 (@Tropic.checked q47 q60 _ 17 rfl rfl) q94 :) :); have q111 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q110) q94 :); have q112 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro _ _ 0 _ 17 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 17 rfl rfl) q52 q111 _ (@Tropic.Mag.plus q47 q60 _ _ q102 _ (@Tropic.Mag.weak q47 q60 _ q54 q57 _ (Tropic.spot_intro q47 q60 2 q57 17 rfl rfl) q51 _
     (Tropic.spot_intro q47 q60 0 q51 17 rfl rfl) (Classical.byContradiction q110) q94 (Tropic.Mag.twoMark q47 (Scale.v G)))) (@Tropic.checked q47 q60 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q112 :)
   exact Classical.byContradiction q113)

end OAI.NumberTheory.RankCircuits.Harp
