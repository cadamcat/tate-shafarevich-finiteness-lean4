-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.Rich.Supply

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w

/-- Merge two dependent families defined on complementary pieces. -/
theorem reunite {I : Obj} (A : I → Sort u) (p : IPred I)
    (l : ∀ i : ISub p, A (ival i))
    (r : ∀ i : ISub (otherSide p), A (ival i)) :
    ∃ x : ∀ i, A i,
      (fun i => x (ival i)) = l ∧ (fun i => x (ival i)) = r := by
  classical
  have back (p : IPred I) (l : ∀ i : ISub p, A (ival i)) :
      ∃ y : ∀ i, i ∈ p → A i, ∀ j h, y (ival j) h = l j := by
    refine ⟨fun i h => (ival_isub i h) ▸ l (isub i h), fun j h => ?_⟩
    have e : isub _ h = j := by (suffices q0 : ∀ {I : Type _} (p : I → Prop) (j : Subtype p) (h : p j.val), ⟨j.val, isub._proof_1 ⟨⟨⟨⟨PUnit.unit, I⟩, p⟩, j.val⟩, h⟩⟩ = j from (by
                                    set_option backward.isDefEq.respectTransparency false in
                                    have q42 := fun (q1 : ShelfModel.Stage) => have q40 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard
                                      (Type _)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q4
                                      (@Transfer.tr_std q1 Type Prop) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q39 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → Prop)
                                      (q9 : Rep q7.stage p q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage)
                                      (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ p _ q8 q10 q9 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q11 :);
                                      have q38 := (fun (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → Subtype (q8 (q13.run i))) (q15 : Rep q13.stage j q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type _)
                                      (GermKit.U.standard (Type _)) _ I _ (fun i => q2 (q7.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q7) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ =>
                                      Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q16 (@Transfer.tr_std q13.stage Type Prop) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed Prop)) _ p _
                                      (fun i => q8 (q13.run i)) q17 (Rep.reidx q9 q13) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 I p j) _ (@Transfer.Prog.models_push _ _ _ _ _ j _ q14
                                      (@Transfer.Prog.models_push _ _ _ _ _ p _ _ q16 (Rep.reidx q9 q13)) q15) :); have q20 := (@Transfer.Prog.models_push q13.stage ((ρ : (_ : (_ : PUnit.{1}) × Type _) × Type) × (ρ.1.2 → ρ.2)) (fun ρ =>
                                      ρ.1.1.2) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type _) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed Prop)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => Type)
                                      (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) (fixed Prop)) p) (ival j) (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run
                                      (q13.run i))⟩, Prop⟩, q8 (q13.run i)⟩) (fun i => (q14 i).val) q18 q19 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed Prop) p (ival j)) _ q20 :);
                                      have q22 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval p (ival j)) _ (fun i => q8 (q13.run i) (q14 i).val) (@Transfer.Prog.models_empty q13.stage) q21 :);
                                      have q23 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q22 :); have q37 := (fun (q24 : Reidx q13.stage) (q25 : ∀ (i : ShelfModel.Sample), q8 (q13.run (q24.run i)) (q14 (q24.run i)).val) =>
                                      have q26 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q2 (q7.run (q13.run (q24.run i)))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx
                                      (Rep.reidx q3 q7) q13) q24) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ p _ (fun i => q8 (q13.run (q24.run i))) q26 (Rep.reidx (Rep.reidx q9 q13) q24) :);
                                      have q28 := (Transfer.Prog.models_push _ (fun ρ => Subtype ρ.2) (ISub p) _ j _ (fun i => q14 (q24.run i)) q27 (Rep.reidx q15 q24) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _
                                      (@ival._proof_1 I p j) _ q28 :); have q30 := (@Transfer.Prog.models_push q24.stage ((ρ : (_ : PUnit.{1}) × Type _) × (ρ.2 → Prop)) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type _)
                                      (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) p) (ival j) (fun i => ⟨⟨PUnit.unit, q2 (q7.run (q13.run
                                      (q24.run i)))⟩, q8 (q13.run (q24.run i))⟩) (fun i => (q14 (q24.run i)).val) q27 q29 :); have q31 := (@Transfer.Prog.models_assumeProof q24.stage
                                      ((ρ : (ρ : (_ : PUnit.{1}) × Type _) × (ρ.2 → Prop)) × ρ.1.2) (fun ρ => ρ.1.2 ρ.2) (ival j ∈ p) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type _) × (ρ.2 → Prop)) (fun ρ => ρ.1.2) I (Transfer.Prog.push
                                      ((_ : PUnit.{1}) × Type _) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) p) (ival j)) h (fun i => ⟨⟨⟨PUnit.unit, q2
                                      (q7.run (q13.run (q24.run i)))⟩, q8 (q13.run (q24.run i))⟩, (q14 (q24.run i)).val⟩) q25 q30 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (isub._proof_2 _ h) _ q31 :);
                                      have q33 := (Transfer.tr_eq _ _ (isub (ival j) h) _ _ _ q32 (Rep.reidx q15 q24) :); have q35 := (fun (q34 : ShelfModel.Sample) => q0 _ _ (q25 q34) :); (Transfer.doneBase q24.stage _
                                      (Transfer.finish _ _ q33 q35) :) :); (Transfer.dischargeProof _ _ _ h _ q23 q37 :) :); (Transfer.discharge _ _ (ISub p) _ _ q12 q38 :) :); (Transfer.discharge _ _ (IPred I) _ _ q6 q39 :) :);
                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type _) (Type _)) q40 :)
                                    exact Transfer.doneClose _ _ q42); rename_i qc1 qc0; clear I A qc1 qc0 r p l j h; intro I p j h); rfl
    refine eq_of_heq ((eqRec_heq _ _).trans ?_)
    rw [e]
  obtain ⟨y,ey⟩ := back p l
  obtain ⟨z,ez⟩ := back _ r
  refine ⟨fun i => if h : i ∈ p then y i h else z i (mem_other.mpr h),
    funext fun i => ?_,funext fun i => ?_⟩
  · have h : ival i ∈ p := by (suffices q0 : ∀ {I : Type _} (p : I → Prop) (i : Subtype p), p i.val from (by
                                  set_option backward.isDefEq.respectTransparency false in
                                  have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard
                                    (Type _)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q4
                                    (@Transfer.tr_std q1 Type Prop) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q29 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → Prop)
                                    (q9 : Rep q7.stage p q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage)
                                    (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred I) _ p _ q8 q10 q9 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q11 :);
                                    have q28 := (fun (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → Subtype (q8 (q13.run i))) (q15 : Rep q13.stage i q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type _)
                                    (GermKit.U.standard (Type _)) _ I _ (fun i => q2 (q7.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q7) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ =>
                                    Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q16 (@Transfer.tr_std q13.stage Type Prop) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed Prop)) _ p _
                                    (fun i => q8 (q13.run i)) q17 (Rep.reidx q9 q13) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 I p i) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ q14
                                    (@Transfer.Prog.models_push _ _ _ _ _ p _ _ q16 (Rep.reidx q9 q13)) q15) :); have q20 := (@Transfer.Prog.models_push q13.stage ((ρ : (_ : (_ : PUnit.{1}) × Type _) × Type) × (ρ.1.2 → ρ.2)) (fun ρ =>
                                    ρ.1.1.2) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type _) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed Prop)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => Type) (GermKit.U.standard Type)
                                    (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) (fixed Prop)) p) (ival i) (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run (q13.run i))⟩, Prop⟩, q8 (q13.run i)⟩)
                                    (fun i => (q14 i).val) q18 q19 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed Prop) p (ival i)) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Prop)
                                    (fixed Prop) _ (ieval p (ival i)) _ (fun i => q8 (q13.run i) (q14 i).val) (@Transfer.Prog.models_empty q13.stage) q21 :); have q23 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q22 :);
                                    have q26 := (fun (q24 : ShelfModel.Sample) => @q0 (q2 (q7.run (q13.run q24))) (q8 (q13.run q24)) (q14 q24) :); (Transfer.doneBase q13.stage _ (Transfer.finish (ival i ∈ p) _ q23 q26) :) :);
                                    (Transfer.discharge _ _ (ISub p) _ _ q12 q28 :) :); (Transfer.discharge _ _ (IPred I) _ _ q6 q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type _) (Type _)) q30 :)
                                  exact Transfer.doneClose _ _ q32); clear I A p l r back y ey z ez i; intro I p i); exact i.property
    simp only [dif_pos h,ey]
  · have h : ival i ∉ p := by (suffices q0 : ∀ {I : Type _} (p : I → Prop) (i : { i // ¬p i }), ¬p i.val from (by
                                  set_option backward.isDefEq.respectTransparency false in
                                  have q37 := fun (q1 : ShelfModel.Stage) => have q35 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard
                                    (Type _)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q4
                                    (@Transfer.tr_std q1 Type Prop) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q34 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → Prop)
                                    (q9 : Rep q7.stage p q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage)
                                    (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@otherSide._proof_1 I p) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ q8 q10 q9) :); have q12 := (@Transfer.Prog.models_push q7.stage
                                    ((_ : PUnit.{1}) × Type _) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) (otherSide p) (fun i => ⟨PUnit.unit, q2
                                    (q7.run i)⟩) (fun i i_1 => ¬q8 i i_1) q10 q11 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Subtype ρ.2) _ _ q12 :); have q32 := (fun (q14 : Reidx q7.stage)
                                    (q15 : (i : ShelfModel.Sample) → { i_1 // ¬q8 (q14.run i) i_1 }) (q16 : Rep q14.stage i q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q2
                                    (q7.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q3 q7) q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _
                                    (fun i => Prop) q17 (@Transfer.tr_std q14.stage Type Prop) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed Prop)) _ p _ (fun i => q8 (q14.run i)) q18
                                    (Rep.reidx q9 q14) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@otherSide._proof_1 I p) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ q17 (Rep.reidx q9 q14)) :);
                                    have q21 := (@Transfer.Prog.models_push q14.stage ((_ : PUnit.{1}) × Type _) (fun ρ => ρ.2 → Prop) (IPred I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard
                                    (Type _)) Transfer.Prog.empty I) (otherSide p) (fun i => ⟨PUnit.unit, q2 (q7.run (q14.run i))⟩) (fun i i_1 => ¬q8 (q14.run i) i_1) q17 q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ =>
                                    Subtype ρ.2) (ISub (otherSide p)) _ i _ q15 q21 q16 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@ival._proof_1 I (otherSide p) i) _ q22 :); have q24 := (@Transfer.Prog.models_push q14.stage
                                    ((ρ : (_ : (_ : PUnit.{1}) × Type _) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type _) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed Prop))
                                    (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I)
                                    (fixed Prop)) p) (ival i) (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run (q14.run i))⟩, Prop⟩, q8 (q14.run i)⟩) (fun i => (q15 i).val) q19 q23 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I
                                    (fixed Prop) p (ival i)) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval p (ival i)) _ (fun i => q8 (q14.run i) (q15 i).val)
                                    (@Transfer.Prog.models_empty q14.stage) q25 :); have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q26 :); have q30 := (fun (q28 : ShelfModel.Sample) => @q0 (q2 (q7.run (q14.run q28))) (q8
                                    (q14.run q28)) (q15 q28) :); have q31 := (Transfer.finish _ _ (Transfer.tr_not (ival i ∈ p) _ q27) q30 :); (Transfer.doneBase q14.stage _ q31 :) :); (Transfer.discharge _ _ (ISub
                                    (otherSide p)) _ _ q13 q32 :) :); (Transfer.discharge _ _ (IPred I) _ _ q6 q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type _) (Type _)) q35 :)
                                  exact Transfer.doneClose _ _ q37); clear I A p l r back y ey z ez i; intro I p i); exact i.property
    simp only [dif_neg h,ez]

theorem ival_cover {I : Obj} {R : I → Prop} (p : IPred I)
    (l : ∀ i : ISub p, R (ival i))
    (r : ∀ i : ISub (otherSide p), R (ival i)) :
    ∀ i, R i := by
  intro i
  by_cases h : i ∈ p
  · rw [←ival_isub _ h]; apply l
  · rw [←ival_isub _ (mem_other.mpr h)]; apply r

end OAI.NumberTheory.RankCircuits.NSA
