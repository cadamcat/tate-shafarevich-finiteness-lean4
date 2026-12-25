-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Engine.EntailLinear

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX
variable {s : AlphabetH} {G : Scale} {B : Budget G s}
  {a : Target s} {M : Market B} {g h k : Guard s}
variable {o : Obs G}

variable {I : NSA.Obj.{0}} (z : I ⟶ᵢ exprs a)

@[simp] theorem Expr.sum_bot : sum ⊥ z = 0 := by (suffices q0 : ∀ {s : Alphabet} {a : s.Target} {I : Type} (z : I → Alphabet.Expr s a), ∑ i ∈ ∅, z i = 0 from (by
                                                     set_option backward.isDefEq.respectTransparency false in
                                                     have q38 := fun (q1 : ShelfModel.Stage) => have q36 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q34 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → (q2
                                                       (q4.run i)).Target) (q6 : Rep q4.stage a q5) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run i))
                                                       (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) (targets s) _ a _ q5 q10 q6 :);
                                                       have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q11 :); have q32 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q4.stage I q7) =>
                                                       have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q7 (@Transfer.Prog.models_empty q4.stage) q8 :); have q13 := (Transfer.Prog.models_push _
                                                       (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (exprs a) _ (fun i => Alphabet.Expr (q2 (q4.run i)) (q5 i)) q9 q12 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                       ρ.1.2 → ρ.2) _ _ q13 :); have q30 := (fun (q15 : Reidx q4.stage) (q16 : (i : ShelfModel.Sample) → q7 (q15.run i) → Alphabet.Expr (q2 (q4.run (q15.run i))) (q5 (q15.run i)))
                                                       (q17 : Rep q15.stage z q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q7 (q15.run i)) (@Transfer.Prog.models_empty q15.stage)
                                                       (Rep.reidx q8 q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q15.run i))) q18 (Rep.reidx (Rep.reidx q3 q4) q15) :);
                                                       have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) (targets s) _ a _ (fun i => q5 (q15.run i)) q19 (Rep.reidx q6 q15) :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _
                                                       (@HFinset.instEmptyCollectionEl._proof_1 I) _ q18 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.1.2) (HFinset I) _ ⊥ _ (fun i => ∅) q20 q21 :);
                                                       have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → Alphabet.Expr ρ.1.1.2 ρ.1.2) (Arr I (exprs a)) _ z _ q16 q22 q17 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _
                                                       (@sum._proof_1 s a I ⊥ z) _ q23 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@instZeroExpr._proof_1 s a) _ (@Transfer.Prog.models_push _ _ _ _ _ a _ _
                                                       (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q4) q15)) (Rep.reidx q6 q15)) :); have q28 := (fun
                                                       (q26 : ShelfModel.Sample) => @q0 (q2 (q4.run (q15.run q26))) (q5 (q15.run q26)) (q7 (q15.run q26)) (q16 q26) :); have q29 := (Transfer.finish _ _ (Transfer.tr_eq _ _
                                                       (sum ⊥ z) _ _ _ q24 q25) q28 :); (Transfer.doneBase q15.stage _ q29 :) :); (Transfer.discharge _ _ (Arr I (exprs a)) _ _ q14 q30 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                       (@Transfer.tr_std q4.stage (Type 1) Type) q32 :) :); (Transfer.discharge _ _ (targets s) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                                       (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q36 :)
                                                     exact Transfer.doneClose _ _ q38); clear s a I z sum_bot; intro s a I z); simp

theorem Expr.sum_insert (t : HFinset I) (i) (n : i ∉ t) :
    sum (t ⊔ {i}) z = z i + sum t z := by
  classical
  rw [sup_comm]
  (suffices q0 : ∀ {I : Type} (t : Finset I), ∀ i ∉ t, ∀ {s : Alphabet} {a : s.Target} (z : I → Alphabet.Expr s a), ∑ i ∈ {i} ∪ t, z i = z i + ∑ i ∈ t, z i from (by
      set_option backward.isDefEq.respectTransparency false in
      let q24 := exprs a
      let q32 : (Obj.El (HFinset I)) := {i}
      have q74 := fun (q1 : ShelfModel.Stage) => have q72 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q70 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset (q2 (q4.run i))) (q6 : Rep q4.stage t q5) =>
        have q68 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run i))) (q9 : Rep q7.stage i q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q4.run
        (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ t _ (fun i => q5 (q7.run i)) q10 (Rep.reidx q6 q7) :);
        have q12 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q8 q11 q9 :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q12 :); have q66 := (fun (q14 : Reidx q7.stage) (q15 : ∀ (i : ShelfModel.Sample), q8
        (q14.run i) ∉ q5 (q7.run (q14.run i))) => have q64 := (fun (q16 : ShelfModel.Sample → Alphabet) (q17 : Rep q14.stage s q16) => have q62 := (fun (q18 : Reidx q14.stage) (q19 : (i : ShelfModel.Sample) → (q16 (q18.run i)).Target)
        (q20 : Rep q18.stage a q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q16 (q18.run i)) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx q17 q18) :);
        have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) (targets s) _ a _ q19 q21 q20 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q22 :); have q25 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q4) q7) q14) q18 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q4.run (q7.run (q14.run (q18.run i))))) (@Transfer.Prog.models_empty q18.stage) q25 :);
        have q27 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q24 _ (fun i => Alphabet.Expr (q16 (q18.run i)) (q19 i)) q26 q23 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q27 :); have q61 := (fun (q29 : Reidx q18.stage) (q30 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run (q14.run (q18.run (q29.run i))))) → Alphabet.Expr (q16 (q18.run (q29.run i))) (q19 (q29.run i)))
        (q31 : Rep q29.stage z q30) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q4.run (q7.run (q14.run (q18.run (q29.run i)))))) (@Transfer.Prog.models_empty q29.stage)
        (@Rep.reidx _ _ _ I _ q25 q29) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q16 (q18.run (q29.run i))) q33 (Rep.reidx (Rep.reidx q17 q18) q29) :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) (targets s) _ a _ (fun i => q19 (q29.run i)) q34 (Rep.reidx q20 q29) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) I _ i _ (fun i => q8 (q14.run (q18.run
        (q29.run i)))) q33 (@Rep.reidx _ I _ i _ (@Rep.reidx _ I _ i _ (@Rep.reidx _ I _ i q8 q9 q14) q18) q29) :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instSingletonEl._proof_1 I i) _ q36 :);
        have q38 := (@Transfer.Prog.models_push q29.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) q32 (fun i =>
        ⟨PUnit.unit, q2 (q4.run (q7.run (q14.run (q18.run (q29.run i)))))⟩) (fun i => {q8 (q14.run (q18.run (q29.run i)))}) q33 q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) (HFinset I) _ t _ (fun i => q5 (q7.run
        (q14.run (q18.run (q29.run i))))) q38 (@Rep.reidx _ _ _ t _ (@Rep.reidx _ _ _ t _ (@Rep.reidx _ _ _ t _ (Rep.reidx q6 q7) q14) q18) q29) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _
        (@HFinset.instUnionEl._proof_1 I q32 t) _ q39 :); have q41 := (@Transfer.Prog.models_push q29.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Alphabet) × ρ.2.Target) (fun ρ => Finset ρ.1.1.2) (HFinset I) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Alphabet) (fun ρ => ρ.2.Target) (targets s) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Alphabet) (fixed Alphabet) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty I) s) a) (q32 ⊔ t) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run (q14.run (q18.run (q29.run i)))))⟩, q16 (q18.run (q29.run i))⟩, q19 (q29.run i)⟩) (fun i => {q8 (q14.run (q18.run
        (q29.run i)))} ∪ q5 (q7.run (q14.run (q18.run (q29.run i))))) q35 q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → Alphabet.Expr ρ.1.1.2 ρ.1.2) (Arr I q24) _ z _ q30 q41 q31 :);
        have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@sum._proof_1 s a I (q32 ⊔ t) z) _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q24 _ (fun i => Alphabet.Expr (q16 (q18.run
        (q29.run i))) (q19 (q29.run i))) q33 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ a _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty q29.stage) (Rep.reidx
        (Rep.reidx q17 q18) q29)) (Rep.reidx q20 q29))) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I q24) _ z _ q30 q44 q31 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ (fun i => q8
        (q14.run (q18.run (q29.run i)))) q45 (@Rep.reidx _ I _ i _ (@Rep.reidx _ I _ i _ (@Rep.reidx _ I _ i q8 q9 q14) q18) q29) :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q24 z i) _ q46 :);
        have q48 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q16 (q18.run (q29.run i))) (@Transfer.Prog.models_empty q29.stage) (Rep.reidx (Rep.reidx q17 q18) q29) :);
        have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) (targets s) _ a _ (fun i => q19 (q29.run i)) q48 (Rep.reidx q20 q29) :); have q50 := (@Transfer.Prog.models_push q29.stage
        ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) q24 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
        (fixed Alphabet) Transfer.Prog.empty s) a) (ieval z i) (fun i => ⟨⟨PUnit.unit, q16 (q18.run (q29.run i))⟩, q19 (q29.run i)⟩) (fun i => q30 i (q8 (q14.run (q18.run (q29.run i))))) q49 q47 :); have q51 := (Transfer.Prog.models_push _
        (fun ρ => Finset ρ.1.1.2) (HFinset I) _ t _ (fun i => q5 (q7.run (q14.run (q18.run (q29.run i))))) q35 (@Rep.reidx _ _ _ t _ (@Rep.reidx _ _ _ t _ (@Rep.reidx _ _ _ t _ (Rep.reidx q6 q7) q14) q18) q29) :);
        have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → Alphabet.Expr ρ.1.1.2 ρ.1.2) (Arr I q24) _ z _ q30 q51 q31 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@sum._proof_1 s a I t z) _ q52 :);
        have q54 := (@Transfer.Prog.models_push q29.stage ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × Alphabet.Expr ρ.1.2 ρ.2) (fun ρ => Alphabet.Expr ρ.1.1.2 ρ.1.2) q24 (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) q24 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
        (fixed Alphabet) Transfer.Prog.empty s) a) (ieval z i)) (sum t z) (fun i => ⟨⟨⟨PUnit.unit, q16 (q18.run (q29.run i))⟩, q19 (q29.run i)⟩, q30 i (q8 (q14.run (q18.run (q29.run i))))⟩) (fun i => ∑ i_1 ∈ q5 (q7.run (q14.run (q18.run
        (q29.run i)))), q30 i i_1) q50 q53 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddExpr._proof_1 s a (ieval z i) (sum t z)) _ q54 :); have q56 := (Transfer.tr_eq _ _ (sum (q32 ⊔ t) z) _ _ _ q43 q55 :); have q59 := (fun
        (q57 : ShelfModel.Sample) => @q0 _ _ _ (q15 (q18.run (q29.run q57))) (q16 (q18.run (q29.run q57))) (q19 (q29.run q57)) (q30 q57) :); (Transfer.doneBase q29.stage _ (Transfer.finish _ _ q56 q59) :) :); (Transfer.discharge _ _
        (Arr I q24) _ _ q28 q61 :) :); (Transfer.discharge _ _ (targets s) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ q16 (@Transfer.Prog.models_empty _) q17)) q62 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14.stage (Type 2) Alphabet) q64 :) :); (Transfer.dischargeProof _ _ _ n _ (Transfer.tr_not _ _ q13) q66 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q4) q68 :) :);
        (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q70 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q72 :)
      exact Transfer.doneClose _ _ q74); clear s a I z sum_insert t i n; intro I t i n s a z)
  simp [n]

theorem Expr.sum_single (t : HFinset I) (i) (m : i ∈ t) (h : ∀ j, j ≠ i → z j = 0) :
    sum t z = z i := by
  (suffices q0 : ∀ {I : Type} (t : Finset I), ∀ i ∈ t, ∀ {s : Alphabet} {a : s.Target} (z : I → Alphabet.Expr s a), (∀ (j : I), ¬j = i → z j = 0) → ∑ i ∈ t, z i = z i from (by
      set_option backward.isDefEq.respectTransparency false in
      let q31 := Arr I (exprs a)
      have q84 := fun (q1 : ShelfModel.Stage) => have q82 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q80 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset (q2 (q4.run i))) (q6 : Rep q4.stage t q5) =>
        have q78 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run i))) (q9 : Rep q7.stage i q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q4.run
        (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ t _ (fun i => q5 (q7.run i)) q10 (Rep.reidx q6 q7) :);
        have q12 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q8 q11 q9 :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q12 :); have q77 := (fun (q14 : Reidx q7.stage) (q15 : ∀ (i : ShelfModel.Sample), q8
        (q14.run i) ∈ q5 (q7.run (q14.run i))) => have q75 := (fun (q16 : ShelfModel.Sample → Alphabet) (q17 : Rep q14.stage s q16) => have q73 := (fun (q18 : Reidx q14.stage) (q19 : (i : ShelfModel.Sample) → (q16 (q18.run i)).Target)
        (q20 : Rep q18.stage a q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q16 (q18.run i)) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx q17 q18) :);
        have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) (targets s) _ a _ q19 q21 q20 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q22 :); have q24 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q4) q7) q14) q18 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q4.run (q7.run (q14.run (q18.run i))))) (@Transfer.Prog.models_empty q18.stage) q24 :);
        have q26 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (exprs a) _ (fun i => Alphabet.Expr (q16 (q18.run i)) (q19 i)) q25 q23 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q26 :); have q72 := (fun (q28 : Reidx q18.stage) (q29 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run (q14.run (q18.run (q28.run i))))) → Alphabet.Expr (q16 (q18.run (q28.run i))) (q19 (q28.run i)))
        (q30 : Rep q28.stage z q29) => have q49 := (fun (q32 : Obj.El I) (q33 : Reidx q28.stage) (q34 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run (q14.run (q18.run (q28.run (q33.run i))))))) (q35 : Rep q33.stage q32 q34) =>
        have q36 := (Rep.reidx (@Rep.reidx _ I _ i _ (@Rep.reidx _ I _ i _ (@Rep.reidx _ I _ i q8 q9 q14) q18) q28) q33 :); have q37 := (Transfer.tr_not _ _ (Transfer.tr_eq _ _ _ _ _ _ q35 q36) :); have q38 := (Rep.reidx (Rep.reidx
        (Rep.reidx q17 q18) q28) q33 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q16 (q18.run (q28.run (q33.run i)))) (@Transfer.Prog.models_empty q33.stage) q38 :);
        have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) (targets s) _ a _ (fun i => q19 (q28.run (q33.run i))) q39 (Rep.reidx (Rep.reidx q20 q28) q33) :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Alphabet.Expr ρ.1.2 ρ.2) _ _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q4.run (q7.run (q14.run (q18.run (q28.run (q33.run i)))))))
        (@Transfer.Prog.models_empty q33.stage) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ q24 q28) q33) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (exprs a) _ (fun i => Alphabet.Expr
        (q16 (q18.run (q28.run (q33.run i)))) (q19 (q28.run (q33.run i)))) q42 q41 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q31 _ z _ (fun i => q29 (q33.run i)) q43 (@Rep.reidx _ q31 _ z q29 q30 q33) :);
        have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q32 _ q34 q44 q35 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (exprs a) z q32) _ q45 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instZeroExpr._proof_1 s a) _ q40 :); (Transfer.tr_arrow _ _ _ _ q37 (Transfer.tr_eq _ _ (ieval z q32) _ _ _ q46 q47) :) :); have q50 := (Transfer.tr_all _ _ (fun j => j ≠ i → ieval z j = 0) (fun i j => ¬j = q8 (q14.run (q18.run
        (q28.run i))) → q29 i j = 0) (@Rep.reidx _ _ _ I _ q24 q28) q49 :); have q71 := (fun (q51 : Reidx q28.stage) (q52 : ∀ (i : ShelfModel.Sample) (j : q2 (q4.run (q7.run (q14.run (q18.run (q28.run (q51.run i))))))), ¬j = q8 (q14.run
        (q18.run (q28.run (q51.run i)))) → q29 (q51.run i) j = 0) => have q53 := (Rep.reidx (Rep.reidx (Rep.reidx q17 q18) q28) q51 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2
        (q4.run (q7.run (q14.run (q18.run (q28.run (q51.run i))))))) (@Transfer.Prog.models_empty q51.stage) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ q24 q28) q51) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
        (fixed Alphabet) _ s _ (fun i => q16 (q18.run (q28.run (q51.run i)))) q54 q53 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) (targets s) _ a _ (fun i => q19 (q28.run (q51.run i))) q55 (Rep.reidx
        (Rep.reidx q20 q28) q51) :); have q57 := (Rep.reidx (@Rep.reidx _ _ _ t _ (@Rep.reidx _ _ _ t _ (@Rep.reidx _ _ _ t _ (Rep.reidx q6 q7) q14) q18) q28) q51 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.1.2)
        (HFinset I) _ t _ (fun i => q5 (q7.run (q14.run (q18.run (q28.run (q51.run i)))))) q56 q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → Alphabet.Expr ρ.1.1.2 ρ.1.2) q31 _ z _ (fun i => q29 (q51.run i)) q58
        (@Rep.reidx _ q31 _ z q29 q30 q51) :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (@sum._proof_1 s a I t z) _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (exprs a) _
        (fun i => Alphabet.Expr (q16 (q18.run (q28.run (q51.run i)))) (q19 (q28.run (q51.run i)))) q54 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ a _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _
        (@Transfer.Prog.models_empty q51.stage) q53) (Rep.reidx (Rep.reidx q20 q28) q51))) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q31 _ z _ (fun i => q29 (q51.run i)) q61 (@Rep.reidx _ q31 _ z q29 q30 q51) :);
        have q63 := (Rep.reidx (@Rep.reidx _ I _ i _ (@Rep.reidx _ I _ i _ (@Rep.reidx _ I _ i q8 q9 q14) q18) q28) q51 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ (fun i => q8 (q14.run (q18.run (q28.run
        (q51.run i))))) q62 q63 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (exprs a) z i) _ q64 :); have q66 := (Transfer.tr_eq _ _ (sum t z) (ieval z i) _ _ q60 q65 :); have q69 := (fun
        (q67 : ShelfModel.Sample) => q0 _ _ (q15 (q18.run (q28.run (q51.run q67)))) _ (q52 q67) :); (Transfer.doneBase q51.stage _ (Transfer.finish _ _ q66 q69) :) :); (Transfer.dischargeProof _ _ _ h _ q50 q71 :) :);
        (Transfer.discharge _ _ q31 _ _ q27 q72 :) :); (Transfer.discharge _ _ (targets s) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ q16 (@Transfer.Prog.models_empty _) q17)) q73 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14.stage (Type 2) Alphabet) q75 :) :); (Transfer.dischargeProof _ _ _ m _ q13 q77 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q4) q78 :) :); (Transfer.discharge _ _
        (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q80 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q82 :)
      exact Transfer.doneClose _ _ q84); clear s a I z sum_single t i m h; intro I t i m s a z h)
  exact Finset.sum_eq_single_of_mem _ m fun j _ => h j

namespace Market.Knows

variable {r : Sensor a} {x y : Expr a} {d : ℝˢ}

/-- Adding a known value doesn't change the cost of a test (up to `o`-vanishing). -/
theorem cost_add (p : M.Knows o g {see r d x}) (hy : B.Good y) :
    o.Vanish (M.cost (g ⊔ {see r d (x+y)}) - M.cost (g ⊔ {see r d y})) := by
  have l := p.left.sup (Budget.see_ok p.sense p.offset (p.good.add hy))
  have r := p.left.sup (Budget.see_ok p.sense p.offset hy)
  apply reciprocal
  · refine (of_le l le_sup_left).both ?_
    simpa using (of_le l le_sup_right).sub (p.up l le_sup_left)
  · exact (of_le r le_sup_left).both ((p.up r le_sup_left).add (of_le r le_sup_right))

/-- Can add known values even for `o`-small arity. Telescope prices along partial sums. -/
theorem sum [o.q.Small I] (hg : B.Ok g) (hr : B.sense r) (md : G.Mod d)
    (t : HFinset I) (p : ∀ i, M.Knows o g {see r d (z i)}) :
    M.Knows o g {see r d (Expr.sum t z)} := by
  have := o.small I
  have good (s) := B.good_sum s z (fun i => (p i).good)
  have ok (s) := Budget.see_ok hr md (good s)
  refine ⟨hg,ok t,?_⟩
  have e := sweepAny (law := by exact fun I_1 => plot_fun (α := fun i => Obj.El (HFinset I)) (β := fun i x => x ≤ t → Scale.R G) fun J r_1 x a_1 => plot_fun (α := fun i => x i ≤ t) (β := fun i x => Scale.R G) fun J_1 r_2 x_1 a_2 => Plot.app
                                  (α := fun i => Budget.Ok B (g ⊔ {see r d (Expr.sum (x (ieval r_2 i)) z)})) (β := fun i x => Scale.R G) (Plot.app (α := fun i => Guard s) (β := fun i x => Budget.Ok B x → Scale.R G) (legal_pay M J_1)
    (x := fun i => g ⊔ {see r d (Expr.sum (x (ieval r_2 i)) z)}) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type 1) × Finset ρ.2) × Finset ρ.1.2) (fun ρ => Finset ρ.1.1.2) (fun ρ => Union.union (self := @Finset.instUnion _
    fun a b => Classical.propDecidable (a = b)) ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type 1) × Finset ρ.2) (fun ρ => Finset ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2)
    (HFinset (claims s)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty (claims s)) g) J_1) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type 1) × ρ.2) (fun ρ => Finset ρ.1.2) (fun ρ =>
    {ρ.2}) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type 1) (fun ρ => ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty (claims s)) J_1) (Transfer.Prog.plot_read
    ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Target ρ.2) × Alphabet.Sensor ρ.1.2 ρ.2) × ℝ) × Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (fun ρ => Alphabet.Claim ρ.1.1.1.1.2) (fun ρ =>
    { target := ρ.1.1.1.2, sensor := ρ.1.1.2, offset := ρ.1.2, expr := ρ.2 }) (Transfer.Prog.plot_push ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Target ρ.2) × Alphabet.Sensor ρ.1.2 ρ.2) × ℝ) (fun ρ =>
    Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (legal_auto (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Target ρ.2) × Alphabet.Sensor ρ.1.2 ρ.2) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
    ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Target ρ.2) (fun ρ => Alphabet.Sensor ρ.1.2 ρ.2) (sensors a) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Target ρ.2) (targets s)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) a) r) d) J_1) (Transfer.Prog.plot_read
    ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Alphabet) × Alphabet.Target ρ.2) × Finset ρ.1.1.2) × (ρ.1.1.1.2 → Alphabet.Expr ρ.1.1.2 ρ.1.2)) (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (fun ρ => ∑ i ∈ ρ.1.2, ρ.2 i)
    (Transfer.Prog.plot_push ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Alphabet) × Alphabet.Target ρ.2) × Finset ρ.1.1.2) (fun ρ => ρ.1.1.1.2 → Alphabet.Expr ρ.1.1.2 ρ.1.2) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Alphabet) × Alphabet.Target ρ.2) (fun ρ => Finset ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Alphabet) (fun ρ => Alphabet.Target ρ.2) (targets s) (Transfer.Prog.push
    ((_ : PUnit.{1}) × Type) (fun ρ => Alphabet) (fixed Alphabet)
                                  (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                     (GermKit.U.standard Type) Transfer.Prog.empty I) s) a) J_1) (Plot.app (α := fun i => Obj.El ↑J) (β := fun i x => Obj.El (HFinset I)) (T := internalSpace Dyn) (f := fun x_2 => x) (Plot.asLegal (α := fun i => Obj.El (HFinset I)) ‹Plot (α := fun i => Obj.El (HFinset I)) (S := internalSpace Dyn) x› J_1) (Plot.app (α := fun i => Obj.El ↑J_1) (β := fun i x => Obj.El ↑J) (legal_ieval_const r_2 J_1) (plot_id J_1)))) (legal_auto z J_1)))))))))) (x := fun i => Budget.Ok.sup hg (ok (x (ieval r_2 i)))) (plot_proof (p := fun i => Budget.Ok B (g ⊔ {see r d (Expr.sum (x (ieval r_2 i)) z)})) fun i => Budget.Ok.sup hg (ok (x (ieval r_2 i))))) o t inferInstance
    (fun s _ => M.pay (g ⊔ {see r d (Expr.sum s z)}) (hg.sup (ok s))) (by
      intro s _ i _ n
      unfold pay
      rw [Expr.sum_insert _ _ _ n]
      exact (p i).cost_add (good s))
  unfold pay at e
  rw [Expr.sum_bot,(null hg hr md).exactTop] at e
  exact e
