-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.NSA.RSumMore

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open Classical

variable {I J : NSA.Obj} {G : Scale}

scoped instance : SemilatticeSup (HFinset I) where
  le := (· ⊆ ·)
  le_refl := fun _ _ => id
  le_trans := fun _ _ _ h k _ m => k (h m)
  le_antisymm := fun _ _ h k => HFinset.ext fun _ => ⟨fun m => h m,fun m => k m⟩
  sup := (· ∪ ·)
  le_sup_left := fun _ _ _ h => HFinset.mem_union.mpr (.inl h)
  le_sup_right := fun _ _ _ h => HFinset.mem_union.mpr (.inr h)
  sup_le := fun _ _ _ h k _ m => (HFinset.mem_union.mp m).elim (fun n => h n) (fun n => k n)

scoped instance : OrderBot (HFinset I) where
  bot := ∅
  bot_le := by (suffices q0 : ∀ {I : Type _} (a : Finset I) ⦃i : I⦄, Membership.mem (γ := Finset I) ∅ i → i ∈ a from (by
                   set_option backward.isDefEq.respectTransparency false in
                   have q30 := fun (q1 : ShelfModel.Stage) => have q28 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 I q2) => have q22 := (fun (q4 : Obj.El (HFinset I)) (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Finset (q2
                     (q5.run i))) (q7 : Rep q5.stage q4 q6) => have q20 := (fun (q8 : Obj.El I) (q9 : Reidx q5.stage) (q10 : (i : ShelfModel.Sample) → q2 (q5.run (q9.run i))) (q11 : Rep q9.stage q8 q10) =>
                     have q12 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q2 (q5.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q5) q9) :);
                     have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instEmptyCollectionEl._proof_1 I) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ ∅ _ (fun i => ∅) q12 q13 :);
                     have q15 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q8 _ q10 q14 q11 :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ =>
                     Finset ρ.2) (HFinset I) _ q4 _ (fun i => q6 (q9.run i)) q12 (Rep.reidx q7 q9) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q8 _ q10 q17 q11 :); have q19 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                     ρ.2 ∈ ρ.1.2) _ _ q18 :); (Transfer.tr_arrow _ _ _ _ q16 q19 :) :); (Transfer.tr_all _ _ (fun ⦃i : Obj.El I⦄ => Membership.mem (γ := Obj.El (HFinset I)) ∅ i → i ∈ q4) (fun (i : ShelfModel.Sample) ⦃i_1 : q2 (q5.run i)⦄ =>
                     Membership.mem (γ := Finset (q2 (q5.run i))) ∅ i_1 → i_1 ∈ q6 i) (Rep.reidx q3 q5) q20 :) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ q2
                     (@Transfer.Prog.models_empty q1) q3 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q23 :); have q25 := (Transfer.tr_all (HFinset I) _ (fun a => ∅ ≤ a) (fun (i : ShelfModel.Sample) (a : Finset
                     (q2 i)) => ∀ ⦃i_1 : q2 i⦄, Membership.mem (γ := Finset (q2 i)) ∅ i_1 → i_1 ∈ a) q24 q22 :); have q27 := (Transfer.finish _ _ q25 (fun (q26 : ShelfModel.Sample) => @q0 (q2 q26)) :); (Transfer.doneBase q1 _ q27 :) :);
                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (_ + 1)) (Type _)) q28 :)
                   exact Transfer.doneClose _ _ q30); clear I instOrderBotElHFinset; intro I); intro; exact Finset.empty_subset _

@[simp] theorem mem_sup {i : I} {A B : HFinset I} :
    i ∈ A ⊔ B ↔ i ∈ A ∨ i ∈ B := HFinset.mem_union

@[simp] theorem notMem_bot {i : I} : i ∉ (⊥ : HFinset I) := by (suffices q0 : ∀ {x3 : Type u_1}, ∀ {x4 : x3}, @Not (@Membership.mem x3 (Finset x3) _ ∅ x4) from (by
                                                                   set_option backward.isDefEq.respectTransparency false in
                                                                   have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q15 := (fun (q4 : Reidx q1)
                                                                     (q5 : (i : ShelfModel.Sample) → q2 (q4.run i)) (q6 : Rep q4.stage i q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
                                                                     (Type u_1)) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                     (@HFinset.instEmptyCollectionEl._proof_1 I) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ ⊥ _ (fun i => ∅) q7 q8 :);
                                                                     have q10 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q5 q9 q6 :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q10 :); have q13 := (fun
                                                                     (q12 : ShelfModel.Sample) => @q0 (q2 (q4.run q12)) (q5 q12) :); have q14 := (Transfer.finish _ _ (Transfer.tr_not _ _ q11) q13 :); (Transfer.doneBase q4.stage _ q14 :) :);
                                                                     (Transfer.discharge _ _ _ _ _ q3 q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q16 :)
                                                                   exact Transfer.doneClose _ _ q18); clear I notMem_bot i; intro I i); simp

theorem only_iff {i : I} {A : HFinset I} : {i} ≤ A ↔ i ∈ A := by
  (suffices q0 : ∀ {I : Type u_1} {i : I} {A : Finset I}, (∀ ⦃i_1 : I⦄, Membership.mem (γ := Finset I) {i} i_1 → i_1 ∈ A) ↔ i ∈ A from (by
      set_option backward.isDefEq.respectTransparency false in
      have q37 := fun (q1 : ShelfModel.Stage) => have q35 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q34 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2 (q4.run i)) (q6 : Rep q4.stage i q5) =>
        have q32 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Finset (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage A q8) => have q22 := (fun (q10 : Obj.El I) (q11 : Reidx q7.stage) (q12 : (i : ShelfModel.Sample) → q2 (q4.run
        (q7.run (q11.run i)))) (q13 : Rep q11.stage q10 q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run (q7.run (q11.run i))))
        (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q11) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instSingletonEl._proof_1 I i) _ (@Transfer.Prog.models_push _ _ _ I _ i _ _ q14
        (@Rep.reidx _ I _ i _ (@Rep.reidx _ I _ i q5 q6 q7) q11)) :); have q16 := (@Transfer.Prog.models_push q11.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1)
        (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) ({i}) (fun i => ⟨PUnit.unit, q2 (q4.run (q7.run (q11.run i)))⟩) (fun i => {q5 (q7.run (q11.run i))}) q14 q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2) I _ q10 _ q12 q16 q13 :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ A _ (fun i => q8 (q11.run i)) q14
        (Rep.reidx q9 q11) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q10 _ q12 q19 q13 :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q20 :); (Transfer.tr_arrow _ _ _ _ q18 q21 :) :);
        have q23 := (Transfer.tr_all _ _ (fun ⦃i_1 : Obj.El I⦄ => Membership.mem (γ := Obj.El (HFinset I)) {i} i_1 → i_1 ∈ A) (fun (i : ShelfModel.Sample) ⦃i_1 : q2 (q4.run (q7.run i))⦄ => Membership.mem (γ := Finset (q2 (q4.run
        (q7.run i)))) {q5 (q7.run i)} i_1 → i_1 ∈ q8 i) (Rep.reidx (Rep.reidx q3 q4) q7) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run (q7.run i)))
        (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ A _ q8 q24 q9 :); have q26 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2) I _ i _ (fun i => q5 (q7.run i)) q25 (Rep.reidx q6 q7) :); have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q26 :); have q30 := (fun (q28 : ShelfModel.Sample) => @q0 (q2 (q4.run (q7.run q28))) (q5
        (q7.run q28)) (q8 q28) :); have q31 := (Transfer.finish _ _ (Transfer.tr_iff _ _ _ _ q23 q27) q30 :); (Transfer.doneBase q7.stage _ q31 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ I q2 q3 q4))) q32 :) :); (Transfer.discharge _ _ _ _ _ q3 q34 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q35 :)
      exact Transfer.doneClose _ _ q37); clear I only_iff i A; intro I i A); exact Finset.singleton_subset_iff

/-- Take union over given index set. -/
def splice (s : HFinset I) (f : I ⟶ᵢ HFinset J) : HFinset J := Transfer.Prog.read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Finset (delta% (delta% ρ.1).2)) × ((delta% (delta% (delta% ρ.1).1).2) → Finset (delta% (delta% ρ.1).2)))
  (fun ρ => Finset (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Finset.biUnion (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Finset (delta% (delta% ρ.1).2)) (fun ρ =>
  (delta% (delta% (delta% ρ.1).1).2) → Finset (delta% (delta% ρ.1).2)) (Arr I (HFinset J)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type _) × Type _) (fun ρ => Finset (delta% (delta% ρ.1).2)) (HFinset I) (Transfer.Prog.push
  ((_ : PUnit.{1}) × Type _) (fun ρ => Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) J) s) f) (HFinset J) (by
                                                                   (set_option backward.isDefEq.respectTransparency false in
                                                                    have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 I q2) => have q28 := (fun (q4 : Reidx q1)
                                                                      (q5 : (i : ShelfModel.Sample) → Finset (q2 (q4.run i))) (q6 : Rep q4.stage s q5) => have q7 := (@Transfer.tr_std q4.stage (Type (_ + 1)) (Type _) :);
                                                                      have q10 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                                                      (Rep.reidx q3 q4) :); have q27 := (fun (q8 : ShelfModel.Sample → Type _) (q9 : Rep q4.stage J q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type _)
                                                                      (GermKit.U.standard (Type _)) _ J _ q8 (@Transfer.Prog.models_empty q4.stage) q9 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q11 :);
                                                                      have q13 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ (HFinset J) _ (fun i => Finset (q8 i)) q10 q12 :);
                                                                      have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q25 := (fun (q15 : Reidx q4.stage) (q16 : (i : ShelfModel.Sample) → q2 (q4.run
                                                                      (q15.run i)) → Finset (q8 (q15.run i))) (q17 : Rep q15.stage f q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _
                                                                      (fun i => q2 (q4.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q4) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                      Type _) (GermKit.U.standard (Type _)) _ J _ (fun i => q8 (q15.run i)) q18 (Rep.reidx q9 q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2)
                                                                      (HFinset I) _ s _ (fun i => q5 (q15.run i)) q19 (Rep.reidx q6 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → Finset ρ.1.2) (Arr I
                                                                      (HFinset J)) _ f _ q16 q20 q17 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ J _ (fun i => q8 (q15.run i))
                                                                      (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q9 q15) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q22 :);
                                                                      have q24 := (@Transfer.Prog.fits q15.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Finset ρ.1.2) × (ρ.1.1.2 → Finset ρ.1.2)) (fun ρ => Finset ρ.1.1.2)
                                                                      (fun ρ => Finset.biUnion ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type _) × Type _) × Finset ρ.1.2) (fun ρ => ρ.1.1.2 → Finset ρ.1.2) (Arr I
                                                                      (HFinset J)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type _) × Type _) (fun ρ => Finset ρ.1.2) (HFinset I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ =>
                                                                      Type _) (GermKit.U.standard (Type _)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) J) s) f) (HFinset J) (fun i =>
                                                                      ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q15.run i))⟩, q8 (q15.run i)⟩, q5 (q15.run i)⟩, q16 i⟩) q21 q23 :); (Transfer.doneBase q15.stage _ q24 :) :); (Transfer.discharge _ _ (Arr I
                                                                      (HFinset J)) _ _ q14 q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ q7 q27 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                                                      (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q28 :) :);
                                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (_ + 1)) (Type _)) q30 :)
                                                                    exact Transfer.doneClose _ _ q32))

@[simp] theorem mem_splice {s : HFinset I} {f : I ⟶ᵢ HFinset J} {j} :
    j ∈ splice s f ↔ ∃ i ∈ s, j ∈ f i := by (suffices q0 : ∀ {J : Type u_2} {I : Type u_1} {s : Finset I} {f : I → Finset J} {j : J}, j ∈ Finset.biUnion s f ↔ ∃ i ∈ s, j ∈ f i from (by
                                                set_option backward.isDefEq.respectTransparency false in
                                                let q10 := HFinset J
                                                let q16 := Arr I q10
                                                have q51 := fun (q21 : ShelfModel.Stage) => have q49 := (fun (q22 : ShelfModel.Sample → Type u_1) (q23 : Rep q21 I q22) => have q47 := (fun (q24 : Reidx q21)
                                                  (q25 : (i : ShelfModel.Sample) → Finset (q22 (q24.run i))) (q26 : Rep q24.stage s q25) => have q27 := (@Transfer.tr_std q24.stage (Type (u_2 + 1)) (Type u_2) :);
                                                  have q30 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q22 (q24.run i)) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx q23 q24) :);
                                                  have q46 := (fun (q28 : ShelfModel.Sample → Type u_2) (q29 : Rep q24.stage J q28) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ q28
                                                  (@Transfer.Prog.models_empty q24.stage) q29 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type u_2)
                                                  (GermKit.U.standard (Type u_2)) _ q10 _ (fun i => Finset (q28 i)) q30 q32 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q33 :); have q45 := (fun
                                                  (q35 : Reidx q24.stage) (q36 : (i : ShelfModel.Sample) → q22 (q24.run (q35.run i)) → Finset (q28 (q35.run i))) (q37 : Rep q35.stage f q36) => have q38 := (Transfer.Prog.models_push _
                                                  (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q22 (q24.run (q35.run i))) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx (Rep.reidx q23 q24) q35) :);
                                                  have q39 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q28 (q35.run i)) q38 (Rep.reidx q29 q35) :);
                                                  have q40 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) (HFinset I) _ s _ (fun i => q25 (q35.run i)) q39 (Rep.reidx q26 q35) :); have q41 := (Transfer.Prog.models_push _ (fun ρ =>
                                                  ρ.1.1.2 → Finset ρ.1.2) q16 _ f _ q36 q40 q37 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q28 (q35.run i))
                                                  (@Transfer.Prog.models_empty q35.stage) (Rep.reidx q29 q35) :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q42 :); have q44 := (@Transfer.Prog.fits q35.stage
                                                  ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type u_2) × Finset ρ.1.2) × (ρ.1.1.2 → Finset ρ.1.2)) (fun ρ => Finset ρ.1.1.2) (fun ρ => Finset.biUnion ρ.1.2 ρ.2) (Transfer.Prog.push
                                                  ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type u_2) × Finset ρ.1.2) (fun ρ => ρ.1.1.2 → Finset ρ.1.2) q16 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Type u_2) (fun ρ =>
                                                  Finset ρ.1.2) (HFinset I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1)
                                                  (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) J) s) f) q10 (fun i => ⟨⟨⟨⟨PUnit.unit, q22 (q24.run (q35.run i))⟩, q28 (q35.run i)⟩, q25 (q35.run i)⟩, q36 i⟩) q41 q43 :);
                                                  (Transfer.doneBase q35.stage _ q44 :) :); (Transfer.discharge _ _ q16 _ _ q34 q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ q27 q46 :) :); (Transfer.discharge _ _ (HFinset I) _ _
                                                  (@Transfer.Prog.rep_readType q21 _ _ _ _ (@Transfer.Prog.models_push q21 (PUnit.{1}) _ _ _ I _ q22 (@Transfer.Prog.models_empty q21) q23)) q47 :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 (Type (u_1 + 1)) (Type u_1)) q49 :)
                                                have q93 := fun (q1 : ShelfModel.Stage) => have q91 := (fun (q2 : ShelfModel.Sample → Type u_2) (q3 : Rep q1 J q2) => have q89 := (fun (q4 : ShelfModel.Sample → Type u_1) (q5 : Rep q1 I q4) =>
                                                  have q87 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Finset (q4 (q6.run i))) (q8 : Rep q6.stage s q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
                                                  (GermKit.U.standard (Type u_1)) _ I _ (fun i => q4 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q5 q6) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type u_2)
                                                  (GermKit.U.standard (Type u_2)) _ q10 _ (fun i => Finset (q2 (q6.run i))) q9 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _
                                                  (@Transfer.Prog.models_empty q6.stage) (@Rep.reidx q1 _ _ J q2 q3 q6))) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q86 := (fun
                                                  (q13 : Reidx q6.stage) (q14 : (i : ShelfModel.Sample) → q4 (q6.run (q13.run i)) → Finset (q2 (q6.run (q13.run i)))) (q15 : Rep q13.stage f q14) => have q84 := (fun (q17 : Reidx q13.stage)
                                                  (q18 : (i : ShelfModel.Sample) → q2 (q6.run (q13.run (q17.run i)))) (q19 : Rep q17.stage j q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard
                                                  (Type u_2)) _ J _ (fun i => q2 (q6.run (q13.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q13) q17) :);
                                                  have q52 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q4 (q6.run (q13.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage)
                                                  (Rep.reidx (Rep.reidx (Rep.reidx q5 q6) q13) q17) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q2 (q6.run (q13.run
                                                  (q17.run i)))) q52 (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q13) q17) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) (HFinset I) _ s _ (fun i => q7 (q13.run
                                                  (q17.run i))) q53 (Rep.reidx (Rep.reidx q8 q13) q17) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → Finset ρ.1.2) q16 _ f _ (fun i => q14 (q17.run i)) q54
                                                  (@Rep.reidx _ q16 _ f q14 q15 q17) :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q51) _ q55 :); have q57 := (@Transfer.Prog.models_push q17.stage
                                                  ((_ : PUnit.{1}) × Type u_2) (fun ρ => Finset ρ.2) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) Transfer.Prog.empty J) (splice s f) (fun i =>
                                                  ⟨PUnit.unit, q2 (q6.run (q13.run (q17.run i)))⟩) (fun i => Finset.biUnion (q7 (q13.run (q17.run i))) (q14 (q17.run i))) q20 q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ =>
                                                  ρ.1.2) J _ j _ q18 q57 q19 :); have q59 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q58 :); have q78 := (fun (q60 : Obj.El I) (q61 : Reidx q17.stage)
                                                  (q62 : (i : ShelfModel.Sample) → q4 (q6.run (q13.run (q17.run (q61.run i))))) (q63 : Rep q61.stage q60 q62) => have q64 := (Rep.reidx (Rep.reidx (Rep.reidx
                                                  (Rep.reidx q5 q6) q13) q17) q61 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q4 (q6.run (q13.run (q17.run (q61.run i)))))
                                                  (@Transfer.Prog.models_empty q61.stage) q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ (fun i => q7 (q13.run (q17.run (q61.run i)))) q65 (Rep.reidx
                                                  (Rep.reidx (Rep.reidx q8 q13) q17) q61) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q60 _ q62 q66 q63 :); have q68 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                  ρ.2 ∈ ρ.1.2) _ _ q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ q10 _ (fun i => Finset (q2 (q6.run (q13.run (q17.run
                                                  (q61.run i)))))) q65 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty q61.stage) (@Rep.reidx _ _ _ J _ (Rep.reidx
                                                  (Rep.reidx (Rep.reidx q3 q6) q13) q17) q61))) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q16 _ f _ (fun i => q14 (q17.run (q61.run i))) q69 (@Rep.reidx _ q16 _ f _
                                                  (@Rep.reidx _ q16 _ f q14 q15 q17) q61) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q60 _ q62 q70 q63 :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _
                                                  (@ieval._proof_1 I q10 f q60) _ q71 :); have q73 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q13) q17) q61 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type u_2)
                                                  (GermKit.U.standard (Type u_2)) _ J _ (fun i => q2 (q6.run (q13.run (q17.run (q61.run i))))) (@Transfer.Prog.models_empty q61.stage) q73 :); have q75 := (@Transfer.Prog.models_push q61.stage
                                                  ((_ : PUnit.{1}) × Type u_2) (fun ρ => Finset ρ.2) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) Transfer.Prog.empty J) (ieval f q60) (fun i =>
                                                  ⟨PUnit.unit, q2 (q6.run (q13.run (q17.run (q61.run i))))⟩) (fun i => q14 (q17.run (q61.run i)) (q62 i)) q74 q72 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ j _
                                                  (fun i => q18 (q61.run i)) q75 (Rep.reidx q19 q61) :); have q77 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q76 :); (Transfer.tr_and _ _ _ _ q68 q77 :) :);
                                                  have q79 := (@Transfer.tr_ex q17.stage I (fun i => q4 (q6.run (q13.run (q17.run i)))) (fun i => i ∈ s ∧ j ∈ ieval f i) (fun i i_1 => i_1 ∈ q7 (q13.run (q17.run i)) ∧ q18 i ∈ q14
                                                  (q17.run i) i_1) (Rep.reidx (Rep.reidx (Rep.reidx q5 q6) q13) q17) q78 :); have q82 := (fun (q80 : ShelfModel.Sample) => @q0 (q2 (q6.run (q13.run (q17.run q80)))) (q4 (q6.run (q13.run
                                                  (q17.run q80)))) (q7 (q13.run (q17.run q80))) (q14 (q17.run q80)) (q18 q80) :); have q83 := (Transfer.finish _ _ (Transfer.tr_iff _ _ _ _ q59 q79) q82 :);
                                                  (Transfer.doneBase q17.stage _ q83 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q6) q13) q84 :) :); (Transfer.discharge _ _ q16 _ _ q12 q86 :) :); (Transfer.discharge _ _
                                                  (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q4 (@Transfer.Prog.models_empty q1) q5)) q87 :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q89 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_2 + 1)) (Type u_2)) q91 :)
                                                exact Transfer.doneClose _ _ q93); clear I J mem_splice s f j; intro J I s f j); simp

/-- Transport a size bound via cardinal comparison. -/
theorem light_of_card {A : HFinset I} {B : HFinset J}
    (hb : G.Light B) (h : HFinset.card A ≤ HFinset.card B) : G.Light A := by
  have : (HFinset.card A : ℝˢ) ≤ HFinset.card B := by (suffices q0 : ∀ {I : Type u_1} {A : Finset I} {J : Type u_2} {B : Finset J}, Finset.card A ≤ Finset.card B → LE.le (α := ℝ) (Nat.cast (Finset.card A)) (Nat.cast (Finset.card B)) from
                                                         (by
                                                          set_option backward.isDefEq.respectTransparency false in
                                                          have q24 := @hnatCast._proof_1 ℝ Real.instNatCast (HFinset.card A)
                                                          have q28 := @hnatCast._proof_1 ℝ Real.instNatCast (HFinset.card B)
                                                          have q43 := fun (q1 : ShelfModel.Stage) => have q41 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q39 := (fun (q4 : Reidx q1)
                                                            (q5 : (i : ShelfModel.Sample) → Finset (q2 (q4.run i))) (q6 : Rep q4.stage A q5) => have q7 := (@Transfer.tr_std q4.stage (Type (u_2 + 1)) (Type u_2) :); have q38 := (fun
                                                            (q8 : ShelfModel.Sample → Type u_2) (q9 : Rep q4.stage J q8) => have q36 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Finset (q8 (q10.run i)))
                                                            (q12 : Rep q10.stage B q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run (q10.run i)))
                                                            (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ A _ (fun i => q5
                                                            (q10.run i)) q13 (Rep.reidx q6 q10) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 I A) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                            (fixed ℕ) _ (HFinset.card A) _ (fun i => Finset.card (q5 (q10.run i))) (@Transfer.Prog.models_empty q10.stage) q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type u_2)
                                                            (GermKit.U.standard (Type u_2)) _ J _ (fun i => q8 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q9 q10) :); have q18 := (Transfer.Prog.models_push _ (fun ρ =>
                                                            Finset ρ.2) (HFinset J) _ B _ q11 q17 q12 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 J B) _ q18 :); have q20 := (Transfer.Prog.models_push _
                                                            (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card B) _ (fun i => Finset.card (q11 i)) q16 q19 :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q20 :); have q35 := (fun
                                                            (q22 : Reidx q10.stage) (q23 : ∀ (i : ShelfModel.Sample), Finset.card (q5 (q10.run (q22.run i))) ≤ Finset.card (q11 (q22.run i))) => have q25 := (Transfer.Prog.rep_read _ _ _ _ _
                                                            (@HFinset.card._proof_1 I A) _ (@Transfer.Prog.models_push _ _ _ _ _ A _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty q22.stage)
                                                            (@Rep.reidx _ _ _ I _ (Rep.reidx (Rep.reidx q3 q4) q10) q22)) (@Rep.reidx _ _ _ A _ (Rep.reidx q6 q10) q22)) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                                            (HFinset.card A) _ (fun i => Finset.card (q5 (q10.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                            (fixed ℝ) _ (hnatCast (HFinset.card A)) _ (fun i => Nat.cast (Finset.card (q5 (q10.run (q22.run i))))) (@Transfer.Prog.models_empty q22.stage)
                                                            (Transfer.Prog.rep_read _ _ _ _ _ q24 _ q26) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 J B) _ (@Transfer.Prog.models_push _ _ _ _ _ B _ _
                                                            (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty q22.stage) (@Rep.reidx _ _ _ J _ (Rep.reidx q9 q10) q22)) (@Rep.reidx _ _ _ B q11 q12 q22)) :);
                                                            have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card B) _ (fun i => Finset.card (q11 (q22.run i))) (@Transfer.Prog.models_empty q22.stage) q29 :);
                                                            have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (HFinset.card B)) _ (fun i => Nat.cast (Finset.card (q11 (q22.run i)))) q27
                                                            (Transfer.Prog.rep_read _ _ _ _ _ q28 _ q30) :); have q32 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q31 :); have q34 := (Transfer.finish _ _ q32 (fun
                                                            (q33 : ShelfModel.Sample) => q0 (q23 q33)) :); (Transfer.doneBase q22.stage _ q34 :) :); (Transfer.dischargeProof _ _ _ h _ q21 q35 :) :); (Transfer.discharge _ _ (HFinset J) _ _
                                                            (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ q8 (@Transfer.Prog.models_empty _) q9)) q36 :) :);
                                                            (Transfer.dischargeFixed _ _ _ _ _ q7 q38 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                                            (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q41 :)
                                                          exact Transfer.doneClose _ _ q43); clear I J light_of_card A B hb h; intro I A J B h); exact_mod_cast h
  exact ⟨by (set_option backward.isDefEq.respectTransparency false in
             let q2 : (Hy ℝ) := hnatCast (HFinset.card A)
             have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
             let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
             let q6 := Tropic.Step.one q5
             have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
             have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast (HFinset.card B)) fun h => Tropic.Op.sub q5 q2 (hnatCast
               (HFinset.card B))) }) 2 (hnatCast (HFinset.card B)) 7 rfl rfl
             have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast (HFinset.card B)) fun h => Tropic.Op.sub q5 q2 (hnatCast
               (HFinset.card B))) }) 3 (Tropic.Op.sub q5 q2 (hnatCast (HFinset.card B))) 7 rfl rfl
             have q12 := Tropic.Op.leSub q5 q2 (hnatCast (HFinset.card B))
             have q13 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (hnatCast (HFinset.card B)))) q12 this
             have q22 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast (HFinset.card B)) fun h => Tropic.Op.sub q5 q2 (hnatCast
               (HFinset.card B))) }) 0 q6 7 rfl rfl
             have q25 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast (HFinset.card B)) fun h => Tropic.Op.sub q5 q2 (hnatCast
               (HFinset.card B))) }) 1 q2 7 rfl rfl
             have q26 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast (HFinset.card B)) fun h => Tropic.Op.sub q5 q2 (hnatCast
               (HFinset.card B))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
             have q28 := fun (q1 : ¬Scale.Mod G q2) => have q18 := (fun (q16 : Tropic.Good q5 true true q2) => have q17 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (HFinset.card A)) q16 :); (Tropic.Step.cmp_z q5
               (Scale.v G) q2 q6 q1 q17 :) :); have q20 := (fun (q9 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 (hnatCast (HFinset.card B))) => have q14 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
               (Tropic.Lin.ofSmall _ _ true _ true _ _ q10 q9) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q11 q13) :); have q15 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _
               (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q14 :); (Tropic.Lin.finish q5
               ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast (HFinset.card B)) fun h => Tropic.Op.sub q5 q2 (hnatCast (HFinset.card B))) }) true q2 true
               (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap
               (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q15 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q18 :) :);
               have q21 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q20) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :); have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q10 _ _ q22 (@Scale.Light.bound _ _ _ hb) q21 (Tropic.Mag.rootMark q5
               (Scale.v G)) :); have q24 := (Tropic.Mag.plus _ _ _ _ q23 _ (@Tropic.Mag.weak q5 _ _ _ q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _ _ q10 (byContradiction q20) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1)
               (@Tropic.Mag.twoMark q5 _)) :); have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ q25 q1 q8 _ q24 q26 :); (Tropic.Mag.finish _ _ q27 :)
             exact byContradiction q28)⟩

theorem light_mono {A B : HFinset I}
    (hb : G.Light B) (h : A ≤ B) : G.Light A := Scale.light_of_subset h

theorem light_sup {A B : HFinset I}
    (ha : G.Light A) (hb : G.Light B) : G.Light (A ⊔ B) :=
  inferInstanceAs (G.Light (A ∪ B))

theorem light_bot : G.Light (⊥ : HFinset I) := inferInstanceAs (G.Light (∅ : HFinset I))

theorem light_splice {s : HFinset I} {f : I ⟶ᵢ HFinset J}
    (h : G.Light s) (k : ∀ i ∈ s, G.Light (f i)) : G.Light (splice s f) := by
  let b (i) := (HFinset.card (f i) : ℝˢ)
  have : G.Mod (hsumOn s b) :=
    heval_mod _ (by exact fun I_1 => plot_fun fun J_1 r x a => Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_1)
      (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type u_2) × Finset ρ.2) (fun ρ => ℕ) (fun ρ => Finset.card ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type u_2) (fun ρ => Finset ρ.2) (legal_auto
      (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) Transfer.Prog.empty J) J_1) (Plot.app (legal_ieval_const f J_1) ‹Plot x›))))) (by rw [HMeasure.supp_count]; exact fun i m => (k i m).bound)
  have : (HFinset.card (splice s f) : ℝˢ) ≤ hsumOn s b := by
    unfold b
    (suffices q0 : ∀ {J : Type u_2} {I : Type u_1} {s : Finset I} {f : I → Finset J}, Nat.cast (Finset.card (Finset.biUnion s f)) ≤ (FMeasure.count s).eval fun i => Nat.cast (Finset.card (f i)) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q15 := Arr I (HFinset J)
        let q16 := splice s f
        have q17 := @hnatCast._proof_1 ℝ Real.instNatCast (HFinset.card q16)
        have q49 := fun (q19 : ShelfModel.Stage) => have q47 := (fun (q20 : ShelfModel.Sample → Type u_1) (q21 : Rep q19 I q20) => have q45 := (fun (q22 : Reidx q19) (q23 : (i : ShelfModel.Sample) → Finset (q20 (q22.run i)))
          (q24 : Rep q22.stage s q23) => have q25 := (@Transfer.tr_std q22.stage (Type (u_2 + 1)) (Type u_2) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q20 (q22.run i))
          (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q21 q22) :); have q44 := (fun (q26 : ShelfModel.Sample → Type u_2) (q27 : Rep q22.stage J q26) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard
          (Type u_2)) _ J _ q26 (@Transfer.Prog.models_empty q22.stage) q27 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard
          (Type u_2)) _ (HFinset J) _ (fun i => Finset (q26 i)) q28 q30 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :); have q43 := (fun (q33 : Reidx q22.stage) (q34 : (i : ShelfModel.Sample) → q20 (q22.run
          (q33.run i)) → Finset (q26 (q33.run i))) (q35 : Rep q33.stage f q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q20 (q22.run (q33.run i)))
          (@Transfer.Prog.models_empty q33.stage) (Rep.reidx (Rep.reidx q21 q22) q33) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q26 (q33.run i)) q36
          (Rep.reidx q27 q33) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) (HFinset I) _ s _ (fun i => q23 (q33.run i)) q37 (Rep.reidx q24 q33) :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2 → Finset ρ.1.2) q15 _ f _ q34 q38 q35 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q26 (q33.run i)) (@Transfer.Prog.models_empty q33.stage)
          (Rep.reidx q27 q33) :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q40 :); have q42 := (@Transfer.Prog.fits q33.stage
          ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type u_2) × Finset ρ.1.2) × (ρ.1.1.2 → Finset ρ.1.2)) (fun ρ => Finset ρ.1.1.2) (fun ρ => Finset.biUnion ρ.1.2 ρ.2) (Transfer.Prog.push
          ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type u_2) × Finset ρ.1.2) (fun ρ => ρ.1.1.2 → Finset ρ.1.2) q15 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Type u_2) (fun ρ => Finset ρ.1.2) (HFinset I) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) J) s) f) (HFinset J) (fun i =>
          ⟨⟨⟨⟨PUnit.unit, q20 (q22.run (q33.run i))⟩, q26 (q33.run i)⟩, q23 (q33.run i)⟩, q34 i⟩) q39 q41 :); (Transfer.doneBase q33.stage _ q42 :) :); (Transfer.discharge _ _ q15 _ _ q32 q43 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ q25 q44 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q19 _ _ _ _ (@Transfer.Prog.models_push q19 (PUnit.{1}) _ _ _ I _ q20
          (@Transfer.Prog.models_empty q19) q21)) q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 (Type (u_1 + 1)) (Type u_1)) q47 :)
        let q59 : (Obj.El (Arr I (fixed ℝ))) := opackOn (HFinset.pred (HMeasure.supp (HMeasure.count s))) fun i => hnatCast (HFinset.card (ieval f i))
        have q93 := fun (q1 : ShelfModel.Stage) => have q91 := (fun (q2 : ShelfModel.Sample → Type u_2) (q3 : Rep q1 J q2) => have q89 := (fun (q4 : ShelfModel.Sample → Type u_1) (q5 : Rep q1 I q4) => have q87 := (fun (q6 : Reidx q1)
          (q7 : (i : ShelfModel.Sample) → Finset (q4 (q6.run i))) (q8 : Rep q6.stage s q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q4 (q6.run i))
          (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q5 q6) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ (HFinset J) _ (fun i => Finset (q2 (q6.run i))) q9
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty q6.stage) (@Rep.reidx q1 _ _ J q2 q3 q6))) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q10 :); have q86 := (fun (q12 : Reidx q6.stage) (q13 : (i : ShelfModel.Sample) → q4 (q6.run (q12.run i)) → Finset (q2 (q6.run (q12.run i)))) (q14 : Rep q12.stage f q13) => have q18 := (Transfer.Prog.models_push _
          (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q2 (q6.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q6) q12) :); have q50 := (Transfer.Prog.models_push _ (fun ρ =>
          Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q4 (q6.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q5 q6) q12) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type u_2)
          (GermKit.U.standard (Type u_2)) _ J _ (fun i => q2 (q6.run (q12.run i))) q50 (Rep.reidx (Rep.reidx q3 q6) q12) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) (HFinset I) _ s _ (fun i => q7 (q12.run i)) q51
          (Rep.reidx q8 q12) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → Finset ρ.1.2) q15 _ f _ q13 q52 q14 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q49) _ q53 :);
          have q55 := (@Transfer.Prog.models_push q12.stage ((_ : PUnit.{1}) × Type u_2) (fun ρ => Finset ρ.2) (HFinset J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) Transfer.Prog.empty J) q16
          (fun i => ⟨PUnit.unit, q2 (q6.run (q12.run i))⟩) (fun i => Finset.biUnion (q7 (q12.run i)) (q13 i)) q18 q54 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 J q16) _ q55 :);
          have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card q16) _ (fun i => Finset.card (Finset.biUnion (q7 (q12.run i)) (q13 i))) (@Transfer.Prog.models_empty q12.stage) q56 :);
          have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (HFinset.card q16)) _ (fun i => Nat.cast (Finset.card (Finset.biUnion (q7 (q12.run i)) (q13 i)))) (@Transfer.Prog.models_empty q12.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q57) :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.count._proof_1 I s) _ (@Transfer.Prog.models_push _ _ _ _ _ s _ _ q50 (Rep.reidx q8 q12)) :);
          have q61 := (@Transfer.Prog.models_push q12.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => FMeasure ρ.2) (HMeasure I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I)
          (HMeasure.count s) (fun i => ⟨PUnit.unit, q4 (q6.run (q12.run i))⟩) (fun i => FMeasure.count (q7 (q12.run i))) q50 q60 :); have q76 := (fun (q62 : Obj.El I) (q63 : Reidx q12.stage) (q64 : (i : ShelfModel.Sample) → q4 (q6.run
          (q12.run (q63.run i)))) (q65 : Rep q63.stage q62 q64) => have q66 := (@hnatCast._proof_1 ℝ Real.instNatCast (HFinset.card (ieval f q62)) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard
          (Type u_2)) _ J _ (fun i => q2 (q6.run (q12.run (q63.run i)))) (@Transfer.Prog.models_empty q63.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q12) q63) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
          (GermKit.U.standard (Type u_1)) _ I _ (fun i => q4 (q6.run (q12.run (q63.run i)))) (@Transfer.Prog.models_empty q63.stage) (Rep.reidx (Rep.reidx (Rep.reidx q5 q6) q12) q63) :); have q69 := (Transfer.Prog.models_push _ (fun ρ =>
          Type u_2) (GermKit.U.standard (Type u_2)) _ (HFinset J) _ (fun i => Finset (q2 (q6.run (q12.run (q63.run i))))) q68 (@Transfer.Prog.rep_readType _ _ _ _ _ q67) :); have q70 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2 → ρ.2) q15 _ f _ (fun i => q13 (q63.run i)) q69 (Rep.reidx q14 q63) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q62 _ q64 q70 q65 :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I
          (HFinset J) f q62) _ q71 :); have q73 := (@Transfer.Prog.models_push q63.stage ((_ : PUnit.{1}) × Type u_2) (fun ρ => Finset ρ.2) (HFinset J) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_2) (GermKit.U.standard
          (Type u_2)) Transfer.Prog.empty J) (ieval f q62) (fun i => ⟨PUnit.unit, q2 (q6.run (q12.run (q63.run i)))⟩) (fun i => q13 (q63.run i) (q64 i)) q67 q72 :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 J
          (ieval f q62)) _ q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card (ieval f q62)) _ (fun i => Finset.card (q13 (q63.run i) (q64 i))) (@Transfer.Prog.models_empty q63.stage) q74 :);
          (Transfer.Prog.rep_read _ _ _ _ _ q66 _ q75 :) :); have q77 := (opackOn_rep _ _ (fun i => hnatCast (HFinset.card (ieval f i))) _ _ (fun i i_1 => Nat.cast (Finset.card (q13 i i_1))) (Rep.reidx (Rep.reidx q5 q6) q12)
          (@Transfer.tr_std q12.stage Type ℝ) q76 (HFinset.pred (HMeasure.supp (HMeasure.count s))) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr I (fixed ℝ)) _ q59 _ (fun i i_1 => Nat.cast (Finset.card
          (q13 i i_1))) q61 q77 :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.eval._proof_1 I (HMeasure.count s) q59) _ q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hsumOn s fun i => hnatCast
          (HFinset.card (ieval f i))) _ (fun i => (FMeasure.count (q7 (q12.run i))).eval fun i_1 => Nat.cast (Finset.card (q13 i i_1))) q58 q79 :); have q81 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q80 :); have q84 := (fun
          (q82 : ShelfModel.Sample) => @q0 (q2 (q6.run (q12.run q82))) (q4 (q6.run (q12.run q82))) (q7 (q12.run q82)) (q13 q82) :); (Transfer.doneBase q12.stage _ (Transfer.finish _ _ q81 q84) :) :);
          (Transfer.discharge _ _ q15 _ _ q11 q86 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q4
          (@Transfer.Prog.models_empty q1) q5)) q87 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q89 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_2 + 1)) (Type u_2)) q91 :)
        exact Transfer.doneClose _ _ q93); clear I J light_splice s f h k b this; intro J I s f)
    rw [FMeasure.eval_count]
    exact_mod_cast Finset.card_biUnion_le
  exact ⟨by (set_option backward.isDefEq.respectTransparency false in
             rename_i qi1
             let q2 : (Hy ℝ) := hnatCast (HFinset.card (splice s f))
             have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
             let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
             let q6 := Tropic.Step.one q5
             have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
             have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hsumOn s b) fun h => Tropic.Op.sub q5 q2 (hsumOn s b)) }) 2 (hsumOn s b) 7 rfl rfl
             have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hsumOn s b) fun h => Tropic.Op.sub q5 q2 (hsumOn s b)) }) 3 (Tropic.Op.sub q5 q2
               (hsumOn s b)) 7 rfl rfl
             have q12 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (hsumOn s b))) (Tropic.Op.leSub q5 q2 (hsumOn s b)) this
             have q22 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hsumOn s b) fun h => Tropic.Op.sub q5 q2 (hsumOn s b)) }) 0 q6 7 rfl rfl
             have q25 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hsumOn s b) fun h => Tropic.Op.sub q5 q2 (hsumOn s b)) }) 1 q2 7 rfl rfl
             have q26 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hsumOn s b) fun h => Tropic.Op.sub q5 q2 (hsumOn s b)) }) (Tropic.Pack.plus
               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))
               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
             have q28 := fun (q1 : ¬Scale.Mod G q2) => have q17 := (fun (q15 : Tropic.Good q5 true true q2) => have q16 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (HFinset.card (splice s f))) q15 :); (Tropic.Step.cmp_z q5
               (Scale.v G) q2 q6 q1 q16 :) :); have q19 := (fun (q9 : ¬Tropic.Promo q5 true q2 (hsumOn s b)) => have q13 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
               (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q10 q9) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q11 q12) :); have q14 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _
               (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q13 :); (Tropic.Lin.finish q5
               ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hsumOn s b) fun h => Tropic.Op.sub q5 q2 (hsumOn s b)) }) true q2 true (Tropic.Pack.spot (Nat.pow 7 1))
               (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))
               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q14 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q17 :) :); have q20 := (Tropic.Step.promo_cmp _ _ _ _
               (byContradiction q19) :); have q21 := (Tropic.Step.cmp_link _ (Tropic.Step.two q5) _ _ q20 (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :); have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q10 _ _ q22 qi1 q21 (Tropic.Mag.rootMark q5
               (Scale.v G)) :); have q24 := (Tropic.Mag.plus _ _ _ _ q23 _ (@Tropic.Mag.weak q5 _ _ _ q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _ _ q10 q20 (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) :);
               have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ q25 q1 q8 _ q24 q26 :); (Tropic.Mag.finish _ _ q27 :)
             exact byContradiction q28)⟩

/-- Take union (for hyperfinite index). -/
def gather (f : I ⟶ᵢ HFinset J) : HFinset J :=
  splice ((@Transfer.Prog.read ((_ : PUnit.{1}) × Type _) (fun ρ => Finset (delta% ρ.2)) (fun (ρ : (_ : PUnit.{1}) × Type _) => @dite (Finset (delta% ρ.2)) (Finite (delta% ρ.2)) _ (fun (x7 : Finite (delta% ρ.2)) => @Finset.univ (delta% ρ.2)
    (Fintype.ofFinite (delta% ρ.2))) (fun x => ∅)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) (Transfer.Prog.readType ((_ : PUnit.{1}) × Type _) (fun ρ => Finset (delta% ρ.2))
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I)) (by
              (set_option backward.isDefEq.respectTransparency false in
               have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ q2
                 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Finset ρ.2) (fun (ρ : (_ : PUnit.{1}) × Type _) => @dite (Finset ρ.2) (Finite ρ.2) _ (fun (x6 : Finite ρ.2) => @Finset.univ ρ.2
                 (Fintype.ofFinite ρ.2)) (fun x => ∅)) _ (Transfer.Prog.readType ((_ : PUnit.{1}) × Type _) (fun ρ => Finset ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I)) _ q4
                 (@Transfer.Prog.rep_readType q1 _ _ _ _ q4) :); (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (_ + 1)) (Type _)) q6 :)
               exact Transfer.doneClose _ _ q8)))) f

theorem gather_splice [h : HFinite I] (f : I ⟶ᵢ HFinset J) :
    gather f = splice (HFinset.univ I) f := by (suffices q0 : ∀ {x5 : Type u_1}, ∀ [x6 : Finite x5], ∀ {x7 : Type u_2}, ∀ (x8 : x5 → Finset x7), @Eq (Finset x7) (@Finset.biUnion x5 x7 _ (@dite (Finset x5) (Finite x5) _ (fun
                                                  (x9 : Finite x5) => @Finset.univ x5 (Fintype.ofFinite x5)) (fun x => ∅)) x8) (@Finset.biUnion x5 x7 _ (@Finset.univ x5 (@Fintype.ofFinite x5 (HFinset.univ._proof_1
                                                  ⟨⟨PUnit.unit, x5⟩, x6⟩))) x8) from (by
                                                   set_option backward.isDefEq.respectTransparency false in
                                                   let q18 := Arr I (HFinset J)
                                                   let q25 := Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I
                                                   let q26 := Transfer.Prog.readType ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) q25
                                                   have q35 := fun (q27 : ShelfModel.Stage) => have q33 := (fun (q28 : ShelfModel.Sample → Type u_1) (q29 : Rep q27 I q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
                                                     (GermKit.U.standard (Type u_1)) _ I _ q28 (@Transfer.Prog.models_empty q27) q29 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q30 :);
                                                     have q32 := (Transfer.Prog.fits _ (fun ρ => Finset ρ.2) (fun (ρ : (_ : PUnit.{1}) × Type u_1) => @dite (Finset ρ.2) (Finite ρ.2) _ (fun (x10 : Finite ρ.2) => @Finset.univ ρ.2
                                                     (Fintype.ofFinite ρ.2)) (fun x => ∅)) _ q26 _ q30 q31 :); (Transfer.doneBase q27 _ q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27 (Type (u_1 + 1)) (Type u_1)) q33 :)
                                                   have q36 := Transfer.doneClose _ _ q35
                                                   let q37 := @Transfer.Prog.read ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) (fun (ρ : (_ : PUnit.{1}) × Type u_1) => @dite (Finset ρ.2) (Finite ρ.2) _ (fun (x12 : Finite ρ.2) =>
                                                     @Finset.univ ρ.2 (Fintype.ofFinite ρ.2)) (fun x => ∅)) q25 q26 q36
                                                   have q62 := fun (q19 : ShelfModel.Stage) => have q60 := (fun (q20 : ShelfModel.Sample → Type u_1) (q21 : Rep q19 I q20) => have q58 := (fun (q22 : Reidx q19)
                                                     (q23 : (i : ShelfModel.Sample) → Finset (q20 (q22.run i))) (q24 : Rep q22.stage q37 q23) => have q38 := (@Transfer.tr_std q22.stage (Type (u_2 + 1)) (Type u_2) :);
                                                     have q41 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q20 (q22.run i)) (@Transfer.Prog.models_empty q22.stage)
                                                     (Rep.reidx q21 q22) :); have q57 := (fun (q39 : ShelfModel.Sample → Type u_2) (q40 : Rep q22.stage J q39) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Type u_2)
                                                     (GermKit.U.standard (Type u_2)) _ J _ q39 (@Transfer.Prog.models_empty q22.stage) q40 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q42 :);
                                                     have q44 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ (HFinset J) _ (fun i => Finset (q39 i)) q41 q43 :);
                                                     have q45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q44 :); have q56 := (fun (q46 : Reidx q22.stage) (q47 : (i : ShelfModel.Sample) → q20 (q22.run (q46.run i)) → Finset
                                                     (q39 (q46.run i))) (q48 : Rep q46.stage f q47) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q20 (q22.run (q46.run i)))
                                                     (@Transfer.Prog.models_empty q46.stage) (Rep.reidx (Rep.reidx q21 q22) q46) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _
                                                     (fun i => q39 (q46.run i)) q49 (Rep.reidx q40 q46) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) (HFinset I) _ q37 _ (fun i => q23 (q46.run i)) q50 (@Rep.reidx _
                                                     (HFinset I) _ _ _ q24 q46) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → Finset ρ.1.2) q18 _ f _ q47 q51 q48 :); have q53 := (Transfer.Prog.models_push _ (fun ρ =>
                                                     Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q39 (q46.run i)) (@Transfer.Prog.models_empty q46.stage) (Rep.reidx q40 q46) :); have q54 := (Transfer.Prog.rep_readType _
                                                     (fun ρ => Finset ρ.2) _ _ q53 :); have q55 := (@Transfer.Prog.fits q46.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type u_2) × Finset ρ.1.2) × (ρ.1.1.2 → Finset ρ.1.2)) (fun ρ =>
                                                     Finset ρ.1.1.2) (fun ρ => Finset.biUnion ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type u_2) × Finset ρ.1.2) (fun ρ => ρ.1.1.2 → Finset ρ.1.2) q18
                                                     (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Type u_2) (fun ρ => Finset ρ.1.2) (HFinset I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type u_2)
                                                     (GermKit.U.standard (Type u_2)) q25 J) q37) f) (HFinset J) (fun i => ⟨⟨⟨⟨PUnit.unit, q20 (q22.run (q46.run i))⟩, q39 (q46.run i)⟩, q23 (q46.run i)⟩, q47 i⟩) q52 q54 :);
                                                     (Transfer.doneBase q46.stage _ q55 :) :); (Transfer.discharge _ _ q18 _ _ q45 q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ q38 q57 :) :); (Transfer.discharge _ _ (HFinset I) _ _
                                                     (@Transfer.Prog.rep_readType q19 _ _ _ _ (@Transfer.Prog.models_push q19 (PUnit.{1}) _ _ _ I _ q20 (@Transfer.Prog.models_empty q19) q21)) q58 :) :);
                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 (Type (u_1 + 1)) (Type u_1)) q60 :)
                                                   have q99 := fun (q68 : ShelfModel.Stage) => have q97 := (fun (q69 : ShelfModel.Sample → Type u_1) (q70 : Rep q68 I q69) => have q71 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
                                                     (GermKit.U.standard (Type u_1)) _ I _ q69 (@Transfer.Prog.models_empty q68) q70 :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q71 :); have q96 := (fun
                                                     (q73 : Reidx q68) (q74 : (i : ShelfModel.Sample) → Finset (q69 (q73.run i))) (q75 : Rep q73.stage (HFinset.univ I) q74) => have q76 := (@Transfer.tr_std q73.stage (Type (u_2 + 1))
                                                     (Type u_2) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q69 (q73.run i)) (@Transfer.Prog.models_empty q73.stage)
                                                     (Rep.reidx q70 q73) :); have q95 := (fun (q77 : ShelfModel.Sample → Type u_2) (q78 : Rep q73.stage J q77) => have q80 := (Transfer.Prog.models_push _ (fun ρ => Type u_2)
                                                     (GermKit.U.standard (Type u_2)) _ J _ q77 (@Transfer.Prog.models_empty q73.stage) q78 :); have q81 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q80 :);
                                                     have q82 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ (HFinset J) _ (fun i => Finset (q77 i)) q79 q81 :);
                                                     have q83 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q82 :); have q94 := (fun (q84 : Reidx q73.stage) (q85 : (i : ShelfModel.Sample) → q69 (q73.run (q84.run i)) → Finset
                                                     (q77 (q84.run i))) (q86 : Rep q84.stage f q85) => have q87 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q69 (q73.run (q84.run i)))
                                                     (@Transfer.Prog.models_empty q84.stage) (Rep.reidx (Rep.reidx q70 q73) q84) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _
                                                     (fun i => q77 (q84.run i)) q87 (Rep.reidx q78 q84) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) (HFinset I) _ (HFinset.univ I) _ (fun i => q74 (q84.run i)) q88
                                                     (Rep.reidx q75 q84) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → Finset ρ.1.2) q18 _ f _ q85 q89 q86 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type u_2)
                                                     (GermKit.U.standard (Type u_2)) _ J _ (fun i => q77 (q84.run i)) (@Transfer.Prog.models_empty q84.stage) (Rep.reidx q78 q84) :); have q92 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                     Finset ρ.2) _ _ q91 :); have q93 := (@Transfer.Prog.fits q84.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type u_2) × Finset ρ.1.2) × (ρ.1.1.2 → Finset ρ.1.2)) (fun ρ =>
                                                     Finset ρ.1.1.2) (fun ρ => Finset.biUnion ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type u_1) × Type u_2) × Finset ρ.1.2) (fun ρ => ρ.1.1.2 → Finset ρ.1.2) q18
                                                     (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u_1) × Type u_2) (fun ρ => Finset ρ.1.2) (HFinset I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type u_2)
                                                     (GermKit.U.standard (Type u_2)) q25 J) (HFinset.univ I)) f) (HFinset J) (fun i => ⟨⟨⟨⟨PUnit.unit, q69 (q73.run (q84.run i))⟩, q77 (q84.run i)⟩, q74 (q84.run i)⟩, q85 i⟩) q90 q92 :);
                                                     (Transfer.doneBase q84.stage _ q93 :) :); (Transfer.discharge _ _ q18 _ _ q83 q94 :) :); (Transfer.dischargeFixed _ _ _ _ _ q76 q95 :) :); (Transfer.discharge _ _
                                                     (HFinset I) _ _ q72 q96 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q68 (Type (u_1 + 1)) (Type u_1)) q97 :)
                                                   have q117 := fun (q1 : ShelfModel.Stage) => have q115 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _
                                                     (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q114 := (fun (q5 : Reidx q1)
                                                     (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q7 := (@Transfer.tr_std q5.stage (Type (u_2 + 1)) (Type u_2) :); have q10 := (Transfer.Prog.models_push _ (fun ρ =>
                                                     Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q113 := (fun (q8 : ShelfModel.Sample → Type u_2)
                                                     (q9 : Rep q5.stage J q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ q8 (@Transfer.Prog.models_empty q5.stage) q9 :);
                                                     have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ (HFinset J) _
                                                     (fun i => Finset (q8 i)) q10 q12 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q112 := (fun (q15 : Reidx q5.stage)
                                                     (q16 : (i : ShelfModel.Sample) → q2 (q5.run (q15.run i)) → Finset (q8 (q15.run i))) (q17 : Rep q15.stage f q16) => have q63 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
                                                     (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q5.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q5) q15) :);
                                                     have q64 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _ (fun i => q8 (q15.run i)) q63 (Rep.reidx q9 q15) :);
                                                     have q65 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) (HFinset I) _ q37 _ (fun (i : ShelfModel.Sample) => @dite (Finset (q2 (q5.run (q15.run i)))) (Finite (q2 (q5.run
                                                     (q15.run i)))) _ (fun (x31 : Finite (q2 (q5.run (q15.run i)))) => @Finset.univ (q2 (q5.run (q15.run i))) (Fintype.ofFinite (q2 (q5.run (q15.run i))))) (fun x => ∅)) q64
                                                     (Transfer.Prog.rep_read _ _ _ _ _ q36 _ q63) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → Finset ρ.1.2) q18 _ f _ q16 q65 q17 :);
                                                     have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q62) _ q66 :); have q101 := (fun (q100 : ShelfModel.Sample) => q6 (q15.run q100) :);
                                                     have q102 := (@Transfer.Prog.models_assumeProof q15.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finite ρ.2) _ q25 h (fun i => ⟨PUnit.unit, q2 (q5.run (q15.run i))⟩) q101 q63 :);
                                                     have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ h) _ q102 :); have q104 := (@Transfer.Prog.models_push q15.stage ((_ : (_ : PUnit.{1}) × Type u_1) × Type u_2)
                                                     (fun ρ => Finset ρ.1.2) (HFinset I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) q25 J) (HFinset.univ I) (fun i => ⟨⟨PUnit.unit, q2
                                                     (q5.run (q15.run i))⟩, q8 (q15.run i)⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (q2 (q5.run (q15.run i))) (Fintype.ofFinite (q2 (q5.run (q15.run i))))) q64 q103 :);
                                                     have q105 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → Finset ρ.1.2) q18 _ f _ q16 q104 q17 :); have q106 := (Transfer.Prog.rep_read _ _ _ _ _
                                                     (Transfer.doneClose _ _ q99) _ q105 :); have q107 := (Transfer.tr_eq _ _ (gather f) (splice (HFinset.univ I) f) _ _ q67 q106 :); have q110 := (fun (q108 : ShelfModel.Sample) => @q0 _ (q6
                                                     (q15.run q108)) (q8 (q15.run q108)) (q16 q108) :); (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q107 q110) :) :); (Transfer.discharge _ _ q18 _ _ q14 q112 :) :);
                                                     (Transfer.dischargeFixed _ _ _ _ _ q7 q113 :) :); (Transfer.dischargeProof _ _ _ h _ q4 q114 :) :);
                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q115 :)
                                                   exact Transfer.doneClose _ _ q117); clear I J gather_splice h f; intro I h J f); simp [h]

theorem mem_gather (h : HFinite I) {f : I ⟶ᵢ HFinset J} {j} :
    j ∈ gather f ↔ ∃ i, j ∈ f i := by rw [gather_splice]; simp

theorem light_gather [G.Small I] {f : I ⟶ᵢ HFinset J} (h : ∀ i, G.Light (f i)) :
    G.Light (gather f) := by
  have := G.small_hFinite I
  rw [gather_splice]
  exact light_splice inferInstance (fun i _ => h i)
