-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Op.Rat
public import OAI.NumberTheory.ShaFiniteness.Op.Port

/-!
# Masks on spectator blocks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Op

open OAI.NumberTheory.RankCircuits NSA Pas Classical

variable {S : Obj.{0}} [HIdx S] {K G : Type} [Field K] [Group G]
  {ι : Type} (b : S ⟶ᵢ fixed ι)

def blocks (s : Set ι) : Op S K G := mask (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ι)) (fun ρ => (delta% (delta% ρ.1).2) → Prop) (fun ρ x => (delta% ρ.2) x ∈ s) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
  (fun ρ => (delta% ρ.2) → ι) (Arr S (fixed ι)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) b) (IPred S) (by
                                              (set_option backward.isDefEq.respectTransparency false in
                                               have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                 (GermKit.U.standard Type) _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ι) _ (fun i => ι) q4
                                                 (@Transfer.tr_std q1 Type ι) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q15 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → ι)
                                                 (q9 : Rep q7.stage b q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage)
                                                 (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q10 (@Transfer.tr_std q7.stage Type Prop) :);
                                                 have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ι) (Arr S (fixed ι)) _ b _ q8 q10 q9 :);
                                                 have q14 := (@Transfer.Prog.fits q7.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → Prop) (fun ρ x => ρ.2 x ∈ s) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
                                                 ρ.2 → ι) (Arr S (fixed ι)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) b) (IPred S) (fun i => ⟨⟨PUnit.unit, q2
                                                 (q7.run i)⟩, q8 i⟩) q13 q12 :); (Transfer.doneBase q7.stage _ q14 :) :); (Transfer.discharge _ _ (Arr S (fixed ι)) _ _ q6 q15 :) :);
                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q17 :)
                                               exact Transfer.doneClose _ _ q19)))

def block (i : ι) : Op S K G := mask (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ι)) (fun ρ => (delta% (delta% ρ.1).2) → Prop) (fun ρ x => (delta% ρ.2) x = i) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
  (delta% ρ.2) → ι) (Arr S (fixed ι)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) b) (IPred S) (by
                                         (set_option backward.isDefEq.respectTransparency false in
                                          have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                            (GermKit.U.standard Type) _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ι) _ (fun i => ι) q4
                                            (@Transfer.tr_std q1 Type ι) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q15 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → ι)
                                            (q9 : Rep q7.stage b q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage)
                                            (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q10 (@Transfer.tr_std q7.stage Type Prop) :);
                                            have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ι) (Arr S (fixed ι)) _ b _ q8 q10 q9 :);
                                            have q14 := (@Transfer.Prog.fits q7.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → Prop) (fun ρ x => ρ.2 x = i) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι)
                                            (Arr S (fixed ι)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) b) (IPred S) (fun i => ⟨⟨PUnit.unit, q2 (q7.run i)⟩, q8 i⟩) q13 q12 :);
                                            (Transfer.doneBase q7.stage _ q14 :) :); (Transfer.discharge _ _ (Arr S (fixed ι)) _ _ q6 q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q17 :)
                                          exact Transfer.doneClose _ _ q19)))

lemma blocks_singleton (i : ι) : blocks b {i} = (block b i : Op S K G) := by
  (suffices q0 : ∀ {x10 : Type}, ∀ (capture : DecidableEq x10), ∀ (x12 : x10 → ι), @Eq (Matrix x10 x10 (MonoidAlgebra K G)) (@Matrix.diagonal x10 (MonoidAlgebra K G) _ _ (fun (x13 : x10) => @ite (MonoidAlgebra K G) ((fun (x : x10) =>
     @Membership.mem ι (Set ι) (@Set.instMembership ι) (@singleton ι (Set ι) (@Set.instSingletonSet ι) i) (x12 x)) x13) (@propDecidable ((fun (x : x10) => @Membership.mem ι (Set ι) (@Set.instMembership ι) (@singleton ι (Set ι)
     (@Set.instSingletonSet ι) i) (x12 x)) x13)) 1 0)) (Matrix.diagonal fun i_1 => if (fun x => x12 x = i) i_1 then 1 else 0) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3
      let q4 := GermKit.U.standard Type
      let q14 := Arr S (fixed ι)
      let q15 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι) q14 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) b
      have q33 := fun (q16 : ShelfModel.Stage) => have q31 := (fun (q17 : ShelfModel.Sample → Type) (q18 : Rep q16 S q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q17 (@Transfer.Prog.models_empty q16) q18 :);
        have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ι) _ (fun i => ι) q19 (@Transfer.tr_std q16 Type ι) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q30 := (fun
        (q22 : Reidx q16) (q23 : (i : ShelfModel.Sample) → q17 (q22.run i) → ι) (q24 : Rep q22.stage b q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q17 (q22.run i))
        (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q18 q22) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q25 (@Transfer.tr_std q22.stage Type Prop) :);
        have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ι) q14 _ b _ q23 q25 q24 :); have q29 := (@Transfer.Prog.fits q22.stage
        ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → Prop) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (x : ρ.1.2) => Membership.mem (γ := Set ι) {i} (ρ.2 x)) q15 (IPred S) (fun i => ⟨⟨PUnit.unit, q17
        (q22.run i)⟩, q23 i⟩) q28 q27 :); (Transfer.doneBase q22.stage _ q29 :) :); (Transfer.discharge _ _ q14 _ _ q21 q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 (Type 1) Type) q31 :)
      have q34 := Transfer.doneClose _ _ q33
      let q35 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) => ρ.1.2 → Prop) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (x : ρ.1.2) => Membership.mem
        (γ := Set ι) {i} (ρ.2 x)) q15 (IPred S) q34
      have q58 := fun (q41 : ShelfModel.Stage) => have q56 := (fun (q42 : ShelfModel.Sample → Type) (q43 : Rep q41 S q42) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q42 (@Transfer.Prog.models_empty q41) q43 :);
        have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ι) _ (fun i => ι) q44 (@Transfer.tr_std q41 Type ι) :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q45 :); have q55 := (fun
        (q47 : Reidx q41) (q48 : (i : ShelfModel.Sample) → q42 (q47.run i) → ι) (q49 : Rep q47.stage b q48) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q42 (q47.run i))
        (@Transfer.Prog.models_empty q47.stage) (Rep.reidx q43 q47) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q50 (@Transfer.tr_std q47.stage Type Prop) :);
        have q52 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ι) q14 _ b _ q48 q50 q49 :); have q54 := (@Transfer.Prog.fits q47.stage
        ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → Prop) (fun ρ x => ρ.2 x = i) q15 (IPred S) (fun i => ⟨⟨PUnit.unit, q42 (q47.run i)⟩, q48 i⟩) q53 q52 :); (Transfer.doneBase q47.stage _ q54 :) :);
        (Transfer.discharge _ _ q14 _ _ q46 q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41 (Type 1) Type) q56 :)
      have q59 := Transfer.doneClose _ _ q58
      have q60 := @mask._proof_1 S K G qi2 qi3 qi1 (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → Prop) (fun ρ x => ρ.2 x = i) q15 (IPred S) q59)
      have q72 := fun (q1 : ShelfModel.Stage) => have q70 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q68 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → DecidableEq (q2 (q5.run i))) (q7 : Rep q5.stage
        (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q5.run i))) idxDec q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage)
        (Rep.reidx q3 q5) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ι) _ (fun i => ι) q8 (@Transfer.tr_std q5.stage Type ι) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :);
        have q67 := (fun (q11 : Reidx q5.stage) (q12 : (i : ShelfModel.Sample) → q2 (q5.run (q11.run i)) → ι) (q13 : Rep q11.stage b q12) => have q36 := (Transfer.Prog.rep_read _ _ _ _ _ q34 _ (@Transfer.Prog.models_push _ _ _ q14 _ b _ q12
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ S _ (Rep.reidx q3 q5) q11)) q13) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run
        (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q5) q11) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ (fun i => q6 (q11.run i)) q37
        (Rep.reidx q7 q11) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred S) _ q35 _ (fun (i_1 : ShelfModel.Sample) (x : q2 (q5.run (q11.run i_1))) => Membership.mem (γ := Set ι) {i} (q12 i_1 x)) q38 q36 :);
        have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@mask._proof_1 S K G qi2 qi3 qi1 q35) _ q39 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ q60 _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q38
        (@Transfer.Prog.rep_read _ _ _ _ q15 _ q59 _ (@Transfer.Prog.models_push _ _ _ q14 _ b _ q12 q37 q13))) :); have q62 := (Transfer.tr_eq _ _ (blocks b {i}) (block b i) _ _ q40 q61 :); have q65 := (fun (q63 : ShelfModel.Sample) => @q0
        (q2 (q5.run (q11.run q63))) (q6 (q11.run q63)) (q12 q63) :); (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q62 q65) :) :); (Transfer.discharge _ _ q14 _ _ q10 q67 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _
        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q68 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q70 :)
      exact Transfer.doneClose _ _ q72); rename_i qc2 _ _; clear S qc2 b blocks_singleton; intro S capture b)
  rfl

@[simp] lemma blocks_univ : blocks b Set.univ = (1 : Op S K G) := by
  rw [← mask_true, blocks]
  congr 1; (suffices q0 : ∀ {S : Type} (b : S → ι), (fun x => b x ∈ Set.univ) = fun x => True from (by
               set_option backward.isDefEq.respectTransparency false in
               let q4 := GermKit.U.standard Type
               have q29 := fun (q11 : ShelfModel.Stage) => have q27 := (fun (q12 : ShelfModel.Sample → Type) (q13 : Rep q11 S q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q12
                 (@Transfer.Prog.models_empty q11) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ι) _ (fun i => ι) q14 (@Transfer.tr_std q11 Type ι) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ =>
                 ρ.1.2 → ρ.2) _ _ q15 :); have q25 := (fun (q17 : Reidx q11) (q18 : (i : ShelfModel.Sample) → q12 (q17.run i) → ι) (q19 : Rep q17.stage b q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i =>
                 q12 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q13 q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q20 (@Transfer.tr_std q17.stage Type Prop) :);
                 have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ι) (Arr S (fixed ι)) _ b _ q18 q20 q19 :); have q24 := (@Transfer.Prog.fits q17.stage
                 ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → Prop) (fun ρ x => ρ.2 x ∈ Set.univ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι) (Arr S (fixed ι)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                 Type) q4 Transfer.Prog.empty S) b) (IPred S) (fun i => ⟨⟨PUnit.unit, q12 (q17.run i)⟩, q18 i⟩) q23 q22 :); (Transfer.doneBase q17.stage _ q24 :) :); (Transfer.discharge _ _ (Arr S (fixed ι)) _ _ q16 q25 :) :);
                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 (Type 1) Type) q27 :)
               have q40 := fun (q31 : ShelfModel.Stage) => have q38 := (fun (q32 : ShelfModel.Sample → Type) (q33 : Rep q31 S q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q32
                 (@Transfer.Prog.models_empty q31) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q34 (@Transfer.tr_std q31 Type Prop) :); have q36 := (Transfer.Prog.rep_readType _
                 (fun ρ => ρ.1.2 → ρ.2) _ _ q35 :); have q37 := (@Transfer.Prog.fits q31 ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (fun ρ x => True) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) (IPred S)
                 (fun i => ⟨PUnit.unit, q32 i⟩) q34 q36 :); (Transfer.doneBase q31 _ q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 (Type 1) Type) q38 :)
               have q50 := fun (q1 : ShelfModel.Stage) => have q48 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                 have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ι) _ (fun i => ι) q5 (@Transfer.tr_std q1 Type ι) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q46 := (fun
                 (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → ι) (q10 : Rep q8.stage b q9) => have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q29) _ (@Transfer.Prog.models_push _ _ _ _ _ b _ q9
                 (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ S q2 q3 q8)) q10) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run i))
                 (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q40) _ q41 :); have q44 := (fun (q43 : ShelfModel.Sample) => @q0 (q2 (q8.run q43))
                 (q9 q43) :); have q45 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q30 q42) q44 :); (Transfer.doneBase q8.stage _ q45 :) :); (Transfer.discharge _ _ (Arr S (fixed ι)) _ _ q7 q46 :) :);
                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q48 :)
               exact Transfer.doneClose _ _ q50); rename_i qc2 _ _; clear S qc2 b blocks_univ; intro S b); rfl

@[simp] lemma blocks_empty : blocks b ∅ = (0 : Op S K G) := by
  rw [← mask_false, blocks]
  congr 1; (suffices q0 : ∀ {S : Type} (b : S → ι), Eq (α := S → Prop) (fun (x : S) => Membership.mem (γ := Set ι) ∅ (b x)) fun (x : S) => False from (by
               set_option backward.isDefEq.respectTransparency false in
               let q4 := GermKit.U.standard Type
               have q29 := fun (q11 : ShelfModel.Stage) => have q27 := (fun (q12 : ShelfModel.Sample → Type) (q13 : Rep q11 S q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q12
                 (@Transfer.Prog.models_empty q11) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ι) _ (fun i => ι) q14 (@Transfer.tr_std q11 Type ι) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ =>
                 ρ.1.2 → ρ.2) _ _ q15 :); have q25 := (fun (q17 : Reidx q11) (q18 : (i : ShelfModel.Sample) → q12 (q17.run i) → ι) (q19 : Rep q17.stage b q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i =>
                 q12 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q13 q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q20 (@Transfer.tr_std q17.stage Type Prop) :);
                 have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ι) (Arr S (fixed ι)) _ b _ q18 q20 q19 :); have q24 := (@Transfer.Prog.fits q17.stage
                 ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → Prop) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (x : ρ.1.2) => Membership.mem (γ := Set ι) ∅ (ρ.2 x)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                 (fun ρ => ρ.2 → ι) (Arr S (fixed ι)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) b) (IPred S) (fun i => ⟨⟨PUnit.unit, q12 (q17.run i)⟩, q18 i⟩) q23 q22 :);
                 (Transfer.doneBase q17.stage _ q24 :) :); (Transfer.discharge _ _ (Arr S (fixed ι)) _ _ q16 q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 (Type 1) Type) q27 :)
               have q40 := fun (q31 : ShelfModel.Stage) => have q38 := (fun (q32 : ShelfModel.Sample → Type) (q33 : Rep q31 S q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q32
                 (@Transfer.Prog.models_empty q31) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q34 (@Transfer.tr_std q31 Type Prop) :); have q36 := (Transfer.Prog.rep_readType _
                 (fun ρ => ρ.1.2 → ρ.2) _ _ q35 :); have q37 := (@Transfer.Prog.fits q31 ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (fun ρ x => False) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) (IPred S)
                 (fun i => ⟨PUnit.unit, q32 i⟩) q34 q36 :); (Transfer.doneBase q31 _ q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 (Type 1) Type) q38 :)
               have q50 := fun (q1 : ShelfModel.Stage) => have q48 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                 have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ι) _ (fun i => ι) q5 (@Transfer.tr_std q1 Type ι) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q46 := (fun
                 (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → ι) (q10 : Rep q8.stage b q9) => have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q29) _ (@Transfer.Prog.models_push _ _ _ _ _ b _ q9
                 (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ S q2 q3 q8)) q10) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run i))
                 (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q40) _ q41 :); have q44 := (fun (q43 : ShelfModel.Sample) => @q0 (q2 (q8.run q43))
                 (q9 q43) :); have q45 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q30 q42) q44 :); (Transfer.doneBase q8.stage _ q45 :) :); (Transfer.discharge _ _ (Arr S (fixed ι)) _ _ q7 q46 :) :);
                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q48 :)
               exact Transfer.doneClose _ _ q50); rename_i qc2 _ _; clear S qc2 b blocks_empty; intro S b); rfl

lemma blocks_mul (s t : Set ι) :
    blocks b s * blocks b t = (blocks b (s ∩ t) : Op S K G) := by
  rw [blocks, blocks, mask_mul, blocks]
  congr 1
  (suffices q0 : ∀ {S : Type} (b : S → ι), (fun i => (fun x => b x ∈ s) i ∧ (fun x => b x ∈ t) i) = fun x => b x ∈ s ∩ t from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q11 := Arr S (fixed ι)
      let q21 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) b
      have q39 := fun (q22 : ShelfModel.Stage) => have q37 := (fun (q23 : ShelfModel.Sample → Type) (q24 : Rep q22 S q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q23 (@Transfer.Prog.models_empty q22) q24 :);
        have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ι) _ (fun i => ι) q25 (@Transfer.tr_std q22 Type ι) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :); have q36 := (fun
        (q28 : Reidx q22) (q29 : (i : ShelfModel.Sample) → q23 (q28.run i) → ι) (q30 : Rep q28.stage b q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q23 (q28.run i))
        (@Transfer.Prog.models_empty q28.stage) (Rep.reidx q24 q28) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q31 (@Transfer.tr_std q28.stage Type Prop) :);
        have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ι) q11 _ b _ q29 q31 q30 :); have q35 := (@Transfer.Prog.fits q28.stage
        ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → Prop) (fun ρ x => ρ.2 x ∈ s) q21 (IPred S) (fun i => ⟨⟨PUnit.unit, q23 (q28.run i)⟩, q29 i⟩) q34 q33 :); (Transfer.doneBase q28.stage _ q35 :) :);
        (Transfer.discharge _ _ q11 _ _ q27 q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 (Type 1) Type) q37 :)
      have q40 := Transfer.doneClose _ _ q39
      let q41 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → Prop) (fun ρ x => ρ.2 x ∈ s) q21 (IPred S) q40
      have q65 := fun (q48 : ShelfModel.Stage) => have q63 := (fun (q49 : ShelfModel.Sample → Type) (q50 : Rep q48 S q49) => have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q49 (@Transfer.Prog.models_empty q48) q50 :);
        have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ι) _ (fun i => ι) q51 (@Transfer.tr_std q48 Type ι) :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q52 :); have q62 := (fun
        (q54 : Reidx q48) (q55 : (i : ShelfModel.Sample) → q49 (q54.run i) → ι) (q56 : Rep q54.stage b q55) => have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q49 (q54.run i))
        (@Transfer.Prog.models_empty q54.stage) (Rep.reidx q50 q54) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q57 (@Transfer.tr_std q54.stage Type Prop) :);
        have q59 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ι) q11 _ b _ q55 q57 q56 :); have q61 := (@Transfer.Prog.fits q54.stage
        ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → Prop) (fun ρ x => ρ.2 x ∈ t) q21 (IPred S) (fun i => ⟨⟨PUnit.unit, q49 (q54.run i)⟩, q55 i⟩) q60 q59 :); (Transfer.doneBase q54.stage _ q61 :) :);
        (Transfer.discharge _ _ q11 _ _ q53 q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q48 (Type 1) Type) q63 :)
      have q66 := Transfer.doneClose _ _ q65
      let q67 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → Prop) (fun ρ x => ρ.2 x ∈ t) q21 (IPred S) q66
      have q78 := fun (q12 : ShelfModel.Stage) => have q76 := (fun (q13 : ShelfModel.Sample → Type) (q14 : Rep q12 S q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q13 (@Transfer.Prog.models_empty q12) q14 :);
        have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q15 (@Transfer.tr_std q12 Type Prop) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :); have q75 := (fun
        (q18 : Reidx q12) (q19 : (i : ShelfModel.Sample) → q13 (q18.run i) → Prop) (q20 : Rep q18.stage q41 q19) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q13 (q18.run i))
        (@Transfer.Prog.models_empty q18.stage) (Rep.reidx q14 q18) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q42 (@Transfer.tr_std q18.stage Type Prop) :);
        have q44 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q43 :); have q74 := (fun (q45 : Reidx q18.stage) (q46 : (i : ShelfModel.Sample) → q13 (q18.run (q45.run i)) → Prop) (q47 : Rep q45.stage q67 q46) =>
        have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q13 (q18.run (q45.run i))) (@Transfer.Prog.models_empty q45.stage) (Rep.reidx (Rep.reidx q14 q18) q45) :); have q69 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2 → Prop) (IPred S) _ q41 _ (fun i => q19 (q45.run i)) q68 (Rep.reidx q20 q45) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred S) _ q67 _ q46 q69 q47 :);
        have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q68 (@Transfer.tr_std q45.stage Type Prop) :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q71 :);
        have q73 := (@Transfer.Prog.fits q45.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ i => ρ.1.2 i ∧ ρ.2 i) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop))
        (fun ρ => ρ.1.2 → Prop) (IPred S) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) q41) q67) (IPred S) (fun i => ⟨⟨⟨PUnit.unit, q13
        (q18.run (q45.run i))⟩, q19 (q45.run i)⟩, q46 i⟩) q70 q72 :); (Transfer.doneBase q45.stage _ q73 :) :); (Transfer.discharge _ _ (IPred S) _ _ q44 q74 :) :); (Transfer.discharge _ _ (IPred S) _ _ q17 q75 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 (Type 1) Type) q76 :)
      have q100 := fun (q83 : ShelfModel.Stage) => have q98 := (fun (q84 : ShelfModel.Sample → Type) (q85 : Rep q83 S q84) => have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q84 (@Transfer.Prog.models_empty q83) q85 :);
        have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ι) _ (fun i => ι) q86 (@Transfer.tr_std q83 Type ι) :); have q88 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q87 :); have q97 := (fun
        (q89 : Reidx q83) (q90 : (i : ShelfModel.Sample) → q84 (q89.run i) → ι) (q91 : Rep q89.stage b q90) => have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q84 (q89.run i))
        (@Transfer.Prog.models_empty q89.stage) (Rep.reidx q85 q89) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q92 (@Transfer.tr_std q89.stage Type Prop) :);
        have q94 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ι) q11 _ b _ q90 q92 q91 :); have q96 := (@Transfer.Prog.fits q89.stage
        ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → Prop) (fun ρ x => ρ.2 x ∈ s ∩ t) q21 (IPred S) (fun i => ⟨⟨PUnit.unit, q84 (q89.run i)⟩, q90 i⟩) q95 q94 :); (Transfer.doneBase q89.stage _ q96 :) :);
        (Transfer.discharge _ _ q11 _ _ q88 q97 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q83 (Type 1) Type) q98 :)
      have q108 := fun (q1 : ShelfModel.Stage) => have q106 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ι) _ (fun i => ι) q5 (@Transfer.tr_std q1 Type ι) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q105 := (fun (q8 : Reidx q1)
        (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → ι) (q10 : Rep q8.stage b q9) => have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :);
        have q80 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred S) _ q41 _ (fun i x => q9 i x ∈ s) q79 (@Transfer.Prog.rep_read _ _ _ _ q21 _ q40 _ (@Transfer.Prog.models_push _ _ _ q11 _ b _ q9 q79 q10)) :);
        have q81 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred S) _ q67 _ (fun i x => q9 i x ∈ t) q80 (@Transfer.Prog.rep_read _ _ _ _ q21 _ q66 _ (@Transfer.Prog.models_push _ _ _ q11 _ b _ q9 q79 q10)) :);
        have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q78) _ q81 :); have q101 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q100) _ (@Transfer.Prog.models_push _ _ _ q11 _ b _ q9 q79 q10) :);
        have q103 := (fun (q102 : ShelfModel.Sample) => @q0 (q2 (q8.run q102)) (q9 q102) :); have q104 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q82 q101) q103 :); (Transfer.doneBase q8.stage _ q104 :) :);
        (Transfer.discharge _ _ q11 _ _ q7 q105 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q106 :)
      exact Transfer.doneClose _ _ q108); rename_i qc2 _ _; clear S qc2 b blocks_mul; intro S b); rfl

lemma blocks_mul_block (s : Set ι) (i : ι) [Decidable (i ∈ s)] :
    blocks b s * block b i = (if i ∈ s then block b i else 0 : Op S K G) := by
  rw [← blocks_singleton, blocks_mul]
  split_ifs with h
  · rw [Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr h)]
  · rw [Set.inter_singleton_of_notMem h, blocks_empty]

lemma block_mul_blocks (i : ι) (s : Set ι) [Decidable (i ∈ s)] :
    block b i * blocks b s = (if i ∈ s then block b i else 0 : Op S K G) := by
  rw [← blocks_mul_block]
  exact (mask_commute ..).eq

lemma block_mul [DecidableEq ι] (i j : ι) :
    block b i * block b j = (if i = j then block b i else 0 : Op S K G) := by
  rw [← blocks_singleton b j, block_mul_blocks]
  simp

@[simp] lemma block_idem (i : ι) :
    block b i * block b i = (block b i : Op S K G) := mask_idem _

lemma blocks_union {s t : Set ι} (h : Disjoint s t) :
    blocks b (s ∪ t) = (blocks b s + blocks b t : Op S K G) := by
  (suffices q0 : ∀ {x12 : Type}, ∀ (capture : DecidableEq x12), ∀ (x14 : x12 → ι), @Eq (Matrix x12 x12 (MonoidAlgebra K G)) (@Matrix.diagonal x12 (MonoidAlgebra K G) _ _ (fun (i : x12) => @ite (MonoidAlgebra K G) ((fun x =>
     x14 x ∈ s ∪ t) i) (propDecidable ((fun x => x14 x ∈ s ∪ t) i)) 1 0)) (@HAdd.hAdd (Matrix x12 x12 (MonoidAlgebra K G)) (Matrix x12 x12 (MonoidAlgebra K G)) (Matrix x12 x12 (MonoidAlgebra K G)) (@instHAdd (Matrix x12 x12
     (MonoidAlgebra K G)) (@Matrix.add x12 x12 (MonoidAlgebra K G) (@AddCommMagma.toAdd (MonoidAlgebra K G) (@AddCommSemigroup.toAddCommMagma (MonoidAlgebra K G) (@AddCommMonoid.toAddCommSemigroup (MonoidAlgebra K G)
     (@Semiring.toAddCommMonoid (MonoidAlgebra K G) (@Ring.toSemiring (MonoidAlgebra K G) _))))))) (Matrix.diagonal fun i => if (fun x => x14 x ∈ s) i then 1 else 0) (Matrix.diagonal fun i => if (fun x => x14 x ∈ t) i then 1 else 0)) from
     (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3
      let q4 := GermKit.U.standard Type
      let q14 := Arr S (fixed ι)
      let q15 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι) q14 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) b
      have q33 := fun (q16 : ShelfModel.Stage) => have q31 := (fun (q17 : ShelfModel.Sample → Type) (q18 : Rep q16 S q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q17 (@Transfer.Prog.models_empty q16) q18 :);
        have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ι) _ (fun i => ι) q19 (@Transfer.tr_std q16 Type ι) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q30 := (fun
        (q22 : Reidx q16) (q23 : (i : ShelfModel.Sample) → q17 (q22.run i) → ι) (q24 : Rep q22.stage b q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q17 (q22.run i))
        (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q18 q22) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q25 (@Transfer.tr_std q22.stage Type Prop) :);
        have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ι) q14 _ b _ q23 q25 q24 :); have q29 := (@Transfer.Prog.fits q22.stage
        ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → Prop) (fun ρ x => ρ.2 x ∈ s ∪ t) q15 (IPred S) (fun i => ⟨⟨PUnit.unit, q17 (q22.run i)⟩, q23 i⟩) q28 q27 :); (Transfer.doneBase q22.stage _ q29 :) :);
        (Transfer.discharge _ _ q14 _ _ q21 q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 (Type 1) Type) q31 :)
      have q34 := Transfer.doneClose _ _ q33
      let q35 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → Prop) (fun ρ x => ρ.2 x ∈ s ∪ t) q15 (IPred S) q34
      have q41 := @HMatrix.instAddEl._proof_1 S S (MonoidAlgebra K G) MonoidAlgebra.ring.toAddCommSemigroup.toAddCommMagma.toAdd (blocks b s) (blocks b t)
      have q59 := fun (q42 : ShelfModel.Stage) => have q57 := (fun (q43 : ShelfModel.Sample → Type) (q44 : Rep q42 S q43) => have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q43 (@Transfer.Prog.models_empty q42) q44 :);
        have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ι) _ (fun i => ι) q45 (@Transfer.tr_std q42 Type ι) :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q46 :); have q56 := (fun
        (q48 : Reidx q42) (q49 : (i : ShelfModel.Sample) → q43 (q48.run i) → ι) (q50 : Rep q48.stage b q49) => have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q43 (q48.run i))
        (@Transfer.Prog.models_empty q48.stage) (Rep.reidx q44 q48) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q51 (@Transfer.tr_std q48.stage Type Prop) :);
        have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ι) q14 _ b _ q49 q51 q50 :); have q55 := (@Transfer.Prog.fits q48.stage
        ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → Prop) (fun ρ x => ρ.2 x ∈ s) q15 (IPred S) (fun i => ⟨⟨PUnit.unit, q43 (q48.run i)⟩, q49 i⟩) q54 q53 :); (Transfer.doneBase q48.stage _ q55 :) :);
        (Transfer.discharge _ _ q14 _ _ q47 q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42 (Type 1) Type) q57 :)
      have q60 := Transfer.doneClose _ _ q59
      have q61 := @mask._proof_1 S K G qi2 qi3 qi1 (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → Prop) (fun ρ x => ρ.2 x ∈ s) q15 (IPred S) q60)
      let q64 := HMatrix S S (MonoidAlgebra K G)
      let q65 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) S
      have q84 := fun (q67 : ShelfModel.Stage) => have q82 := (fun (q68 : ShelfModel.Sample → Type) (q69 : Rep q67 S q68) => have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q68 (@Transfer.Prog.models_empty q67) q69 :);
        have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ι) _ (fun i => ι) q70 (@Transfer.tr_std q67 Type ι) :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q71 :); have q81 := (fun
        (q73 : Reidx q67) (q74 : (i : ShelfModel.Sample) → q68 (q73.run i) → ι) (q75 : Rep q73.stage b q74) => have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q68 (q73.run i))
        (@Transfer.Prog.models_empty q73.stage) (Rep.reidx q69 q73) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q76 (@Transfer.tr_std q73.stage Type Prop) :);
        have q78 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ι) q14 _ b _ q74 q76 q75 :); have q80 := (@Transfer.Prog.fits q73.stage
        ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → Prop) (fun ρ x => ρ.2 x ∈ t) q15 (IPred S) (fun i => ⟨⟨PUnit.unit, q68 (q73.run i)⟩, q74 i⟩) q79 q78 :); (Transfer.doneBase q73.stage _ q80 :) :);
        (Transfer.discharge _ _ q14 _ _ q72 q81 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q67 (Type 1) Type) q82 :)
      have q85 := Transfer.doneClose _ _ q84
      have q86 := @mask._proof_1 S K G qi2 qi3 qi1 (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → Prop) (fun ρ x => ρ.2 x ∈ t) q15 (IPred S) q85)
      have q99 := fun (q1 : ShelfModel.Stage) => have q97 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q95 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → DecidableEq (q2 (q5.run i))) (q7 : Rep q5.stage
        (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q5.run i))) idxDec q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage)
        (Rep.reidx q3 q5) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ι) _ (fun i => ι) q8 (@Transfer.tr_std q5.stage Type ι) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :);
        have q94 := (fun (q11 : Reidx q5.stage) (q12 : (i : ShelfModel.Sample) → q2 (q5.run (q11.run i)) → ι) (q13 : Rep q11.stage b q12) => have q36 := (Transfer.Prog.rep_read _ _ _ _ _ q34 _ (@Transfer.Prog.models_push _ _ _ q14 _ b _ q12
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ S _ (Rep.reidx q3 q5) q11)) q13) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run
        (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q5) q11) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ (fun i => q6 (q11.run i)) q37
        (Rep.reidx q7 q11) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred S) _ q35 _ (fun i x => q12 i x ∈ s ∪ t) q38 q36 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _
        (@mask._proof_1 S K G qi2 qi3 qi1 q35) _ q39 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ q61 _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q38 (@Transfer.Prog.rep_read _ _ _ _ q15 _ q60 _
        (@Transfer.Prog.models_push _ _ _ q14 _ b _ q12 q37 q13))) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q11.run i))) q37 (Rep.reidx (Rep.reidx q3 q5) q11) :);
        have q66 := (@Transfer.Prog.models_push q11.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) q64 q65 (blocks b s) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q11.run i))⟩, q2 (q5.run (q11.run i))⟩)
        (fun i => Matrix.diagonal fun i_1 => if q12 i i_1 ∈ s then 1 else 0) q63 q62 :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _ q86 _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q38 (@Transfer.Prog.rep_read _ _ _ _ q15 _ q85 _
        (@Transfer.Prog.models_push _ _ _ q14 _ b _ q12 q37 q13))) :); have q88 := (@Transfer.Prog.models_push q11.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.2 ρ.1.2
        (MonoidAlgebra K G)) q64 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) q64 q65 (blocks b s)) (blocks b t) (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q11.run i))⟩, q2 (q5.run
        (q11.run i))⟩, Matrix.diagonal fun i_1 => if q12 i i_1 ∈ s then 1 else 0⟩) (fun i => Matrix.diagonal fun i_1 => if q12 i i_1 ∈ t then 1 else 0) q66 q87 :); have q89 := (Transfer.tr_eq _ _ (blocks b (s ∪ t)) _ _ _ q40
        (Transfer.Prog.rep_read _ _ _ _ _ q41 _ q88) :); have q92 := (fun (q90 : ShelfModel.Sample) => @q0 (q2 (q5.run (q11.run q90))) (q6 (q11.run q90)) (q12 q90) :); (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q89 q92) :) :);
        (Transfer.discharge _ _ q14 _ _ q10 q94 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ S _ q2
        (@Transfer.Prog.models_empty q1) q3)) q95 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q97 :)
      exact Transfer.doneClose _ _ q99); rename_i qc2 _ _; clear S qc2 b blocks_union; intro S capture b)
  rw [Matrix.diagonal_add]
  congr 1
  funext x
  by_cases hx : b x ∈ s
  · simp [hx, Set.disjoint_left.mp h hx]
  simp [hx]

lemma finset_sum_block (s : Finset ι) :
    ∑ i ∈ s, block b i = (blocks b ↑s : Op S K G) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, ih, Finset.coe_insert, ← Set.singleton_union,
        blocks_union _ (by simpa), blocks_singleton]

lemma sum_block [Fintype ι] : ∑ i, block b i = (1 : Op S K G) := by
  rw [finset_sum_block, Finset.coe_univ, blocks_univ]

variable (i : ι)

lemma coeff_block_mul (A : Op S K G) (x y : S) (g : Hy G) :
    (block b i * A).coeff x y g = if b x = std i then A.coeff x y g else 0 := by
  rw [block, coeff_mask_mul]
  split_ifs <;> try rfl
  all_goals rename_i h k; (first
                           | (suffices q0 : ∀ {S : Type} (b : S → ι) (x : S), b x = i → ¬b x = i → ∀ (A : Matrix S S (MonoidAlgebra K G)) (y : S) (g : G), DFunLike.coe (A x y).coeff g = 0 from (by
                                 set_option backward.isDefEq.respectTransparency false in
                                 rename_i qi1 _
                                 let q4 := GermKit.U.standard Type
                                 let q11 := Arr S (fixed ι)
                                 let q15 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) b
                                 have q33 := fun (q16 : ShelfModel.Stage) => have q31 := (fun (q17 : ShelfModel.Sample → Type) (q18 : Rep q16 S q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q17
                                   (@Transfer.Prog.models_empty q16) q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ι) _ (fun i => ι) q19 (@Transfer.tr_std q16 Type ι) :);
                                   have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q30 := (fun (q22 : Reidx q16) (q23 : (i : ShelfModel.Sample) → q17 (q22.run i) → ι) (q24 : Rep q22.stage b q23) =>
                                   have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q17 (q22.run i)) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q18 q22) :); have q26 := (Transfer.Prog.models_push _
                                   (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q25 (@Transfer.tr_std q22.stage Type Prop) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :);
                                   have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ι) q11 _ b _ q23 q25 q24 :); have q29 := (@Transfer.Prog.fits q22.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → Prop)
                                   (fun ρ x => ρ.2 x = i) q15 (IPred S) (fun i => ⟨⟨PUnit.unit, q17 (q22.run i)⟩, q23 i⟩) q28 q27 :); (Transfer.doneBase q22.stage _ q29 :) :); (Transfer.discharge _ _ q11 _ _ q21 q30 :) :);
                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 (Type 1) Type) q31 :)
                                 have q34 := Transfer.doneClose _ _ q33
                                 let q35 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → Prop) (fun ρ x => ρ.2 x = i) q15 (IPred S) q34
                                 have q90 := fun (q1 : ShelfModel.Stage) => have q88 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2
                                   (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ι) _ (fun i => ι) q5 (@Transfer.tr_std q1 Type ι) :); have q7 := (Transfer.Prog.rep_readType _
                                   (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q87 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → ι) (q10 : Rep q8.stage b q9) => have q85 := (fun (q12 : Reidx q8.stage)
                                   (q13 : (i : ShelfModel.Sample) → q2 (q8.run (q12.run i))) (q14 : Rep q12.stage x q13) => have q36 := (Transfer.Prog.rep_read _ _ _ _ _ q34 _ (@Transfer.Prog.models_push _ _ _ q11 _ b _ _
                                   (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _ (@Transfer.Prog.models_empty q12.stage) (@Rep.reidx _ q4 _ S _ (Rep.reidx q3 q8) q12)) (@Rep.reidx _ q11 _ b q9 q10 q12)) :);
                                   have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q8) q12) :);
                                   have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q37 (@Transfer.tr_std q12.stage Type Prop) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
                                   (Arr S (fixed Prop)) _ q35 _ (fun i_1 x => q9 (q12.run i_1) x = i) q38 q36 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ x _ q13 q39 q14 :);
                                   have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S (fixed Prop) q35 x) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval q35 x) _ (fun i_1 => q9
                                   (q12.run i_1) (q13 i_1) = i) (@Transfer.Prog.models_empty q12.stage) q41 :); have q43 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q42 :); have q84 := (fun (q44 : Reidx q12.stage)
                                   (q45 : ∀ (i_1 : ShelfModel.Sample), q9 (q12.run (q44.run i_1)) (q13 (q44.run i_1)) = i) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q12.run (q44.run i))))
                                   (@Transfer.Prog.models_empty q44.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q12) q44) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ι) _ (fun i => ι) q46
                                   (@Transfer.tr_std q44.stage Type ι) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ b _ (fun i => q9 (q12.run (q44.run i))) q47 (Rep.reidx (Rep.reidx q10 q12) q44) :);
                                   have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ x _ (fun i => q13 (q44.run i)) q48 (Rep.reidx q14 q44) :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S
                                   (fixed ι) b x) _ q49 :); have q51 := (Transfer.tr_eq _ _ (ieval b x) _ _ _ q50 (@Transfer.tr_std q44.stage ι i) :); have q82 := (fun (q52 : Reidx q44.stage) (q53 : ∀ (i_1 : ShelfModel.Sample), ¬q9 (q12.run
                                   (q44.run (q52.run i_1))) (q13 (q44.run (q52.run i_1))) = i) => have q54 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q12) q44) q52 :); have q55 := (Transfer.Prog.models_push _ (fun ρ =>
                                   Type) q4 _ S _ (fun i => q2 (q8.run (q12.run (q44.run (q52.run i))))) (@Transfer.Prog.models_empty q52.stage) q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run
                                   (q12.run (q44.run (q52.run i))))) q55 q54 :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q56 :); have q81 := (fun (q58 : Reidx q52.stage)
                                   (q59 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run (q12.run (q44.run (q52.run (q58.run i)))))) (q2 (q8.run (q12.run (q44.run (q52.run (q58.run i)))))) (MonoidAlgebra K G)) (q60 : Rep q58.stage A q59) =>
                                   have q79 := (fun (q61 : Reidx q58.stage) (q62 : (i : ShelfModel.Sample) → q2 (q8.run (q12.run (q44.run (q52.run (q58.run (q61.run i))))))) (q63 : Rep q61.stage y q62) =>
                                   have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q12.run (q44.run (q52.run (q58.run (q61.run i))))))) (@Transfer.Prog.models_empty q61.stage) (@Rep.reidx _ q4 _ S _
                                   (@Rep.reidx _ q4 _ S _ q54 q58) q61) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ A _ (fun i => q59 (q61.run i)) q66 (Rep.reidx q60 q61) :);
                                   have q68 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ x _ (fun i => q13 (q44.run (q52.run (q58.run (q61.run i))))) q67 (@Rep.reidx _ S _ x _ (@Rep.reidx _ S _ x _ (@Rep.reidx _ S _ x _
                                   (Rep.reidx q14 q44) q52) q58) q61) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ y _ q62 q68 q63 :); have q77 := (fun (q64 : ShelfModel.Sample → G) (q65 : Rep q61.stage g q64) =>
                                   have q70 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ g _ q64 q69 q65 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 A x y g) _ q70 :);
                                   have q72 := (Transfer.tr_eq _ _ (coeff A x y g) _ _ _ q71 (@Transfer.tr_std q61.stage K 0) :); have q75 := (fun (q73 : ShelfModel.Sample) => q0 _ _ (q45 (q52.run (q58.run (q61.run q73)))) (q53 (q58.run
                                   (q61.run q73))) (q59 (q61.run q73)) (q62 q73) (q64 q73) :); (Transfer.doneBase q61.stage _ (Transfer.finish _ _ q72 q75) :) :); (Transfer.dischargeFixed _ _ _ _ _
                                   (@Transfer.tr_std q61.stage Type G) q77 :) :); (Transfer.discharge _ _ _ _ _ (@Rep.reidx _ q4 _ S _ q54 q58) q79 :) :); (Transfer.discharge _ _ (opObj S K G) _ _ q57 q81 :) :);
                                   (Transfer.dischargeProof _ _ _ k _ (Transfer.tr_not _ _ q51) q82 :) :); (Transfer.dischargeProof _ _ _ h _ q43 q84 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q8) q85 :) :);
                                   (Transfer.discharge _ _ q11 _ _ q7 q87 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q88 :)
                                 exact Transfer.doneClose _ _ q90); rename_i qc2 _ _; clear S qc2 b coeff_block_mul A x y g h k; intro S b x h k A y g)
                           | (suffices q0 : ∀ {S : Type} (b : S → ι) (x : S), ¬(fun x => b x = i) x → b x = i → ∀ (A : Matrix S S (MonoidAlgebra K G)) (y : S) (g : G), 0 = DFunLike.coe (A x y).coeff g from (by
                                 set_option backward.isDefEq.respectTransparency false in
                                 rename_i qi1 _
                                 let q4 := GermKit.U.standard Type
                                 let q11 := Arr S (fixed ι)
                                 let q15 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) b
                                 have q33 := fun (q16 : ShelfModel.Stage) => have q31 := (fun (q17 : ShelfModel.Sample → Type) (q18 : Rep q16 S q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q17
                                   (@Transfer.Prog.models_empty q16) q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ι) _ (fun i => ι) q19 (@Transfer.tr_std q16 Type ι) :);
                                   have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q30 := (fun (q22 : Reidx q16) (q23 : (i : ShelfModel.Sample) → q17 (q22.run i) → ι) (q24 : Rep q22.stage b q23) =>
                                   have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q17 (q22.run i)) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q18 q22) :); have q26 := (Transfer.Prog.models_push _
                                   (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q25 (@Transfer.tr_std q22.stage Type Prop) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :);
                                   have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ι) q11 _ b _ q23 q25 q24 :); have q29 := (@Transfer.Prog.fits q22.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → Prop)
                                   (fun ρ x => ρ.2 x = i) q15 (IPred S) (fun i => ⟨⟨PUnit.unit, q17 (q22.run i)⟩, q23 i⟩) q28 q27 :); (Transfer.doneBase q22.stage _ q29 :) :); (Transfer.discharge _ _ q11 _ _ q21 q30 :) :);
                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 (Type 1) Type) q31 :)
                                 have q34 := Transfer.doneClose _ _ q33
                                 let q35 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → Prop) (fun ρ x => ρ.2 x = i) q15 (IPred S) q34
                                 have q90 := fun (q1 : ShelfModel.Stage) => have q88 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2
                                   (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ι) _ (fun i => ι) q5 (@Transfer.tr_std q1 Type ι) :); have q7 := (Transfer.Prog.rep_readType _
                                   (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q87 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → ι) (q10 : Rep q8.stage b q9) => have q85 := (fun (q12 : Reidx q8.stage)
                                   (q13 : (i : ShelfModel.Sample) → q2 (q8.run (q12.run i))) (q14 : Rep q12.stage x q13) => have q36 := (Transfer.Prog.rep_read _ _ _ _ _ q34 _ (@Transfer.Prog.models_push _ _ _ q11 _ b _ _
                                   (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _ (@Transfer.Prog.models_empty q12.stage) (@Rep.reidx _ q4 _ S _ (Rep.reidx q3 q8) q12)) (@Rep.reidx _ q11 _ b q9 q10 q12)) :);
                                   have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q8) q12) :);
                                   have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q37 (@Transfer.tr_std q12.stage Type Prop) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
                                   (Arr S (fixed Prop)) _ q35 _ (fun i_1 x => q9 (q12.run i_1) x = i) q38 q36 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ x _ q13 q39 q14 :);
                                   have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S (fixed Prop) q35 x) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval q35 x) _ (fun i_1 => q9
                                   (q12.run i_1) (q13 i_1) = i) (@Transfer.Prog.models_empty q12.stage) q41 :); have q43 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q42 :); have q83 := (fun (q44 : Reidx q12.stage)
                                   (q45 : ∀ (i_1 : ShelfModel.Sample), ¬q9 (q12.run (q44.run i_1)) (q13 (q44.run i_1)) = i) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q12.run (q44.run i))))
                                   (@Transfer.Prog.models_empty q44.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q12) q44) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ι) _ (fun i => ι) q46
                                   (@Transfer.tr_std q44.stage Type ι) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ b _ (fun i => q9 (q12.run (q44.run i))) q47 (Rep.reidx (Rep.reidx q10 q12) q44) :);
                                   have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ x _ (fun i => q13 (q44.run i)) q48 (Rep.reidx q14 q44) :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S
                                   (fixed ι) b x) _ q49 :); have q51 := (Transfer.tr_eq _ _ (ieval b x) _ _ _ q50 (@Transfer.tr_std q44.stage ι i) :); have q82 := (fun (q52 : Reidx q44.stage) (q53 : ∀ (i_1 : ShelfModel.Sample), q9 (q12.run
                                   (q44.run (q52.run i_1))) (q13 (q44.run (q52.run i_1))) = i) => have q54 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q12) q44) q52 :); have q55 := (Transfer.Prog.models_push _ (fun ρ =>
                                   Type) q4 _ S _ (fun i => q2 (q8.run (q12.run (q44.run (q52.run i))))) (@Transfer.Prog.models_empty q52.stage) q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run
                                   (q12.run (q44.run (q52.run i))))) q55 q54 :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q56 :); have q81 := (fun (q58 : Reidx q52.stage)
                                   (q59 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run (q12.run (q44.run (q52.run (q58.run i)))))) (q2 (q8.run (q12.run (q44.run (q52.run (q58.run i)))))) (MonoidAlgebra K G)) (q60 : Rep q58.stage A q59) =>
                                   have q79 := (fun (q61 : Reidx q58.stage) (q62 : (i : ShelfModel.Sample) → q2 (q8.run (q12.run (q44.run (q52.run (q58.run (q61.run i))))))) (q63 : Rep q61.stage y q62) =>
                                   have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q12.run (q44.run (q52.run (q58.run (q61.run i))))))) (@Transfer.Prog.models_empty q61.stage) (@Rep.reidx _ q4 _ S _
                                   (@Rep.reidx _ q4 _ S _ q54 q58) q61) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ A _ (fun i => q59 (q61.run i)) q66 (Rep.reidx q60 q61) :);
                                   have q68 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ x _ (fun i => q13 (q44.run (q52.run (q58.run (q61.run i))))) q67 (@Rep.reidx _ S _ x _ (@Rep.reidx _ S _ x _ (@Rep.reidx _ S _ x _
                                   (Rep.reidx q14 q44) q52) q58) q61) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ y _ q62 q68 q63 :); have q77 := (fun (q64 : ShelfModel.Sample → G) (q65 : Rep q61.stage g q64) =>
                                   have q70 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ g _ q64 q69 q65 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 A x y g) _ q70 :);
                                   have q72 := (Transfer.tr_eq _ _ _ (coeff A x y g) _ _ (@Transfer.tr_std q61.stage K 0) q71 :); have q75 := (fun (q73 : ShelfModel.Sample) => q0 _ _ (q45 (q52.run (q58.run (q61.run q73)))) (q53 (q58.run
                                   (q61.run q73))) (q59 (q61.run q73)) (q62 q73) (q64 q73) :); (Transfer.doneBase q61.stage _ (Transfer.finish _ _ q72 q75) :) :); (Transfer.dischargeFixed _ _ _ _ _
                                   (@Transfer.tr_std q61.stage Type G) q77 :) :); (Transfer.discharge _ _ _ _ _ (@Rep.reidx _ q4 _ S _ q54 q58) q79 :) :); (Transfer.discharge _ _ (opObj S K G) _ _ q57 q81 :) :);
                                   (Transfer.dischargeProof _ _ _ k _ q51 q82 :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_not (x ∈ q35) _ q43) q83 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q8) q85 :) :);
                                   (Transfer.discharge _ _ q11 _ _ q7 q87 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q88 :)
                                 exact Transfer.doneClose _ _ q90); rename_i qc2 _ _; clear S qc2 b coeff_block_mul A x y g h k; intro S b x h k A y g)); contradiction

lemma coeff_mul_block (A : Op S K G) (x y : S) (g : Hy G) :
    (A * block b i).coeff x y g = if b y = std i then A.coeff x y g else 0 := by
  rw [block, coeff_mul_mask]
  split_ifs <;> try rfl
  all_goals rename_i h k; (first
                           | (suffices q0 : ∀ {S : Type} (b : S → ι) (y : S), b y = i → ¬b y = i → ∀ (A : Matrix S S (MonoidAlgebra K G)) (x : S) (g : G), DFunLike.coe (A x y).coeff g = 0 from (by
                                 set_option backward.isDefEq.respectTransparency false in
                                 rename_i qi1 _
                                 let q4 := GermKit.U.standard Type
                                 let q11 := Arr S (fixed ι)
                                 let q15 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) b
                                 have q33 := fun (q16 : ShelfModel.Stage) => have q31 := (fun (q17 : ShelfModel.Sample → Type) (q18 : Rep q16 S q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q17
                                   (@Transfer.Prog.models_empty q16) q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ι) _ (fun i => ι) q19 (@Transfer.tr_std q16 Type ι) :);
                                   have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q30 := (fun (q22 : Reidx q16) (q23 : (i : ShelfModel.Sample) → q17 (q22.run i) → ι) (q24 : Rep q22.stage b q23) =>
                                   have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q17 (q22.run i)) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q18 q22) :); have q26 := (Transfer.Prog.models_push _
                                   (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q25 (@Transfer.tr_std q22.stage Type Prop) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :);
                                   have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ι) q11 _ b _ q23 q25 q24 :); have q29 := (@Transfer.Prog.fits q22.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → Prop)
                                   (fun ρ x => ρ.2 x = i) q15 (IPred S) (fun i => ⟨⟨PUnit.unit, q17 (q22.run i)⟩, q23 i⟩) q28 q27 :); (Transfer.doneBase q22.stage _ q29 :) :); (Transfer.discharge _ _ q11 _ _ q21 q30 :) :);
                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 (Type 1) Type) q31 :)
                                 have q34 := Transfer.doneClose _ _ q33
                                 let q35 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → Prop) (fun ρ x => ρ.2 x = i) q15 (IPred S) q34
                                 have q90 := fun (q1 : ShelfModel.Stage) => have q88 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2
                                   (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ι) _ (fun i => ι) q5 (@Transfer.tr_std q1 Type ι) :); have q7 := (Transfer.Prog.rep_readType _
                                   (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q87 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → ι) (q10 : Rep q8.stage b q9) => have q85 := (fun (q12 : Reidx q8.stage)
                                   (q13 : (i : ShelfModel.Sample) → q2 (q8.run (q12.run i))) (q14 : Rep q12.stage y q13) => have q36 := (Transfer.Prog.rep_read _ _ _ _ _ q34 _ (@Transfer.Prog.models_push _ _ _ q11 _ b _ _
                                   (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _ (@Transfer.Prog.models_empty q12.stage) (@Rep.reidx _ q4 _ S _ (Rep.reidx q3 q8) q12)) (@Rep.reidx _ q11 _ b q9 q10 q12)) :);
                                   have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q8) q12) :);
                                   have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q37 (@Transfer.tr_std q12.stage Type Prop) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
                                   (Arr S (fixed Prop)) _ q35 _ (fun i_1 x => q9 (q12.run i_1) x = i) q38 q36 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ y _ q13 q39 q14 :);
                                   have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S (fixed Prop) q35 y) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval q35 y) _ (fun i_1 => q9
                                   (q12.run i_1) (q13 i_1) = i) (@Transfer.Prog.models_empty q12.stage) q41 :); have q43 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q42 :); have q84 := (fun (q44 : Reidx q12.stage)
                                   (q45 : ∀ (i_1 : ShelfModel.Sample), q9 (q12.run (q44.run i_1)) (q13 (q44.run i_1)) = i) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q12.run (q44.run i))))
                                   (@Transfer.Prog.models_empty q44.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q12) q44) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ι) _ (fun i => ι) q46
                                   (@Transfer.tr_std q44.stage Type ι) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ b _ (fun i => q9 (q12.run (q44.run i))) q47 (Rep.reidx (Rep.reidx q10 q12) q44) :);
                                   have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ y _ (fun i => q13 (q44.run i)) q48 (Rep.reidx q14 q44) :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S
                                   (fixed ι) b y) _ q49 :); have q51 := (Transfer.tr_eq _ _ (ieval b y) _ _ _ q50 (@Transfer.tr_std q44.stage ι i) :); have q82 := (fun (q52 : Reidx q44.stage) (q53 : ∀ (i_1 : ShelfModel.Sample), ¬q9 (q12.run
                                   (q44.run (q52.run i_1))) (q13 (q44.run (q52.run i_1))) = i) => have q54 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q12) q44) q52 :); have q55 := (Transfer.Prog.models_push _ (fun ρ =>
                                   Type) q4 _ S _ (fun i => q2 (q8.run (q12.run (q44.run (q52.run i))))) (@Transfer.Prog.models_empty q52.stage) q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run
                                   (q12.run (q44.run (q52.run i))))) q55 q54 :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q56 :); have q81 := (fun (q58 : Reidx q52.stage)
                                   (q59 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run (q12.run (q44.run (q52.run (q58.run i)))))) (q2 (q8.run (q12.run (q44.run (q52.run (q58.run i)))))) (MonoidAlgebra K G)) (q60 : Rep q58.stage A q59) =>
                                   have q79 := (fun (q61 : Reidx q58.stage) (q62 : (i : ShelfModel.Sample) → q2 (q8.run (q12.run (q44.run (q52.run (q58.run (q61.run i))))))) (q63 : Rep q61.stage x q62) =>
                                   have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q12.run (q44.run (q52.run (q58.run (q61.run i))))))) (@Transfer.Prog.models_empty q61.stage) (@Rep.reidx _ q4 _ S _
                                   (@Rep.reidx _ q4 _ S _ q54 q58) q61) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ A _ (fun i => q59 (q61.run i)) q66 (Rep.reidx q60 q61) :);
                                   have q68 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ x _ q62 q67 q63 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ y _ (fun i => q13 (q44.run (q52.run (q58.run
                                   (q61.run i))))) q68 (@Rep.reidx _ S _ y _ (@Rep.reidx _ S _ y _ (@Rep.reidx _ S _ y _ (Rep.reidx q14 q44) q52) q58) q61) :); have q77 := (fun (q64 : ShelfModel.Sample → G) (q65 : Rep q61.stage g q64) =>
                                   have q70 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ g _ q64 q69 q65 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 A x y g) _ q70 :);
                                   have q72 := (Transfer.tr_eq _ _ (coeff A x y g) _ _ _ q71 (@Transfer.tr_std q61.stage K 0) :); have q75 := (fun (q73 : ShelfModel.Sample) => q0 _ _ (q45 (q52.run (q58.run (q61.run q73)))) (q53 (q58.run
                                   (q61.run q73))) (q59 (q61.run q73)) (q62 q73) (q64 q73) :); (Transfer.doneBase q61.stage _ (Transfer.finish _ _ q72 q75) :) :); (Transfer.dischargeFixed _ _ _ _ _
                                   (@Transfer.tr_std q61.stage Type G) q77 :) :); (Transfer.discharge _ _ _ _ _ (@Rep.reidx _ q4 _ S _ q54 q58) q79 :) :); (Transfer.discharge _ _ (opObj S K G) _ _ q57 q81 :) :);
                                   (Transfer.dischargeProof _ _ _ k _ (Transfer.tr_not _ _ q51) q82 :) :); (Transfer.dischargeProof _ _ _ h _ q43 q84 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q8) q85 :) :);
                                   (Transfer.discharge _ _ q11 _ _ q7 q87 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q88 :)
                                 exact Transfer.doneClose _ _ q90); rename_i qc2 _ _; clear S qc2 b coeff_mul_block A x y g h k; intro S b y h k A x g)
                           | (suffices q0 : ∀ {S : Type} (b : S → ι) (y : S), ¬(fun x => b x = i) y → b y = i → ∀ (A : Matrix S S (MonoidAlgebra K G)) (x : S) (g : G), 0 = DFunLike.coe (A x y).coeff g from (by
                                 set_option backward.isDefEq.respectTransparency false in
                                 rename_i qi1 _
                                 let q4 := GermKit.U.standard Type
                                 let q11 := Arr S (fixed ι)
                                 let q15 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) b
                                 have q33 := fun (q16 : ShelfModel.Stage) => have q31 := (fun (q17 : ShelfModel.Sample → Type) (q18 : Rep q16 S q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q17
                                   (@Transfer.Prog.models_empty q16) q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ι) _ (fun i => ι) q19 (@Transfer.tr_std q16 Type ι) :);
                                   have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q30 := (fun (q22 : Reidx q16) (q23 : (i : ShelfModel.Sample) → q17 (q22.run i) → ι) (q24 : Rep q22.stage b q23) =>
                                   have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q17 (q22.run i)) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q18 q22) :); have q26 := (Transfer.Prog.models_push _
                                   (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q25 (@Transfer.tr_std q22.stage Type Prop) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :);
                                   have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ι) q11 _ b _ q23 q25 q24 :); have q29 := (@Transfer.Prog.fits q22.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → Prop)
                                   (fun ρ x => ρ.2 x = i) q15 (IPred S) (fun i => ⟨⟨PUnit.unit, q17 (q22.run i)⟩, q23 i⟩) q28 q27 :); (Transfer.doneBase q22.stage _ q29 :) :); (Transfer.discharge _ _ q11 _ _ q21 q30 :) :);
                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 (Type 1) Type) q31 :)
                                 have q34 := Transfer.doneClose _ _ q33
                                 let q35 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → Prop) (fun ρ x => ρ.2 x = i) q15 (IPred S) q34
                                 have q90 := fun (q1 : ShelfModel.Stage) => have q88 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2
                                   (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ι) _ (fun i => ι) q5 (@Transfer.tr_std q1 Type ι) :); have q7 := (Transfer.Prog.rep_readType _
                                   (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q87 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → ι) (q10 : Rep q8.stage b q9) => have q85 := (fun (q12 : Reidx q8.stage)
                                   (q13 : (i : ShelfModel.Sample) → q2 (q8.run (q12.run i))) (q14 : Rep q12.stage y q13) => have q36 := (Transfer.Prog.rep_read _ _ _ _ _ q34 _ (@Transfer.Prog.models_push _ _ _ q11 _ b _ _
                                   (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _ (@Transfer.Prog.models_empty q12.stage) (@Rep.reidx _ q4 _ S _ (Rep.reidx q3 q8) q12)) (@Rep.reidx _ q11 _ b q9 q10 q12)) :);
                                   have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q8) q12) :);
                                   have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q37 (@Transfer.tr_std q12.stage Type Prop) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
                                   (Arr S (fixed Prop)) _ q35 _ (fun i_1 x => q9 (q12.run i_1) x = i) q38 q36 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ y _ q13 q39 q14 :);
                                   have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S (fixed Prop) q35 y) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval q35 y) _ (fun i_1 => q9
                                   (q12.run i_1) (q13 i_1) = i) (@Transfer.Prog.models_empty q12.stage) q41 :); have q43 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q42 :); have q83 := (fun (q44 : Reidx q12.stage)
                                   (q45 : ∀ (i_1 : ShelfModel.Sample), ¬q9 (q12.run (q44.run i_1)) (q13 (q44.run i_1)) = i) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q12.run (q44.run i))))
                                   (@Transfer.Prog.models_empty q44.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q12) q44) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ι) _ (fun i => ι) q46
                                   (@Transfer.tr_std q44.stage Type ι) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ b _ (fun i => q9 (q12.run (q44.run i))) q47 (Rep.reidx (Rep.reidx q10 q12) q44) :);
                                   have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ y _ (fun i => q13 (q44.run i)) q48 (Rep.reidx q14 q44) :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S
                                   (fixed ι) b y) _ q49 :); have q51 := (Transfer.tr_eq _ _ (ieval b y) _ _ _ q50 (@Transfer.tr_std q44.stage ι i) :); have q82 := (fun (q52 : Reidx q44.stage) (q53 : ∀ (i_1 : ShelfModel.Sample), q9 (q12.run
                                   (q44.run (q52.run i_1))) (q13 (q44.run (q52.run i_1))) = i) => have q54 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q12) q44) q52 :); have q55 := (Transfer.Prog.models_push _ (fun ρ =>
                                   Type) q4 _ S _ (fun i => q2 (q8.run (q12.run (q44.run (q52.run i))))) (@Transfer.Prog.models_empty q52.stage) q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run
                                   (q12.run (q44.run (q52.run i))))) q55 q54 :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q56 :); have q81 := (fun (q58 : Reidx q52.stage)
                                   (q59 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run (q12.run (q44.run (q52.run (q58.run i)))))) (q2 (q8.run (q12.run (q44.run (q52.run (q58.run i)))))) (MonoidAlgebra K G)) (q60 : Rep q58.stage A q59) =>
                                   have q79 := (fun (q61 : Reidx q58.stage) (q62 : (i : ShelfModel.Sample) → q2 (q8.run (q12.run (q44.run (q52.run (q58.run (q61.run i))))))) (q63 : Rep q61.stage x q62) =>
                                   have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q12.run (q44.run (q52.run (q58.run (q61.run i))))))) (@Transfer.Prog.models_empty q61.stage) (@Rep.reidx _ q4 _ S _
                                   (@Rep.reidx _ q4 _ S _ q54 q58) q61) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ A _ (fun i => q59 (q61.run i)) q66 (Rep.reidx q60 q61) :);
                                   have q68 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ x _ q62 q67 q63 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ y _ (fun i => q13 (q44.run (q52.run (q58.run
                                   (q61.run i))))) q68 (@Rep.reidx _ S _ y _ (@Rep.reidx _ S _ y _ (@Rep.reidx _ S _ y _ (Rep.reidx q14 q44) q52) q58) q61) :); have q77 := (fun (q64 : ShelfModel.Sample → G) (q65 : Rep q61.stage g q64) =>
                                   have q70 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ g _ q64 q69 q65 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 A x y g) _ q70 :);
                                   have q72 := (Transfer.tr_eq _ _ _ (coeff A x y g) _ _ (@Transfer.tr_std q61.stage K 0) q71 :); have q75 := (fun (q73 : ShelfModel.Sample) => q0 _ _ (q45 (q52.run (q58.run (q61.run q73)))) (q53 (q58.run
                                   (q61.run q73))) (q59 (q61.run q73)) (q62 q73) (q64 q73) :); (Transfer.doneBase q61.stage _ (Transfer.finish _ _ q72 q75) :) :); (Transfer.dischargeFixed _ _ _ _ _
                                   (@Transfer.tr_std q61.stage Type G) q77 :) :); (Transfer.discharge _ _ _ _ _ (@Rep.reidx _ q4 _ S _ q54 q58) q79 :) :); (Transfer.discharge _ _ (opObj S K G) _ _ q57 q81 :) :);
                                   (Transfer.dischargeProof _ _ _ k _ q51 q82 :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_not (y ∈ q35) _ q43) q83 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q8) q85 :) :);
                                   (Transfer.discharge _ _ q11 _ _ q7 q87 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q88 :)
                                 exact Transfer.doneClose _ _ q90); rename_i qc2 _ _; clear S qc2 b coeff_mul_block A x y g h k; intro S b y h k A x g)); contradiction

@[simp] lemma pure_block : (block b i : Op S K G).Pure := pure_mask _

@[simp] lemma good_block [NumberField K] (n : ℕˢ) :
    (block b i : Op S K G).Good n := good_mask _

@[simp] lemma cost_block [NumberField K] (n : ℕˢ) :
    (block b i : Op S K G).cost n = 0 := cost_mask ..

@[simp] lemma rat_block [NumberField K] (n : ℕˢ) :
    (block b i : Op S K G).Rat n := rat_mask _

variable (s : Set ι)

lemma coeff_blocks_mul (A : Op S K G) (x y : S) (g : Hy G) :
    (blocks b s * A).coeff x y g = if (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ι)) × (delta% (delta% ρ.1).2)) (fun ρ => (delta% (delta% ρ.1).2) (delta% ρ.2) ∈ s) (Transfer.Prog.push
      ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ι)) (fun ρ => (delta% (delta% ρ.1).2)) S (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2) → ι) (Arr S (fixed ι)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty S) b) x)) then A.coeff x y g else 0 := by
  rw [blocks, coeff_mask_mul]
  split_ifs <;> try rfl
  all_goals rename_i h k; (first
                           | (suffices q0 : ∀ {S : Type} (b : S → ι) (x : S), b x ∈ s → b x ∉ s → ∀ (A : Matrix S S (MonoidAlgebra K G)) (y : S) (g : G), DFunLike.coe (A x y).coeff g = 0 from (by
                                 set_option backward.isDefEq.respectTransparency false in
                                 rename_i qi1 _
                                 let q4 := GermKit.U.standard Type
                                 let q11 := Arr S (fixed ι)
                                 let q15 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) b
                                 have q33 := fun (q16 : ShelfModel.Stage) => have q31 := (fun (q17 : ShelfModel.Sample → Type) (q18 : Rep q16 S q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q17
                                   (@Transfer.Prog.models_empty q16) q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ι) _ (fun i => ι) q19 (@Transfer.tr_std q16 Type ι) :);
                                   have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q30 := (fun (q22 : Reidx q16) (q23 : (i : ShelfModel.Sample) → q17 (q22.run i) → ι) (q24 : Rep q22.stage b q23) =>
                                   have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q17 (q22.run i)) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q18 q22) :); have q26 := (Transfer.Prog.models_push _
                                   (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q25 (@Transfer.tr_std q22.stage Type Prop) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :);
                                   have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ι) q11 _ b _ q23 q25 q24 :); have q29 := (@Transfer.Prog.fits q22.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → Prop)
                                   (fun ρ x => ρ.2 x ∈ s) q15 (IPred S) (fun i => ⟨⟨PUnit.unit, q17 (q22.run i)⟩, q23 i⟩) q28 q27 :); (Transfer.doneBase q22.stage _ q29 :) :); (Transfer.discharge _ _ q11 _ _ q21 q30 :) :);
                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 (Type 1) Type) q31 :)
                                 have q34 := Transfer.doneClose _ _ q33
                                 let q35 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → Prop) (fun ρ x => ρ.2 x ∈ s) q15 (IPred S) q34
                                 have q88 := fun (q1 : ShelfModel.Stage) => have q86 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2
                                   (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ι) _ (fun i => ι) q5 (@Transfer.tr_std q1 Type ι) :); have q7 := (Transfer.Prog.rep_readType _
                                   (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q85 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → ι) (q10 : Rep q8.stage b q9) => have q83 := (fun (q12 : Reidx q8.stage)
                                   (q13 : (i : ShelfModel.Sample) → q2 (q8.run (q12.run i))) (q14 : Rep q12.stage x q13) => have q36 := (Transfer.Prog.rep_read _ _ _ _ _ q34 _ (@Transfer.Prog.models_push _ _ _ q11 _ b _ _
                                   (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _ (@Transfer.Prog.models_empty q12.stage) (@Rep.reidx _ q4 _ S _ (Rep.reidx q3 q8) q12)) (@Rep.reidx _ q11 _ b q9 q10 q12)) :);
                                   have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q8) q12) :);
                                   have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q37 (@Transfer.tr_std q12.stage Type Prop) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
                                   (Arr S (fixed Prop)) _ q35 _ (fun i x => q9 (q12.run i) x ∈ s) q38 q36 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ x _ q13 q39 q14 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _
                                   (@ieval._proof_1 S (fixed Prop) q35 x) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval q35 x) _ (fun i => q9 (q12.run i) (q13 i) ∈ s)
                                   (@Transfer.Prog.models_empty q12.stage) q41 :); have q43 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q42 :); have q82 := (fun (q44 : Reidx q12.stage) (q45 : ∀ (i : ShelfModel.Sample), q9 (q12.run
                                   (q44.run i)) (q13 (q44.run i)) ∈ s) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q12.run (q44.run i)))) (@Transfer.Prog.models_empty q44.stage) (Rep.reidx
                                   (Rep.reidx (Rep.reidx q3 q8) q12) q44) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ι) q11 _ b _ (fun i => q9 (q12.run (q44.run i))) q46 (Rep.reidx (Rep.reidx q10 q12) q44) :);
                                   have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ x _ (fun i => q13 (q44.run i)) q47 (Rep.reidx q14 q44) :); have q49 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ρ.2 ∈ s) _ _ q48 :);
                                   have q80 := (fun (q50 : Reidx q44.stage) (q51 : ∀ (i : ShelfModel.Sample), q9 (q12.run (q44.run (q50.run i))) (q13 (q44.run (q50.run i))) ∉ s) => have q52 := (Rep.reidx (Rep.reidx (Rep.reidx
                                   (Rep.reidx q3 q8) q12) q44) q50 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q12.run (q44.run (q50.run i))))) (@Transfer.Prog.models_empty q50.stage) q52 :);
                                   have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q12.run (q44.run (q50.run i))))) q53 q52 :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
                                   (MonoidAlgebra K G)) _ _ q54 :); have q79 := (fun (q56 : Reidx q50.stage) (q57 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run (q12.run (q44.run (q50.run (q56.run i)))))) (q2 (q8.run (q12.run (q44.run
                                   (q50.run (q56.run i)))))) (MonoidAlgebra K G)) (q58 : Rep q56.stage A q57) => have q77 := (fun (q59 : Reidx q56.stage) (q60 : (i : ShelfModel.Sample) → q2 (q8.run (q12.run (q44.run (q50.run (q56.run
                                   (q59.run i))))))) (q61 : Rep q59.stage y q60) => have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q12.run (q44.run (q50.run (q56.run (q59.run i)))))))
                                   (@Transfer.Prog.models_empty q59.stage) (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ q52 q56) q59) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G))
                                   (opObj S K G) _ A _ (fun i => q57 (q59.run i)) q64 (Rep.reidx q58 q59) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ x _ (fun i => q13 (q44.run (q50.run (q56.run (q59.run i))))) q65
                                   (@Rep.reidx _ S _ x _ (@Rep.reidx _ S _ x _ (@Rep.reidx _ S _ x _ (Rep.reidx q14 q44) q50) q56) q59) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ y _ q60 q66 q61 :); have q75 := (fun
                                   (q62 : ShelfModel.Sample → G) (q63 : Rep q59.stage g q62) => have q68 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ g _ q62 q67 q63 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _
                                   (@coeff._proof_1 S K G qi1 A x y g) _ q68 :); have q70 := (Transfer.tr_eq _ _ (coeff A x y g) _ _ _ q69 (@Transfer.tr_std q59.stage K 0) :); have q73 := (fun (q71 : ShelfModel.Sample) => q0 _ _ (q45
                                   (q50.run (q56.run (q59.run q71)))) (q51 (q56.run (q59.run q71))) (q57 (q59.run q71)) (q60 q71) (q62 q71) :); (Transfer.doneBase q59.stage _ (Transfer.finish _ _ q70 q73) :) :);
                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q59.stage Type G) q75 :) :); (Transfer.discharge _ _ _ _ _ (@Rep.reidx _ q4 _ S _ q52 q56) q77 :) :); (Transfer.discharge _ _
                                   (opObj S K G) _ _ q55 q79 :) :); (Transfer.dischargeProof _ _ _ k _ (Transfer.tr_not _ _ q49) q80 :) :); (Transfer.dischargeProof _ _ _ h _ q43 q82 :) :); (Transfer.discharge _ _ _ _ _
                                   (Rep.reidx q3 q8) q83 :) :); (Transfer.discharge _ _ q11 _ _ q7 q85 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q86 :)
                                 exact Transfer.doneClose _ _ q88); rename_i qc2 _ _; clear S qc2 b coeff_blocks_mul A x y g h k; intro S b x h k A y g)
                           | (suffices q0 : ∀ {S : Type} (b : S → ι) (x : S), ¬(fun x => b x ∈ s) x → b x ∈ s → ∀ (A : Matrix S S (MonoidAlgebra K G)) (y : S) (g : G), 0 = DFunLike.coe (A x y).coeff g from (by
                                 set_option backward.isDefEq.respectTransparency false in
                                 rename_i qi1 _
                                 let q4 := GermKit.U.standard Type
                                 let q11 := Arr S (fixed ι)
                                 let q15 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) b
                                 have q33 := fun (q16 : ShelfModel.Stage) => have q31 := (fun (q17 : ShelfModel.Sample → Type) (q18 : Rep q16 S q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q17
                                   (@Transfer.Prog.models_empty q16) q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ι) _ (fun i => ι) q19 (@Transfer.tr_std q16 Type ι) :);
                                   have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q30 := (fun (q22 : Reidx q16) (q23 : (i : ShelfModel.Sample) → q17 (q22.run i) → ι) (q24 : Rep q22.stage b q23) =>
                                   have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q17 (q22.run i)) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q18 q22) :); have q26 := (Transfer.Prog.models_push _
                                   (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q25 (@Transfer.tr_std q22.stage Type Prop) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :);
                                   have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ι) q11 _ b _ q23 q25 q24 :); have q29 := (@Transfer.Prog.fits q22.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → Prop)
                                   (fun ρ x => ρ.2 x ∈ s) q15 (IPred S) (fun i => ⟨⟨PUnit.unit, q17 (q22.run i)⟩, q23 i⟩) q28 q27 :); (Transfer.doneBase q22.stage _ q29 :) :); (Transfer.discharge _ _ q11 _ _ q21 q30 :) :);
                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 (Type 1) Type) q31 :)
                                 have q34 := Transfer.doneClose _ _ q33
                                 let q35 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → Prop) (fun ρ x => ρ.2 x ∈ s) q15 (IPred S) q34
                                 have q88 := fun (q1 : ShelfModel.Stage) => have q86 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2
                                   (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ι) _ (fun i => ι) q5 (@Transfer.tr_std q1 Type ι) :); have q7 := (Transfer.Prog.rep_readType _
                                   (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q85 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → ι) (q10 : Rep q8.stage b q9) => have q83 := (fun (q12 : Reidx q8.stage)
                                   (q13 : (i : ShelfModel.Sample) → q2 (q8.run (q12.run i))) (q14 : Rep q12.stage x q13) => have q36 := (Transfer.Prog.rep_read _ _ _ _ _ q34 _ (@Transfer.Prog.models_push _ _ _ q11 _ b _ _
                                   (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _ (@Transfer.Prog.models_empty q12.stage) (@Rep.reidx _ q4 _ S _ (Rep.reidx q3 q8) q12)) (@Rep.reidx _ q11 _ b q9 q10 q12)) :);
                                   have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q8) q12) :);
                                   have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q37 (@Transfer.tr_std q12.stage Type Prop) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
                                   (Arr S (fixed Prop)) _ q35 _ (fun i x => q9 (q12.run i) x ∈ s) q38 q36 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ x _ q13 q39 q14 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _
                                   (@ieval._proof_1 S (fixed Prop) q35 x) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval q35 x) _ (fun i => q9 (q12.run i) (q13 i) ∈ s)
                                   (@Transfer.Prog.models_empty q12.stage) q41 :); have q43 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q42 :); have q81 := (fun (q44 : Reidx q12.stage) (q45 : ∀ (i : ShelfModel.Sample), q9 (q12.run
                                   (q44.run i)) (q13 (q44.run i)) ∉ s) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q12.run (q44.run i)))) (@Transfer.Prog.models_empty q44.stage) (Rep.reidx
                                   (Rep.reidx (Rep.reidx q3 q8) q12) q44) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ι) q11 _ b _ (fun i => q9 (q12.run (q44.run i))) q46 (Rep.reidx (Rep.reidx q10 q12) q44) :);
                                   have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ x _ (fun i => q13 (q44.run i)) q47 (Rep.reidx q14 q44) :); have q49 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ρ.2 ∈ s) _ _ q48 :);
                                   have q80 := (fun (q50 : Reidx q44.stage) (q51 : ∀ (i : ShelfModel.Sample), q9 (q12.run (q44.run (q50.run i))) (q13 (q44.run (q50.run i))) ∈ s) => have q52 := (Rep.reidx (Rep.reidx (Rep.reidx
                                   (Rep.reidx q3 q8) q12) q44) q50 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q12.run (q44.run (q50.run i))))) (@Transfer.Prog.models_empty q50.stage) q52 :);
                                   have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q12.run (q44.run (q50.run i))))) q53 q52 :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
                                   (MonoidAlgebra K G)) _ _ q54 :); have q79 := (fun (q56 : Reidx q50.stage) (q57 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run (q12.run (q44.run (q50.run (q56.run i)))))) (q2 (q8.run (q12.run (q44.run
                                   (q50.run (q56.run i)))))) (MonoidAlgebra K G)) (q58 : Rep q56.stage A q57) => have q77 := (fun (q59 : Reidx q56.stage) (q60 : (i : ShelfModel.Sample) → q2 (q8.run (q12.run (q44.run (q50.run (q56.run
                                   (q59.run i))))))) (q61 : Rep q59.stage y q60) => have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q12.run (q44.run (q50.run (q56.run (q59.run i)))))))
                                   (@Transfer.Prog.models_empty q59.stage) (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ q52 q56) q59) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G))
                                   (opObj S K G) _ A _ (fun i => q57 (q59.run i)) q64 (Rep.reidx q58 q59) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ x _ (fun i => q13 (q44.run (q50.run (q56.run (q59.run i))))) q65
                                   (@Rep.reidx _ S _ x _ (@Rep.reidx _ S _ x _ (@Rep.reidx _ S _ x _ (Rep.reidx q14 q44) q50) q56) q59) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ y _ q60 q66 q61 :); have q75 := (fun
                                   (q62 : ShelfModel.Sample → G) (q63 : Rep q59.stage g q62) => have q68 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ g _ q62 q67 q63 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _
                                   (@coeff._proof_1 S K G qi1 A x y g) _ q68 :); have q70 := (Transfer.tr_eq _ _ _ (coeff A x y g) _ _ (@Transfer.tr_std q59.stage K 0) q69 :); have q73 := (fun (q71 : ShelfModel.Sample) => q0 _ _ (q45
                                   (q50.run (q56.run (q59.run q71)))) (q51 (q56.run (q59.run q71))) (q57 (q59.run q71)) (q60 q71) (q62 q71) :); (Transfer.doneBase q59.stage _ (Transfer.finish _ _ q70 q73) :) :);
                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q59.stage Type G) q75 :) :); (Transfer.discharge _ _ _ _ _ (@Rep.reidx _ q4 _ S _ q52 q56) q77 :) :); (Transfer.discharge _ _
                                   (opObj S K G) _ _ q55 q79 :) :); (Transfer.dischargeProof _ _ _ k _ q49 q80 :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_not (x ∈ q35) _ q43) q81 :) :); (Transfer.discharge _ _ _ _ _
                                   (Rep.reidx q3 q8) q83 :) :); (Transfer.discharge _ _ q11 _ _ q7 q85 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q86 :)
                                 exact Transfer.doneClose _ _ q88); rename_i qc2 _ _; clear S qc2 b coeff_blocks_mul A x y g h k; intro S b x h k A y g)); contradiction

lemma coeff_mul_blocks (A : Op S K G) (x y : S) (g : Hy G) :
    (A * blocks b s).coeff x y g = if (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ι)) × (delta% (delta% ρ.1).2)) (fun ρ => (delta% (delta% ρ.1).2) (delta% ρ.2) ∈ s) (Transfer.Prog.push
      ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ι)) (fun ρ => (delta% (delta% ρ.1).2)) S (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2) → ι) (Arr S (fixed ι)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty S) b) y)) then A.coeff x y g else 0 := by
  rw [blocks, coeff_mul_mask]
  split_ifs <;> try rfl
  all_goals rename_i h k; (first
                           | (suffices q0 : ∀ {S : Type} (b : S → ι) (y : S), b y ∈ s → b y ∉ s → ∀ (A : Matrix S S (MonoidAlgebra K G)) (x : S) (g : G), DFunLike.coe (A x y).coeff g = 0 from (by
                                 set_option backward.isDefEq.respectTransparency false in
                                 rename_i qi1 _
                                 let q4 := GermKit.U.standard Type
                                 let q11 := Arr S (fixed ι)
                                 let q15 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) b
                                 have q33 := fun (q16 : ShelfModel.Stage) => have q31 := (fun (q17 : ShelfModel.Sample → Type) (q18 : Rep q16 S q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q17
                                   (@Transfer.Prog.models_empty q16) q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ι) _ (fun i => ι) q19 (@Transfer.tr_std q16 Type ι) :);
                                   have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q30 := (fun (q22 : Reidx q16) (q23 : (i : ShelfModel.Sample) → q17 (q22.run i) → ι) (q24 : Rep q22.stage b q23) =>
                                   have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q17 (q22.run i)) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q18 q22) :); have q26 := (Transfer.Prog.models_push _
                                   (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q25 (@Transfer.tr_std q22.stage Type Prop) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :);
                                   have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ι) q11 _ b _ q23 q25 q24 :); have q29 := (@Transfer.Prog.fits q22.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → Prop)
                                   (fun ρ x => ρ.2 x ∈ s) q15 (IPred S) (fun i => ⟨⟨PUnit.unit, q17 (q22.run i)⟩, q23 i⟩) q28 q27 :); (Transfer.doneBase q22.stage _ q29 :) :); (Transfer.discharge _ _ q11 _ _ q21 q30 :) :);
                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 (Type 1) Type) q31 :)
                                 have q34 := Transfer.doneClose _ _ q33
                                 let q35 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → Prop) (fun ρ x => ρ.2 x ∈ s) q15 (IPred S) q34
                                 have q88 := fun (q1 : ShelfModel.Stage) => have q86 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2
                                   (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ι) _ (fun i => ι) q5 (@Transfer.tr_std q1 Type ι) :); have q7 := (Transfer.Prog.rep_readType _
                                   (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q85 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → ι) (q10 : Rep q8.stage b q9) => have q83 := (fun (q12 : Reidx q8.stage)
                                   (q13 : (i : ShelfModel.Sample) → q2 (q8.run (q12.run i))) (q14 : Rep q12.stage y q13) => have q36 := (Transfer.Prog.rep_read _ _ _ _ _ q34 _ (@Transfer.Prog.models_push _ _ _ q11 _ b _ _
                                   (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _ (@Transfer.Prog.models_empty q12.stage) (@Rep.reidx _ q4 _ S _ (Rep.reidx q3 q8) q12)) (@Rep.reidx _ q11 _ b q9 q10 q12)) :);
                                   have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q8) q12) :);
                                   have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q37 (@Transfer.tr_std q12.stage Type Prop) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
                                   (Arr S (fixed Prop)) _ q35 _ (fun i x => q9 (q12.run i) x ∈ s) q38 q36 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ y _ q13 q39 q14 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _
                                   (@ieval._proof_1 S (fixed Prop) q35 y) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval q35 y) _ (fun i => q9 (q12.run i) (q13 i) ∈ s)
                                   (@Transfer.Prog.models_empty q12.stage) q41 :); have q43 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q42 :); have q82 := (fun (q44 : Reidx q12.stage) (q45 : ∀ (i : ShelfModel.Sample), q9 (q12.run
                                   (q44.run i)) (q13 (q44.run i)) ∈ s) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q12.run (q44.run i)))) (@Transfer.Prog.models_empty q44.stage) (Rep.reidx
                                   (Rep.reidx (Rep.reidx q3 q8) q12) q44) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ι) q11 _ b _ (fun i => q9 (q12.run (q44.run i))) q46 (Rep.reidx (Rep.reidx q10 q12) q44) :);
                                   have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ y _ (fun i => q13 (q44.run i)) q47 (Rep.reidx q14 q44) :); have q49 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ρ.2 ∈ s) _ _ q48 :);
                                   have q80 := (fun (q50 : Reidx q44.stage) (q51 : ∀ (i : ShelfModel.Sample), q9 (q12.run (q44.run (q50.run i))) (q13 (q44.run (q50.run i))) ∉ s) => have q52 := (Rep.reidx (Rep.reidx (Rep.reidx
                                   (Rep.reidx q3 q8) q12) q44) q50 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q12.run (q44.run (q50.run i))))) (@Transfer.Prog.models_empty q50.stage) q52 :);
                                   have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q12.run (q44.run (q50.run i))))) q53 q52 :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
                                   (MonoidAlgebra K G)) _ _ q54 :); have q79 := (fun (q56 : Reidx q50.stage) (q57 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run (q12.run (q44.run (q50.run (q56.run i)))))) (q2 (q8.run (q12.run (q44.run
                                   (q50.run (q56.run i)))))) (MonoidAlgebra K G)) (q58 : Rep q56.stage A q57) => have q77 := (fun (q59 : Reidx q56.stage) (q60 : (i : ShelfModel.Sample) → q2 (q8.run (q12.run (q44.run (q50.run (q56.run
                                   (q59.run i))))))) (q61 : Rep q59.stage x q60) => have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q12.run (q44.run (q50.run (q56.run (q59.run i)))))))
                                   (@Transfer.Prog.models_empty q59.stage) (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ q52 q56) q59) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G))
                                   (opObj S K G) _ A _ (fun i => q57 (q59.run i)) q64 (Rep.reidx q58 q59) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ x _ q60 q65 q61 :); have q67 := (Transfer.Prog.models_push _
                                   (fun ρ => ρ.1.1.2) S _ y _ (fun i => q13 (q44.run (q50.run (q56.run (q59.run i))))) q66 (@Rep.reidx _ S _ y _ (@Rep.reidx _ S _ y _ (@Rep.reidx _ S _ y _ (Rep.reidx q14 q44) q50) q56) q59) :);
                                   have q75 := (fun (q62 : ShelfModel.Sample → G) (q63 : Rep q59.stage g q62) => have q68 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ g _ q62 q67 q63 :);
                                   have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 A x y g) _ q68 :); have q70 := (Transfer.tr_eq _ _ (coeff A x y g) _ _ _ q69 (@Transfer.tr_std q59.stage K 0) :); have q73 := (fun
                                   (q71 : ShelfModel.Sample) => q0 _ _ (q45 (q50.run (q56.run (q59.run q71)))) (q51 (q56.run (q59.run q71))) (q57 (q59.run q71)) (q60 q71) (q62 q71) :); (Transfer.doneBase q59.stage _
                                   (Transfer.finish _ _ q70 q73) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q59.stage Type G) q75 :) :); (Transfer.discharge _ _ _ _ _ (@Rep.reidx _ q4 _ S _ q52 q56) q77 :) :);
                                   (Transfer.discharge _ _ (opObj S K G) _ _ q55 q79 :) :); (Transfer.dischargeProof _ _ _ k _ (Transfer.tr_not _ _ q49) q80 :) :); (Transfer.dischargeProof _ _ _ h _ q43 q82 :) :);
                                   (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q8) q83 :) :); (Transfer.discharge _ _ q11 _ _ q7 q85 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q86 :)
                                 exact Transfer.doneClose _ _ q88); rename_i qc2 _ _; clear S qc2 b coeff_mul_blocks A x y g h k; intro S b y h k A x g)
                           | (suffices q0 : ∀ {S : Type} (b : S → ι) (y : S), ¬(fun x => b x ∈ s) y → b y ∈ s → ∀ (A : Matrix S S (MonoidAlgebra K G)) (x : S) (g : G), 0 = DFunLike.coe (A x y).coeff g from (by
                                 set_option backward.isDefEq.respectTransparency false in
                                 rename_i qi1 _
                                 let q4 := GermKit.U.standard Type
                                 let q11 := Arr S (fixed ι)
                                 let q15 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) b
                                 have q33 := fun (q16 : ShelfModel.Stage) => have q31 := (fun (q17 : ShelfModel.Sample → Type) (q18 : Rep q16 S q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q17
                                   (@Transfer.Prog.models_empty q16) q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ι) _ (fun i => ι) q19 (@Transfer.tr_std q16 Type ι) :);
                                   have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q30 := (fun (q22 : Reidx q16) (q23 : (i : ShelfModel.Sample) → q17 (q22.run i) → ι) (q24 : Rep q22.stage b q23) =>
                                   have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q17 (q22.run i)) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q18 q22) :); have q26 := (Transfer.Prog.models_push _
                                   (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q25 (@Transfer.tr_std q22.stage Type Prop) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :);
                                   have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ι) q11 _ b _ q23 q25 q24 :); have q29 := (@Transfer.Prog.fits q22.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → Prop)
                                   (fun ρ x => ρ.2 x ∈ s) q15 (IPred S) (fun i => ⟨⟨PUnit.unit, q17 (q22.run i)⟩, q23 i⟩) q28 q27 :); (Transfer.doneBase q22.stage _ q29 :) :); (Transfer.discharge _ _ q11 _ _ q21 q30 :) :);
                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 (Type 1) Type) q31 :)
                                 have q34 := Transfer.doneClose _ _ q33
                                 let q35 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → Prop) (fun ρ x => ρ.2 x ∈ s) q15 (IPred S) q34
                                 have q88 := fun (q1 : ShelfModel.Stage) => have q86 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2
                                   (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ι) _ (fun i => ι) q5 (@Transfer.tr_std q1 Type ι) :); have q7 := (Transfer.Prog.rep_readType _
                                   (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q85 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → ι) (q10 : Rep q8.stage b q9) => have q83 := (fun (q12 : Reidx q8.stage)
                                   (q13 : (i : ShelfModel.Sample) → q2 (q8.run (q12.run i))) (q14 : Rep q12.stage y q13) => have q36 := (Transfer.Prog.rep_read _ _ _ _ _ q34 _ (@Transfer.Prog.models_push _ _ _ q11 _ b _ _
                                   (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _ (@Transfer.Prog.models_empty q12.stage) (@Rep.reidx _ q4 _ S _ (Rep.reidx q3 q8) q12)) (@Rep.reidx _ q11 _ b q9 q10 q12)) :);
                                   have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q8) q12) :);
                                   have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q37 (@Transfer.tr_std q12.stage Type Prop) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
                                   (Arr S (fixed Prop)) _ q35 _ (fun i x => q9 (q12.run i) x ∈ s) q38 q36 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ y _ q13 q39 q14 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _
                                   (@ieval._proof_1 S (fixed Prop) q35 y) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval q35 y) _ (fun i => q9 (q12.run i) (q13 i) ∈ s)
                                   (@Transfer.Prog.models_empty q12.stage) q41 :); have q43 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q42 :); have q81 := (fun (q44 : Reidx q12.stage) (q45 : ∀ (i : ShelfModel.Sample), q9 (q12.run
                                   (q44.run i)) (q13 (q44.run i)) ∉ s) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q12.run (q44.run i)))) (@Transfer.Prog.models_empty q44.stage) (Rep.reidx
                                   (Rep.reidx (Rep.reidx q3 q8) q12) q44) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ι) q11 _ b _ (fun i => q9 (q12.run (q44.run i))) q46 (Rep.reidx (Rep.reidx q10 q12) q44) :);
                                   have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ y _ (fun i => q13 (q44.run i)) q47 (Rep.reidx q14 q44) :); have q49 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ρ.2 ∈ s) _ _ q48 :);
                                   have q80 := (fun (q50 : Reidx q44.stage) (q51 : ∀ (i : ShelfModel.Sample), q9 (q12.run (q44.run (q50.run i))) (q13 (q44.run (q50.run i))) ∈ s) => have q52 := (Rep.reidx (Rep.reidx (Rep.reidx
                                   (Rep.reidx q3 q8) q12) q44) q50 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q12.run (q44.run (q50.run i))))) (@Transfer.Prog.models_empty q50.stage) q52 :);
                                   have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q12.run (q44.run (q50.run i))))) q53 q52 :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
                                   (MonoidAlgebra K G)) _ _ q54 :); have q79 := (fun (q56 : Reidx q50.stage) (q57 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run (q12.run (q44.run (q50.run (q56.run i)))))) (q2 (q8.run (q12.run (q44.run
                                   (q50.run (q56.run i)))))) (MonoidAlgebra K G)) (q58 : Rep q56.stage A q57) => have q77 := (fun (q59 : Reidx q56.stage) (q60 : (i : ShelfModel.Sample) → q2 (q8.run (q12.run (q44.run (q50.run (q56.run
                                   (q59.run i))))))) (q61 : Rep q59.stage x q60) => have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q12.run (q44.run (q50.run (q56.run (q59.run i)))))))
                                   (@Transfer.Prog.models_empty q59.stage) (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ q52 q56) q59) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G))
                                   (opObj S K G) _ A _ (fun i => q57 (q59.run i)) q64 (Rep.reidx q58 q59) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ x _ q60 q65 q61 :); have q67 := (Transfer.Prog.models_push _
                                   (fun ρ => ρ.1.1.2) S _ y _ (fun i => q13 (q44.run (q50.run (q56.run (q59.run i))))) q66 (@Rep.reidx _ S _ y _ (@Rep.reidx _ S _ y _ (@Rep.reidx _ S _ y _ (Rep.reidx q14 q44) q50) q56) q59) :);
                                   have q75 := (fun (q62 : ShelfModel.Sample → G) (q63 : Rep q59.stage g q62) => have q68 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ g _ q62 q67 q63 :);
                                   have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 A x y g) _ q68 :); have q70 := (Transfer.tr_eq _ _ _ (coeff A x y g) _ _ (@Transfer.tr_std q59.stage K 0) q69 :); have q73 := (fun
                                   (q71 : ShelfModel.Sample) => q0 _ _ (q45 (q50.run (q56.run (q59.run q71)))) (q51 (q56.run (q59.run q71))) (q57 (q59.run q71)) (q60 q71) (q62 q71) :); (Transfer.doneBase q59.stage _
                                   (Transfer.finish _ _ q70 q73) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q59.stage Type G) q75 :) :); (Transfer.discharge _ _ _ _ _ (@Rep.reidx _ q4 _ S _ q52 q56) q77 :) :);
                                   (Transfer.discharge _ _ (opObj S K G) _ _ q55 q79 :) :); (Transfer.dischargeProof _ _ _ k _ q49 q80 :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_not (y ∈ q35) _ q43) q81 :) :);
                                   (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q8) q83 :) :); (Transfer.discharge _ _ q11 _ _ q7 q85 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q86 :)
                                 exact Transfer.doneClose _ _ q88); rename_i qc2 _ _; clear S qc2 b coeff_mul_blocks A x y g h k; intro S b y h k A x g)); contradiction

@[simp] lemma pure_blocks : (blocks b s : Op S K G).Pure := pure_mask _

@[simp] lemma good_blocks [NumberField K] (n : ℕˢ) :
    (blocks b s : Op S K G).Good n := good_mask _

@[simp] lemma cost_blocks [NumberField K] (n : ℕˢ) :
    (blocks b s : Op S K G).cost n = 0 := cost_mask ..

@[simp] lemma rat_blocks [NumberField K] (n : ℕˢ) :
    (blocks b s : Op S K G).Rat n := rat_mask _

lemma commute_block (A : Op S K G) (h : ∀ x y g, A.coeff x y g ≠ 0 → b x = b y) :
    Commute A (block b i) := by
  apply ext
  intro x y g
  rw [coeff_block_mul, coeff_mul_block]
  by_cases hz : A.coeff x y g = 0
  · simp [hz]
  rw [h _ _ _ hz]

lemma block_commute {ι' : Type} (b' : S ⟶ᵢ fixed ι') (i' : ι') :
    Commute (block b i) (block b' i' : Op S K G) := mask_commute ..

lemma block_zero (j : ι) (A : Op S K G)
    (h : ∀ x y g, b x = std i → b y = std j → A.coeff x y g = 0) :
    block b i * A * block b j = 0 := by
  apply ext; intro x y g
  rw [coeff_mul_block, coeff_block_mul, coeff_zero]
  split_ifs with hy hx
  · exact h _ _ _ hx hy
  · rfl
  · rfl

variable {T : Obj.{0}} [HIdx T] (p : HP T S)

lemma inflate_block :
    inflate p (block b i) = (block (icomp b (hpGet p)) i : Op T K G) := by
  rw [block, inflate_mask, block]
  congr 1; (suffices q0 : ∀ {T S : Type} (b : S → ι) (p : Port T S), (fun x => b x = i) ∘ p.get = fun x => (b ∘ p.get) x = i from (by
               set_option backward.isDefEq.respectTransparency false in
               let q18 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι) (Arr S (fixed ι)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) b
               have q37 := fun (q19 : ShelfModel.Stage) => have q35 := (fun (q20 : ShelfModel.Sample → Type) (q21 : Rep q19 S q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q20
                 (@Transfer.Prog.models_empty q19) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ι) _ (fun i => ι) q22 (@Transfer.tr_std q19 Type ι) :);
                 have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q33 := (fun (q25 : Reidx q19) (q26 : (i : ShelfModel.Sample) → q20 (q25.run i) → ι) (q27 : Rep q25.stage b q26) =>
                 have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q20 (q25.run i)) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx q21 q25) :); have q29 := (Transfer.Prog.models_push _
                 (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q28 (@Transfer.tr_std q25.stage Type Prop) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q29 :);
                 have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ι) (Arr S (fixed ι)) _ b _ q26 q28 q27 :); have q32 := (@Transfer.Prog.fits q25.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → Prop) (fun ρ x =>
                 ρ.2 x = i) q18 (IPred S) (fun i => ⟨⟨PUnit.unit, q20 (q25.run i)⟩, q26 i⟩) q31 q30 :); (Transfer.doneBase q25.stage _ q32 :) :); (Transfer.discharge _ _ (Arr S (fixed ι)) _ _ q24 q33 :) :);
                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 (Type 1) Type) q35 :)
               have q38 := Transfer.doneClose _ _ q37
               let q39 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → Prop) (fun ρ x => ρ.2 x = i) q18 (IPred S) q38
               have q65 := fun (q47 : ShelfModel.Stage) => have q63 := (fun (q48 : ShelfModel.Sample → Type) (q49 : Rep q47 T q48) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ T _ q48
                 (@Transfer.Prog.models_empty q47) q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ι) _ (fun i => ι) q50 (@Transfer.tr_std q47 Type ι) :);
                 have q52 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q51 :); have q61 := (fun (q53 : Reidx q47) (q54 : (i : ShelfModel.Sample) → q48 (q53.run i) → ι) (q55 : Rep q53.stage (icomp b (hpGet p)) q54) =>
                 have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ T _ (fun i => q48 (q53.run i)) (@Transfer.Prog.models_empty q53.stage) (Rep.reidx q49 q53) :); have q57 := (Transfer.Prog.models_push _
                 (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q56 (@Transfer.tr_std q53.stage Type Prop) :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q57 :);
                 have q59 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ι) (Arr T (fixed ι)) _ (icomp b (hpGet p)) _ q54 q56 q55 :); have q60 := (@Transfer.Prog.fits q53.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ =>
                 ρ.1.2 → Prop) (fun ρ x => ρ.2 x = i) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι) (Arr T (fixed ι)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty T) (icomp b
                 (hpGet p))) (IPred T) (fun i => ⟨⟨PUnit.unit, q48 (q53.run i)⟩, q54 i⟩) q59 q58 :); (Transfer.doneBase q53.stage _ q60 :) :); (Transfer.discharge _ _ (Arr T (fixed ι)) _ _ q52 q61 :) :);
                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q47 (Type 1) Type) q63 :)
               have q84 := fun (q1 : ShelfModel.Stage) => have q82 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 T q2) => have q80 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 S q4) => have q6 := (Transfer.Prog.models_push _
                 (fun ρ => Type) (GermKit.U.standard Type) _ S _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ι) _ (fun i => ι) q6
                 (@Transfer.tr_std q1 Type ι) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q78 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q4 (q9.run i) → ι) (q11 : Rep q9.stage b q10) =>
                 have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ T _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.models_push _
                 (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q4 (q9.run i)) q12 (Rep.reidx q5 q9) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q13 :); have q77 := (fun (q15 : Reidx q9.stage)
                 (q16 : (i : ShelfModel.Sample) → Port (q2 (q9.run (q15.run i))) (q4 (q9.run (q15.run i)))) (q17 : Rep q15.stage p q16) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ T _ (fun i => q2
                 (q9.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q9) q15) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q4 (q9.run
                 (q15.run i))) q40 (Rep.reidx (Rep.reidx q5 q9) q15) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q41 (@Transfer.tr_std q15.stage Type Prop) :);
                 have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr S (fixed Prop)) _ q39 _ (fun i_1 x => q10 (q15.run i_1) x = i) q42 (@Transfer.Prog.rep_read _ _ _ _ q18 _ q38 _
                 (@Transfer.Prog.models_push _ _ _ _ _ b _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ S _ _ (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q5 q9) q15)) (@Rep.reidx _ _ _ b q10 q11 q15))) :);
                 have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 T S p) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ q16 q41 q17) :); have q45 := (@Transfer.Prog.models_push q15.stage
                 ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr T S) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr S
                 (fixed Prop)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty T) S) (fixed Prop)) q39) (hpGet p) (fun i_1 => ⟨⟨⟨⟨PUnit.unit, q2 (q9.run (q15.run i_1))⟩, q4 (q9.run
                 (q15.run i_1))⟩, Prop⟩, fun x => q10 (q15.run i_1) x = i⟩) (fun i => (q16 i).get) q43 q44 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 T S (fixed Prop) q39 (hpGet p)) _ q45 :);
                 have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ι) _ (fun i => ι) q41 (@Transfer.tr_std q15.stage Type ι) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
                 (Arr S (fixed ι)) _ b _ (fun i => q10 (q15.run i)) q66 (Rep.reidx q11 q15) :); have q68 := (@Transfer.Prog.models_push q15.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ =>
                 ρ.1.1.1.2 → ρ.1.1.2) (Arr T S) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr S (fixed ι)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type)
                 (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty T) S)
                 (fixed ι)) b) (hpGet p) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q9.run (q15.run i))⟩, q4 (q9.run (q15.run i))⟩, ι⟩, q10 (q15.run i)⟩) (fun i => (q16 i).get) q67 q44 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _
                 (@icomp._proof_1 T S (fixed ι) b (hpGet p)) _ q68 :); have q70 := (@Transfer.Prog.models_push q15.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι) (Arr T (fixed ι)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                 (GermKit.U.standard Type) Transfer.Prog.empty T) (icomp b (hpGet p)) (fun i => ⟨PUnit.unit, q2 (q9.run (q15.run i))⟩) (fun i => q10 (q15.run i) ∘ (q16 i).get) q40 q69 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _
                 (Transfer.doneClose _ _ q65) _ q70 :); have q72 := (Transfer.tr_eq _ _ (icomp q39 (hpGet p)) _ _ _ q46 q71 :); have q75 := (fun (q73 : ShelfModel.Sample) => @q0 (q2 (q9.run (q15.run q73))) (q4 (q9.run (q15.run q73))) (q10
                 (q15.run q73)) (q16 q73) :); (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q72 q75) :) :); (Transfer.discharge _ _ (HP T S) _ _ q14 q77 :) :); (Transfer.discharge _ _ (Arr S (fixed ι)) _ _ q8 q78 :) :);
                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q80 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q82 :)
               exact Transfer.doneClose _ _ q84); rename_i qc3 _ _ qc0; clear S qc3 b T qc0 p inflate_block; intro T S b p); rfl

lemma inflate_blocks :
    inflate p (blocks b s) = (blocks (icomp b (hpGet p)) s : Op T K G) := by
  rw [blocks, inflate_mask, blocks]
  congr 1; (suffices q0 : ∀ {T S : Type} (b : S → ι) (p : Port T S), (fun x => b x ∈ s) ∘ p.get = fun x => (b ∘ p.get) x ∈ s from (by
               set_option backward.isDefEq.respectTransparency false in
               let q18 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι) (Arr S (fixed ι)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) b
               have q37 := fun (q19 : ShelfModel.Stage) => have q35 := (fun (q20 : ShelfModel.Sample → Type) (q21 : Rep q19 S q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q20
                 (@Transfer.Prog.models_empty q19) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ι) _ (fun i => ι) q22 (@Transfer.tr_std q19 Type ι) :);
                 have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q33 := (fun (q25 : Reidx q19) (q26 : (i : ShelfModel.Sample) → q20 (q25.run i) → ι) (q27 : Rep q25.stage b q26) =>
                 have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q20 (q25.run i)) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx q21 q25) :); have q29 := (Transfer.Prog.models_push _
                 (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q28 (@Transfer.tr_std q25.stage Type Prop) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q29 :);
                 have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ι) (Arr S (fixed ι)) _ b _ q26 q28 q27 :); have q32 := (@Transfer.Prog.fits q25.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → Prop) (fun ρ x =>
                 ρ.2 x ∈ s) q18 (IPred S) (fun i => ⟨⟨PUnit.unit, q20 (q25.run i)⟩, q26 i⟩) q31 q30 :); (Transfer.doneBase q25.stage _ q32 :) :); (Transfer.discharge _ _ (Arr S (fixed ι)) _ _ q24 q33 :) :);
                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 (Type 1) Type) q35 :)
               have q38 := Transfer.doneClose _ _ q37
               let q39 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → Prop) (fun ρ x => ρ.2 x ∈ s) q18 (IPred S) q38
               have q65 := fun (q47 : ShelfModel.Stage) => have q63 := (fun (q48 : ShelfModel.Sample → Type) (q49 : Rep q47 T q48) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ T _ q48
                 (@Transfer.Prog.models_empty q47) q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ι) _ (fun i => ι) q50 (@Transfer.tr_std q47 Type ι) :);
                 have q52 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q51 :); have q61 := (fun (q53 : Reidx q47) (q54 : (i : ShelfModel.Sample) → q48 (q53.run i) → ι) (q55 : Rep q53.stage (icomp b (hpGet p)) q54) =>
                 have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ T _ (fun i => q48 (q53.run i)) (@Transfer.Prog.models_empty q53.stage) (Rep.reidx q49 q53) :); have q57 := (Transfer.Prog.models_push _
                 (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q56 (@Transfer.tr_std q53.stage Type Prop) :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q57 :);
                 have q59 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ι) (Arr T (fixed ι)) _ (icomp b (hpGet p)) _ q54 q56 q55 :); have q60 := (@Transfer.Prog.fits q53.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ =>
                 ρ.1.2 → Prop) (fun ρ x => ρ.2 x ∈ s) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι) (Arr T (fixed ι)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty T) (icomp b
                 (hpGet p))) (IPred T) (fun i => ⟨⟨PUnit.unit, q48 (q53.run i)⟩, q54 i⟩) q59 q58 :); (Transfer.doneBase q53.stage _ q60 :) :); (Transfer.discharge _ _ (Arr T (fixed ι)) _ _ q52 q61 :) :);
                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q47 (Type 1) Type) q63 :)
               have q84 := fun (q1 : ShelfModel.Stage) => have q82 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 T q2) => have q80 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 S q4) => have q6 := (Transfer.Prog.models_push _
                 (fun ρ => Type) (GermKit.U.standard Type) _ S _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ι) _ (fun i => ι) q6
                 (@Transfer.tr_std q1 Type ι) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q78 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q4 (q9.run i) → ι) (q11 : Rep q9.stage b q10) =>
                 have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ T _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.models_push _
                 (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q4 (q9.run i)) q12 (Rep.reidx q5 q9) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q13 :); have q77 := (fun (q15 : Reidx q9.stage)
                 (q16 : (i : ShelfModel.Sample) → Port (q2 (q9.run (q15.run i))) (q4 (q9.run (q15.run i)))) (q17 : Rep q15.stage p q16) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ T _ (fun i => q2
                 (q9.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q9) q15) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q4 (q9.run
                 (q15.run i))) q40 (Rep.reidx (Rep.reidx q5 q9) q15) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q41 (@Transfer.tr_std q15.stage Type Prop) :);
                 have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr S (fixed Prop)) _ q39 _ (fun i x => q10 (q15.run i) x ∈ s) q42 (@Transfer.Prog.rep_read _ _ _ _ q18 _ q38 _ (@Transfer.Prog.models_push _ _ _ _ _ b _ _
                 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ S _ _ (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q5 q9) q15)) (@Rep.reidx _ _ _ b q10 q11 q15))) :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _
                 (@hpGet._proof_1 T S p) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ q16 q41 q17) :); have q45 := (@Transfer.Prog.models_push q15.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ =>
                 ρ.1.1.1.2 → ρ.1.1.2) (Arr T S) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr S (fixed Prop)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type)
                 (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty T) S)
                 (fixed Prop)) q39) (hpGet p) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q9.run (q15.run i))⟩, q4 (q9.run (q15.run i))⟩, Prop⟩, fun x => q10 (q15.run i) x ∈ s⟩) (fun i => (q16 i).get) q43 q44 :);
                 have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 T S (fixed Prop) q39 (hpGet p)) _ q45 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ι) _ (fun i => ι) q41
                 (@Transfer.tr_std q15.stage Type ι) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr S (fixed ι)) _ b _ (fun i => q10 (q15.run i)) q66 (Rep.reidx q11 q15) :);
                 have q68 := (@Transfer.Prog.models_push q15.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr T S) (Transfer.Prog.push
                 ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr S (fixed ι)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
                 ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty T) S) (fixed ι)) b) (hpGet p) (fun i => ⟨⟨⟨⟨PUnit.unit, q2
                 (q9.run (q15.run i))⟩, q4 (q9.run (q15.run i))⟩, ι⟩, q10 (q15.run i)⟩) (fun i => (q16 i).get) q67 q44 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 T S (fixed ι) b (hpGet p)) _ q68 :);
                 have q70 := (@Transfer.Prog.models_push q15.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι) (Arr T (fixed ι)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty T) (icomp b
                 (hpGet p)) (fun i => ⟨PUnit.unit, q2 (q9.run (q15.run i))⟩) (fun i => q10 (q15.run i) ∘ (q16 i).get) q40 q69 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q65) _ q70 :);
                 have q72 := (Transfer.tr_eq _ _ (icomp q39 (hpGet p)) _ _ _ q46 q71 :); have q75 := (fun (q73 : ShelfModel.Sample) => @q0 (q2 (q9.run (q15.run q73))) (q4 (q9.run (q15.run q73))) (q10 (q15.run q73)) (q16 q73) :);
                 (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q72 q75) :) :); (Transfer.discharge _ _ (HP T S) _ _ q14 q77 :) :); (Transfer.discharge _ _ (Arr S (fixed ι)) _ _ q8 q78 :) :); (Transfer.dischargeFixed _ _ _ _ _
                 (@Transfer.tr_std q1 (Type 1) Type) q80 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q82 :)
               exact Transfer.doneClose _ _ q84); rename_i qc3 _ _ qc0; clear S qc3 b T qc0 p inflate_blocks; intro T S b p); rfl

end OAI.NumberTheory.ShaFiniteness.Op
