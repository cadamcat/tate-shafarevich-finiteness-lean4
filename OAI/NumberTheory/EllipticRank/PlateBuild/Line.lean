-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.PlateBuild.Ink

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.PlateBuild
open OAI.NumberTheory.RankCircuits NSA Growth Engine HX Little
set_option synthInstance.maxSize 4096

open Scale
attribute [local implicit_reducible] Knobs.prod Knobs.pi font
variable {D G : Scale} {kx : Sig G} {C : HX G kx} {h : D ≤ G} {X : C.Obj}
variable {p : Plate h X}

/-- A small internal column list. -/
abbrev Line (A : Wire D) := (A.ix ⟶ᵢ keys letters).El

def Rows {I : NSA.Obj} (S : HFinset I) := HFin (HFinset.card S)

def rowList {I : NSA.Obj} (S : HFinset I) : Rows S ⟶ᵢ I :=
  Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type _) × Finset (delta% ρ.2)) (fun ρ => Fin (Finset.card (delta% ρ.2)) → (delta% (delta% ρ.1).2)) (fun ρ i => (DFunLike.coe (Equiv.symm (Finset.equivFin (delta% ρ.2))) i).val)
    (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => Finset (delta% ρ.2)) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) S) (NSA.Arr (Rows S) I) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → Type _) (q3 : Rep q1 I q2) => have q16 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset (q2 (q4.run i))) (q6 : Rep q4.stage S q5) =>
         have q7 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ =>
         Finset ρ.2) (HFinset I) _ S _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 I S) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card S) _ (fun i =>
         Finset.card (q5 i)) (@Transfer.Prog.models_empty q4.stage) q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
         (Rows S) _ (fun i => Fin (Finset.card (q5 i))) (@Transfer.Prog.models_empty q4.stage) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type _) (GermKit.U.standard (Type _)) _ I _ (fun i => q2 (q4.run i)) q12
         (Rep.reidx q3 q4) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q15 := (@Transfer.Prog.fits q4.stage ((ρ : (_ : PUnit.{1}) × Type _) × Finset ρ.2) (fun ρ => Fin (Finset.card ρ.2) → ρ.1.2)
         (fun ρ i => (DFunLike.coe (Equiv.symm (Finset.equivFin ρ.2)) i).val) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard
         (Type _)) Transfer.Prog.empty I) S) (NSA.Arr (Rows S) I) (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) q8 q14 :); (Transfer.doneBase q4.stage _ q15 :) :); (Transfer.discharge _ _ (HFinset I) _ _
         (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q16 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (_ + 1)) (Type _)) q18 :)
       exact Transfer.doneClose _ _ q20))

lemma row_mem {I : NSA.Obj} (S : HFinset I) (i : Rows S) : rowList S i ∈ S := by
  (suffices q0 : ∀ {I : Type u_1} (S : Finset I) (i : Fin (Finset.card S)), (fun i => (DFunLike.coe (Equiv.symm (Finset.equivFin S)) i).val) i ∈ S from (by
      set_option backward.isDefEq.respectTransparency false in
      let q15 := Rows S
      let q35 := Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) S
      have q41 := fun (q21 : ShelfModel.Stage) => have q39 := (fun (q22 : ShelfModel.Sample → Type u_1) (q23 : Rep q21 I q22) => have q37 := (fun (q24 : Reidx q21) (q25 : (i : ShelfModel.Sample) → Finset (q22 (q24.run i)))
        (q26 : Rep q24.stage S q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q22 (q24.run i)) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx q23 q24) :);
        have q28 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ S _ q25 q27 q26 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 I S) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
        ℕ) (fixed ℕ) _ (HFinset.card S) _ (fun i => Finset.card (q25 i)) (@Transfer.Prog.models_empty q24.stage) q29 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q30 :); have q32 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ q15 _ (fun i => Fin (Finset.card (q25 i))) (@Transfer.Prog.models_empty q24.stage) q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
        (Type u_1)) _ I _ (fun i => q22 (q24.run i)) q32 (Rep.reidx q23 q24) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q33 :); have q36 := (@Transfer.Prog.fits q24.stage
        ((ρ : (_ : PUnit.{1}) × Type u_1) × Finset ρ.2) (fun ρ => Fin (Finset.card ρ.2) → ρ.1.2) (fun ρ i => (DFunLike.coe (Equiv.symm (Finset.equivFin ρ.2)) i).val) q35 (NSA.Arr q15 I) (fun i => ⟨⟨PUnit.unit, q22
        (q24.run i)⟩, q25 i⟩) q28 q34 :); (Transfer.doneBase q24.stage _ q36 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q21 _ _ _ _ (@Transfer.Prog.models_push q21 (PUnit.{1}) _ _ _ I _ q22
        (@Transfer.Prog.models_empty q21) q23)) q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 (Type (u_1 + 1)) (Type u_1)) q39 :)
      have q59 := fun (q1 : ShelfModel.Stage) => have q57 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q55 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset (q2 (q4.run i))) (q6 : Rep q4.stage S q5) =>
        have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _
        (fun ρ => Finset ρ.2) (HFinset I) _ S _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 I S) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card S) _ (fun i =>
        Finset.card (q5 i)) (@Transfer.Prog.models_empty q4.stage) q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :); have q54 := (fun (q12 : Reidx q4.stage) (q13 : (i : ShelfModel.Sample) → Fin (Finset.card (q5
        (q12.run i)))) (q14 : Rep q12.stage i q13) => have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 I S) _ (@Transfer.Prog.models_push _ _ _ _ _ S _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _
        (@Transfer.Prog.models_empty q12.stage) (@Rep.reidx _ _ _ I _ (Rep.reidx q3 q4) q12)) (@Rep.reidx _ _ _ S q5 q6 q12)) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card S) _ (fun i => Finset.card (q5
        (q12.run i))) (@Transfer.Prog.models_empty q12.stage) q16 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q15 _
        (fun i => Fin (Finset.card (q5 (q12.run i)))) (@Transfer.Prog.models_empty q12.stage) q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run (q12.run i))) q19
        (Rep.reidx (Rep.reidx q3 q4) q12) :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q41) _ (@Transfer.Prog.models_push _ _ _ _ _ S _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _
        (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q4) q12)) (@Rep.reidx _ _ _ S q5 q6 q12)) :); have q43 := (@Transfer.Prog.models_push q12.stage ((_ : (_ : PUnit.{1}) × Type) × Type u_1) (fun ρ => ρ.1.2 → ρ.2)
        (NSA.Arr q15 I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q15) I) (rowList S)
        (fun i => ⟨⟨PUnit.unit, Fin (Finset.card (q5 (q12.run i)))⟩, q2 (q4.run (q12.run i))⟩) (fun i i_1 => (DFunLike.coe (Equiv.symm (Finset.equivFin (q5 (q12.run i)))) i_1).val) q20 q42 :); have q44 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) q15 _ i _ q13 q43 q14 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q15 I (rowList S) i) _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
        (Type u_1)) _ I _ (fun i => q2 (q4.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q4) q12) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ S _ (fun i => q5
        (q12.run i)) q46 (Rep.reidx q6 q12) :); have q48 := (@Transfer.Prog.models_push q12.stage ((ρ : (_ : PUnit.{1}) × Type u_1) × Finset ρ.2) (fun ρ => ρ.1.2) I q35 (ieval (rowList S) i) (fun i => ⟨⟨PUnit.unit, q2 (q4.run
        (q12.run i))⟩, q5 (q12.run i)⟩) (fun i => (DFunLike.coe (Equiv.symm (Finset.equivFin (q5 (q12.run i)))) (q13 i)).val) q47 q45 :); have q49 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q48 :); have q52 := (fun
        (q50 : ShelfModel.Sample) => @q0 (q2 (q4.run (q12.run q50))) (q5 (q12.run q50)) (q13 q50) :); (Transfer.doneBase q12.stage _ (Transfer.finish _ _ q49 q52) :) :); (Transfer.discharge _ _ q15 _ _ q11 q54 :) :); (Transfer.discharge _ _
        (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q55 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q57 :)
      exact Transfer.doneClose _ _ q59); clear I S i; intro I S i); exact (S.equivFin.symm i).prop

lemma row_onto {I : NSA.Obj} {S : HFinset I} {x} (hx : x ∈ S) :
    ∃ i : Rows S, rowList S i = x := by
  (suffices q0 : ∀ {I : Type u_1} {S : Finset I} {x : I}, x ∈ S → ∃ i, (fun i => (DFunLike.coe (Equiv.symm (Finset.equivFin S)) i).val) i = x from (by
      set_option backward.isDefEq.respectTransparency false in
      let q20 := Rows S
      have q51 := fun (q32 : ShelfModel.Stage) => have q49 := (fun (q33 : ShelfModel.Sample → Type u_1) (q34 : Rep q32 I q33) => have q47 := (fun (q35 : Reidx q32) (q36 : (i : ShelfModel.Sample) → Finset (q33 (q35.run i)))
        (q37 : Rep q35.stage S q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q33 (q35.run i)) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx q34 q35) :);
        have q39 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ S _ q36 q38 q37 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 I S) _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ =>
        ℕ) (fixed ℕ) _ (HFinset.card S) _ (fun i => Finset.card (q36 i)) (@Transfer.Prog.models_empty q35.stage) q40 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q41 :); have q43 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ q20 _ (fun i => Fin (Finset.card (q36 i))) (@Transfer.Prog.models_empty q35.stage) q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
        (Type u_1)) _ I _ (fun i => q33 (q35.run i)) q43 (Rep.reidx q34 q35) :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q44 :); have q46 := (@Transfer.Prog.fits q35.stage
        ((ρ : (_ : PUnit.{1}) × Type u_1) × Finset ρ.2) (fun ρ => Fin (Finset.card ρ.2) → ρ.1.2) (fun ρ i => (DFunLike.coe (Equiv.symm (Finset.equivFin ρ.2)) i).val) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2)
        (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) S) (NSA.Arr q20 I) (fun i => ⟨⟨PUnit.unit, q33 (q35.run i)⟩, q36 i⟩) q39 q45 :);
        (Transfer.doneBase q35.stage _ q46 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q32 _ _ _ _ (@Transfer.Prog.models_push q32 (PUnit.{1}) _ _ _ I _ q33 (@Transfer.Prog.models_empty q32) q34)) q47 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 (Type (u_1 + 1)) (Type u_1)) q49 :)
      have q68 := fun (q1 : ShelfModel.Stage) => have q66 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q64 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset (q2 (q4.run i))) (q6 : Rep q4.stage S q5) =>
        have q62 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run i))) (q9 : Rep q7.stage x q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i =>
        q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ S _ (fun i => q5 (q7.run i)) q10 (Rep.reidx q6 q7) :);
        have q12 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ x _ q8 q11 q9 :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q12 :); have q61 := (fun (q14 : Reidx q7.stage) (q15 : ∀ (i : ShelfModel.Sample), q8
        (q14.run i) ∈ q5 (q7.run (q14.run i))) => have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 I S) _ (@Transfer.Prog.models_push _ _ _ _ _ S _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _
        (@Transfer.Prog.models_empty q14.stage) (@Rep.reidx _ _ _ I _ (Rep.reidx (Rep.reidx q3 q4) q7) q14)) (@Rep.reidx _ _ _ S _ (Rep.reidx q6 q7) q14)) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
        (HFinset.card S) _ (fun i => Finset.card (q5 (q7.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) q16 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q17 :); have q57 := (fun (q19 : NSA.Obj.El q20)
        (q21 : Reidx q14.stage) (q22 : (i : ShelfModel.Sample) → Fin (Finset.card (q5 (q7.run (q14.run (q21.run i)))))) (q23 : Rep q21.stage q19 q22) => have q24 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q14) q21 :);
        have q25 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run (q7.run (q14.run (q21.run i))))) (@Transfer.Prog.models_empty q21.stage) q24 :);
        have q26 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ S _ (fun i => q5 (q7.run (q14.run (q21.run i)))) q25 (Rep.reidx (Rep.reidx (Rep.reidx q6 q7) q14) q21) :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _
        (@HFinset.card._proof_1 I S) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card S) _ (fun i => Finset.card (q5 (q7.run (q14.run (q21.run i))))) (@Transfer.Prog.models_empty q21.stage) q27 :);
        have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q20 _ (fun i => Fin (Finset.card (q5 (q7.run (q14.run (q21.run i))))))
        (@Transfer.Prog.models_empty q21.stage) q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q4.run (q7.run (q14.run (q21.run i))))) q30 q24 :);
        have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q51) _ q26 :); have q53 := (@Transfer.Prog.models_push q21.stage ((_ : (_ : PUnit.{1}) × Type) × Type u_1) (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr q20 I)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q20) I) (rowList S) (fun i =>
        ⟨⟨PUnit.unit, Fin (Finset.card (q5 (q7.run (q14.run (q21.run i)))))⟩, q2 (q4.run (q7.run (q14.run (q21.run i))))⟩) (fun i i_1 => (DFunLike.coe (Equiv.symm (Finset.equivFin (q5 (q7.run (q14.run (q21.run i)))))) i_1).val) q31 q52 :);
        have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q20 _ q19 _ q22 q53 q23 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q20 I (rowList S) q19) _ q54 :); (Transfer.tr_eq _ _ (ieval
        (rowList S) q19) _ _ _ q55 (Rep.reidx (Rep.reidx q9 q14) q21) :) :); have q58 := (@Transfer.tr_ex q14.stage q20 (fun i => Fin (Finset.card (q5 (q7.run (q14.run i))))) (fun i => ieval (rowList S) i = x) (fun i i_1 => (DFunLike.coe
        (Equiv.symm (Finset.equivFin (q5 (q7.run (q14.run i))))) i_1).val = q8 (q14.run i)) q18 q57 :); have q60 := (Transfer.finish _ _ q58 (fun (q59 : ShelfModel.Sample) => q0 (q15 q59)) :); (Transfer.doneBase q14.stage _ q60 :) :);
        (Transfer.dischargeProof _ _ _ hx _ q13 q61 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q4) q62 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q66 :)
      exact Transfer.doneClose _ _ q68); clear I S x hx; intro I S x hx); exact ⟨S.equivFin ⟨x,hx⟩,by simp⟩

lemma rows_small {I : NSA.Obj} {S : HFinset I} (h : D.Light S) : D.Small (Rows S) :=
  small_hFin h.bound

/-- Small key set. -/
abbrev Rack (D) := {t : HFinset (keys letters) // Scale.Light D t}

/-- Indexing wire of the rack. -/
def span (t : Rack D) : Wire D := @Little.Wire.mk D (Rows t.val) (rows_small t.prop)

/-- Canonical line listing the rack. -/
abbrev line (t : Rack D) : Line (span t) := rowList t.val

lemma legal_span : Legal (@span D) := by unfold span; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Wire.legal_mk J) (Transfer.Prog.plot_readType ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2)
                                           (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type 1) × Finset ρ.2) (fun ρ => ℕ) (fun ρ => Finset.card ρ.2)
                                           (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty
                                           (keys letters)) J) (plot_val a)))))) (plot_proof fun i => (fun {D} t => rows_small (Subtype.prop t)) (x i))
lemma legal_line : Legal (@line D) := by unfold line; exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type 1) × Finset ρ.2) (fun ρ => Fin (Finset.card ρ.2) → ρ.1.2) (fun ρ i => ↑((Equiv.symm
                                           (Finset.equivFin ρ.2)) i)) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard
  (Type 1)) Transfer.Prog.empty (keys letters)) J) (plot_val a))

/-- Budgeted expression at a wire. -/
abbrev Sigil (p : Plate h X) (A : Wire D) := {x : Expr (port A) // (budget p).Good x}
abbrev Safe (p : Plate h X) := {c : Claim letters // (budget p).Safe c}
/-- Budgeted guard. -/
abbrev File (p : Plate h X) := {g : Guard letters // (budget p).Ok g}

variable {A B R T : Wire D}

/-- Entry at a key. -/
def cell (x : Sigil p A) (i : A.ix) (j : Key letters) : D.Integer :=
  ⟨dot (x.val.row j.tag j.time j.store) i, small_dot.mp (x.prop.2 _ _ _) i⟩

set_option maxHeartbeats 4000000 in
lemma legal_cell : Legal (@cell D G kx C h X p) := by unfold cell; exact fun I => plot_fun (α := fun i => Little.Wire D) (β := fun i x => Sigil p x → NSA.Obj.El x.ix → Key letters → ↥(intRing D)) fun J r x a => plot_fun (α := fun i =>
                                                        Sigil p (x i)) (β := fun i x_1 => NSA.Obj.El (x i).ix → Key letters → ↥(intRing D)) fun J_1 r x_1 a_1 => plot_fun (α := fun i => NSA.Obj.El (x (ieval r i)).ix) (β := fun i x =>
                                                        Key letters → ↥(intRing D)) fun J_2 r_1 x_2 a_2 => plot_fun (α := fun i => Key letters) (β := fun i x => ↥(intRing D)) fun J_3 r_2 x_3 a_3 => plot_subtype_mk (α := fun i => NSA.Obj.El
                                                        (fixed ℤ)) (p := fun i x => x ∈ intRing D) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × font.Tag) × Type) × font.Coef ρ.1.2 ρ.2) × ρ.1.2) (fun ρ => ℤ) (fun ρ =>
  ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × font.Tag) × Type) × font.Coef ρ.1.2 ρ.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × font.Tag) × Type) (fun ρ => font.Coef ρ.1.2 ρ.2)
  (Transfer.Prog.plot_push ((_ : PUnit.{1}) × font.Tag) (fun ρ => Type) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => font.Tag) (legal_auto Transfer.Prog.empty J_3) (Transfer.Prog.plot_read
  ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Key ρ.2) (fun ρ => Alphabet.Tag ρ.1.2) (fun ρ => Alphabet.Key.tag ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Key ρ.2) (legal_auto
  (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty letters) J_3) a_3))) (Plot.app (α := fun i => Little.Wire D) (β := fun i x => Obj) (Wire.legal_ix J_3) (Plot.app (α := fun i => NSA.Obj.El ↑J)
  (β := fun i x => Little.Wire D) (Plot.asLegal (α := fun i => Little.Wire D) a J_3) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => NSA.Obj.El ↑J) (legal_ieval_const r J_3) (Plot.app (α := fun i => NSA.Obj.El ↑J_2)
  (β := fun i x => NSA.Obj.El ↑J_1) (legal_ieval_const r_1 J_3) (Plot.app (α := fun i => NSA.Obj.El ↑J_3) (β := fun i x => NSA.Obj.El ↑J_2) (legal_ieval_const r_2 J_3) (plot_id J_3))))))) (Transfer.Prog.plot_read
  ((ρ : (_ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Target ρ.2) × Alphabet.Expr ρ.1.2 ρ.2) × Alphabet.Tag ρ.1.1.2) × ℝ) × Alphabet.Store ρ.1.1.1.1.2) (fun ρ => Alphabet.Coef ρ.1.1.1.1.1.2
  (Alphabet.Key.tag { tag := ρ.1.1.2, time := ρ.1.2, store := ρ.2 }) ρ.1.1.1.1.2) (fun ρ => ρ.1.1.1.2 { tag := ρ.1.1.2, time := ρ.1.2, store := ρ.2 }) (Transfer.Prog.plot_push
  ((_ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Target ρ.2) × Alphabet.Expr ρ.1.2 ρ.2) × Alphabet.Tag ρ.1.1.2) × ℝ) (fun ρ => Alphabet.Store ρ.1.1.1.1.2) (Transfer.Prog.plot_push
  ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Target ρ.2) × Alphabet.Expr ρ.1.2 ρ.2) × Alphabet.Tag ρ.1.1.2) (fun ρ => ℝ) (Transfer.Prog.plot_push
  ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Target ρ.2) × Alphabet.Expr ρ.1.2 ρ.2) (fun ρ => Alphabet.Tag ρ.1.1.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Target ρ.2) (fun ρ =>
  Alphabet.Expr ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Target ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty letters) J_3) (Plot.app (α := fun i => Little.Wire D) (β := fun i x => Target letters) (legal_port J_3) (Plot.app (α := fun i => NSA.Obj.El ↑J) (β := fun i x => Little.Wire D) (Plot.asLegal (α := fun i => Little.Wire D) a J_3) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => NSA.Obj.El ↑J) (legal_ieval_const r J_3) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x => NSA.Obj.El ↑J_1) (legal_ieval_const r_1 J_3) (Plot.app (α := fun i => NSA.Obj.El ↑J_3) (β := fun i x => NSA.Obj.El ↑J_2) (legal_ieval_const r_2 J_3) (plot_id J_3))))))) (plot_val (α := fun i => Expr (port (x (ieval r (ieval r_1 (ieval r_2 i)))))) (p := fun i x_4 => Budget.Good (budget p) x_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x_4 => Sigil p (x (ieval r x_4))) (Plot.asLegal (α := fun i => Sigil p (x (ieval r i))) a_1 J_3) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x => NSA.Obj.El ↑J_1) (legal_ieval_const r_1 J_3) (Plot.app (α := fun i => NSA.Obj.El ↑J_3) (β := fun i x => NSA.Obj.El ↑J_2) (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Key ρ.2) (fun ρ => Alphabet.Tag ρ.1.2) (fun ρ => Alphabet.Key.tag ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Key ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty letters) J_3) a_3))) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Key ρ.2) (fun ρ => ℝ) (fun ρ => Alphabet.Key.time (s := ρ.1.2) ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Key ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty letters) J_3) a_3))) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Key ρ.2) (fun ρ => Alphabet.Store ρ.1.2) (fun ρ => Alphabet.Key.store ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Key ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty letters) J_3) a_3))))) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x_4 => NSA.Obj.El (x (ieval r (ieval r_1 x_4))).ix) (Plot.asLegal (α := fun i => NSA.Obj.El (x (ieval r (ieval r_1 i))).ix) a_2 J_3) (Plot.app (α := fun i => NSA.Obj.El ↑J_3) (β := fun i x => NSA.Obj.El ↑J_2) (legal_ieval_const r_2 J_3) (plot_id J_3)))))

/-- Coefficient matrix on variables indexed by the line. -/
def form (l : Line R) (x : Sigil p A) : Arr R A :=
  ⟨fun i j => cell x i (l j), by exact fun I => plot_fun fun J r x_1 a => plot_fun fun J_1 r x_2 a_1 => Plot.app (Plot.app (Plot.app (Plot.app (legal_cell J_1) (legal_auto A J_1)) (legal_auto x J_1)) (Plot.app (Plot.asLegal a J_1) (Plot.app
                                   (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (legal_ieval_const l J_1) a_1)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma legal_form : Legal (@form D G kx C h X p) := by unfold form; (set_option backward.isDefEq.respectTransparency false in
                                                                             let q6 := internalSpace Dyn
                                                                             let q15 := keys letters
                                                                             let q37 := internalSpace Dyn
                                                                             let q54 := fun x => x ∈ intRing D
                                                                             let q57 := Space.hom q37 q37
                                                                             have q86 := @Wire.small D
                                                                             have q109 := fun {q87 : Little.Wire D} {q88 : Little.Wire D} (q89 : Line q88) (q90 : Sigil p q87) (q91 : Probe) => have q101 := (@instAllLegalSubtype _ _ _
                                                                               (instAllLegalEl (exprs (port q87))) (fun x => Budget.Good (budget p) x) :); have q107 := (fun (q92 : Probe) (q93 : NSA.Obj.El (NSA.Arr q92.obj q91.obj))
                                                                               (q94 : NSA.Obj.El q92.obj → NSA.Obj.El q87.ix) (q95 : Plot q94) => have q105 := (fun (q96 : Probe) (q97 : NSA.Obj.El (NSA.Arr q96.obj q92.obj))
                                                                               (q98 : NSA.Obj.El q96.obj → NSA.Obj.El q88.ix) (q99 : Plot q98) => have q100 := (Plot.app (@legal_cell _ _ kx C h X p q96) (@legal_auto _ _ _
                                                                               (@instAllLegalWire D) q87 q96) :); have q102 := (Plot.app (@legal_ieval_const q96.obj q92.obj q97 q96) (plot_id q96) :); have q103 := (Plot.app (Plot.app q100
                                                                               (@legal_auto _ _ _ q101 q90 q96)) (Plot.app (Plot.asLegal q95 q96) q102) :); have q104 := (Plot.app (@legal_ieval_const q88.ix q15 q89 q96) q99 :);
                                                                               (Plot.app q103 q104 :) :); (@plot_fun q92 (fun i => NSA.Obj.El q88.ix) (fun i x => Integer D) q37 q37 (fun i => instLawElInternalSpaceDyn q88.ix) (fun i x =>
                                                                               instLawSubtype q54) (fun i j => cell q90 (q94 i) (ieval q89 j)) q105 :) :);
                                                                               (@plot_fun q91 (fun i => NSA.Obj.El q87.ix) (fun i x => NSA.Obj.El q88.ix → Integer D) q37 q57 (fun i => instLawElInternalSpaceDyn q87.ix) (fun i x =>
                                                                                  instLawForallHom) (fun i i_1 j => cell q90 i_1 (ieval q89 j)) q107 :)
                                                                             let q114 := Space.hom q6 (Space.hom q6 q37)
                                                                             exact fun (q1 : Probe) => have q116 := (fun (q2 : Probe) (q3 : NSA.Obj.El (NSA.Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Little.Wire D) (q5 : Plot q4) =>
                                                                               have q113 := (fun (q7 : Probe) (q8 : NSA.Obj.El (NSA.Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → Little.Wire D) (q10 : Plot q9) => have q111 := (fun
                                                                               (q11 : Probe) (q12 : NSA.Obj.El (NSA.Arr q11.obj q7.obj)) (q13 : (j : NSA.Obj.El q11.obj) → Line (q9 (ieval q12 j))) (q14 : Plot q13) => have q85 := (fun
                                                                               (q16 : Probe) (q17 : NSA.Obj.El (NSA.Arr q16.obj q11.obj)) (q18 : (j : NSA.Obj.El q16.obj) → Sigil p (q4 (ieval q8 (ieval q12 (ieval q17 j)))))
                                                                               (q19 : Plot q18) => have q20 := (Plot.app (@legal_ieval_const q16.obj q11.obj q17 q16) (plot_id q16) :); have q21 := (Plot.app
                                                                               (@legal_ieval_const q11.obj q7.obj q12 q16) q20 :); have q22 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q16) q21 :); have q23 := (Plot.app
                                                                               (@Wire.legal_ix D q16) (Plot.app (Plot.asLegal q5 q16) q22) :); have q24 := (Plot.app (@Wire.legal_ix D q16) (Plot.app (Plot.asLegal q10 q16) q21) :);
                                                                               have q25 := (Plot.app (Plot.app (@MatZ.legal_mk D q16) q23) q24 :); have q28 := (fun (q26 : NSA.Obj.El q16.obj) => @Wire.small D (q4 (ieval q8 (ieval q12
                                                                               (ieval q17 q26)))) :); have q29 := (@Plot.app _ _ _ _ _ _ _ _ q25 q28 (@plot_proof q16 _ q28) :); have q31 := (fun (q30 : NSA.Obj.El q16.obj) => @Wire.small D
                                                                               (q9 (ieval q12 (ieval q17 q30))) :); have q32 := (@Plot.app _ _ _ _ _ _ _ _ q29 q31 (@plot_proof q16 _ q31) :); have q56 := (fun (q33 : Probe) (q34 : NSA.Obj.El
                                                                               (NSA.Arr q33.obj q16.obj)) (q35 : (j : NSA.Obj.El q33.obj) → NSA.Obj.El (q4 (ieval q8 (ieval q12 (ieval q17 (ieval q34 j))))).ix) (q36 : Plot q35) =>
                                                                               have q53 := (fun (q38 : Probe) (q39 : NSA.Obj.El (NSA.Arr q38.obj q33.obj)) (q40 : (j : NSA.Obj.El q38.obj) → NSA.Obj.El (q9 (ieval q12 (ieval q17 (ieval q34
                                                                               (ieval q39 j))))).ix) (q41 : Plot q40) => have q42 := (Plot.app (@legal_ieval_const q38.obj q33.obj q39 q38) (plot_id q38) :); have q43 := (Plot.app
                                                                               (@legal_ieval_const q33.obj q16.obj q34 q38) q42 :); have q44 := (Plot.app (@legal_ieval_const q16.obj q11.obj q17 q38) q43 :); have q45 := (Plot.app
                                                                               (@legal_ieval_const q11.obj q7.obj q12 q38) q44 :); have q46 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q38) q45 :); have q47 := (Plot.app
                                                                               (@legal_cell _ _ kx C h X p q38) (Plot.app (Plot.asLegal q5 q38) q46) :); have q48 := (Plot.app q47 (Plot.app (Plot.asLegal q19 q38) q43) :);
                                                                               have q49 := (Plot.app q48 (Plot.app (Plot.asLegal q36 q38) q42) :); have q50 := (Plot.app (@Wire.legal_ix D q38) (Plot.app (Plot.asLegal q10 q38) q45) :);
                                                                               have q51 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard (Type 1))) q15 q38 :); have q52 := (Plot.app (Plot.app (Plot.app (legal_ieval q38) q50) q51)
                                                                               (Plot.app (Plot.asLegal q14 q38) q44) :); (Plot.app q49 (Plot.app q52 q41) :) :); (@plot_fun q33 (fun i => NSA.Obj.El (q9 (ieval q12 (ieval q17
                                                                               (ieval q34 i)))).ix) (fun i x => Integer D) q37 q37 (fun i => instLawElInternalSpaceDyn (q9 (ieval q12 (ieval q17 (ieval q34 i)))).ix) (fun i x =>
                                                                               instLawSubtype q54) (fun i j => cell (q18 (ieval q34 i)) (q35 i) (ieval (q13 (ieval q17 (ieval q34 i))) j)) q53 :) :); have q58 := (@plot_fun q16 (fun i =>
                                                                               NSA.Obj.El (q4 (ieval q8 (ieval q12 (ieval q17 i)))).ix) (fun i x => NSA.Obj.El (q9 (ieval q12 (ieval q17 i))).ix → Integer D) q37 q57 (fun i =>
                                                                               instLawElInternalSpaceDyn (q4 (ieval q8 (ieval q12 (ieval q17 i)))).ix) (fun i x => instLawForallHom) (fun i i_1 j => cell (q18 i) i_1 (ieval (q13
                                                                               (ieval q17 i)) j)) q56 :); have q83 : (∀ (q59 : NSA.Obj.El q16.obj) (q60 : Probe), Plot fun (i : NSA.Obj.El q60.obj) (i_1 : NSA.Obj.El (q4 (ieval q8 (ieval q12
                                                                                                            (ieval q17 q59)))).ix) (j : NSA.Obj.El (q9 (ieval q12 (ieval q17 q59))).ix) => cell (q18 q59) i_1 (ieval (q13
                                                                                                            (ieval q17 q59)) j)) := (fun (q59 : NSA.Obj.El q16.obj) => let q64 := (ieval q17 q59 :); let q65 := ((q4 (ieval q8
                                                                               (ieval q12 q64))).ix :); let q70 := ((q9 (ieval q12 q64)).ix :); (fun (q60 : Probe) => have q80 := (fun (q61 : Probe) (q62 : NSA.Obj.El
                                                                               (NSA.Arr q61.obj q60.obj)) (q63 : NSA.Obj.El q61.obj → NSA.Obj.El q65) (q66 : Plot q63) => have q78 := (fun (q67 : Probe) (q68 : NSA.Obj.El
                                                                               (NSA.Arr q67.obj q61.obj)) (q69 : NSA.Obj.El q67.obj → NSA.Obj.El q70) (q71 : Plot q69) => have q72 := (@legal_auto _ _ _ (@instAllLegalWire D) (q4 (ieval q8
                                                                               (ieval q12 q64))) q67 :); have q73 := (@legal_auto _ _ _ (@instAllLegalSubtype _ q6 _ (@instAllLegalEl _) _) (q18 q59) q67 :); have q74 := (Plot.app (Plot.app
                                                                               (@legal_cell _ _ kx C h X p q67) q72) q73 :); have q75 := (Plot.app (@legal_ieval_const q67.obj q61.obj q68 q67) (plot_id q67) :); have q76 := (Plot.app q74
                                                                               (Plot.app (Plot.asLegal q66 q67) q75) :); have q77 := (Plot.app (@legal_ieval_const q70 q15 (q13 q64) q67) q71 :); (Plot.app q76 q77 :) :); (@plot_fun q61
                                                                               (fun i => NSA.Obj.El q70) (fun i x => Integer D) q37 q37 (fun i => instLawElInternalSpaceDyn q70) (fun i x => instLawSubtype q54) (fun i j => cell (q18 q59)
                                                                               (q63 i) (ieval (q13 q64) j)) q78 :) :); (@plot_fun q60 (fun i => NSA.Obj.El q65) (fun i x => NSA.Obj.El q70 → Integer D) q37 q57 (fun i =>
                                                                               instLawElInternalSpaceDyn q65) (fun i x => instLawForallHom) (fun i i_1 j => cell (q18 q59) i_1 (ieval (q13 q64) j)) q80 :) :) :); (@Plot.app _ _ _ _ _ _ _ _
                                                                               (Plot.app q32 q58) q83 (@plot_proof q16 _ q83) :) :); (@plot_fun q11 (fun i => Sigil p (q4 (ieval q8 (ieval q12 i)))) (fun i x => MatZ D (q4 (ieval q8
                                                                               (ieval q12 i))).ix (q9 (ieval q12 i)).ix) q6 q37 (fun i => instLawSubtype fun x => Budget.Good (budget p) x) (fun i x => MatZ.instLawInternalSpaceDyn)
                                                                               (fun i x => { entry := fun i_1 j => cell x i_1 (ieval (q13 i) j), legal := q109 (q13 i) x }) q85 :) :); (@plot_fun q7 (fun i => Line (q9 i)) (fun i x => Sigil p
                                                                               (q4 (ieval q8 i)) → MatZ D (q4 (ieval q8 i)).ix (q9 i).ix) q6 (Space.hom q6 q37) (fun i => instLawElInternalSpaceDyn (NSA.Arr (q9 i).ix q15)) (fun i x =>
                                                                               instLawForallHom) (fun i l x => { entry := fun i_1 j => cell x i_1 (ieval l j), legal := q109 l x }) q111 :) :); (@plot_fun q2 (fun i => Little.Wire D)
                                                                               (fun i x => Line x → Sigil p (q4 i) → MatZ D (q4 i).ix x.ix) q6 q114 (fun i => instLawWireInternalSpaceDyn) (fun i x => instLawForallHom) (fun i {R} l x =>
                                                                               { entry := fun i_1 j => cell x i_1 (ieval l j), legal := q109 l x }) q113 :) :);
                                                                               (@plot_fun q1 (fun i => Little.Wire D) (fun i x => {R : Little.Wire D} → Line R → Sigil p x → MatZ D x.ix R.ix) q6 (Space.hom q6 q114) (fun i =>
                                                                                  instLawWireInternalSpaceDyn) (fun i x => instLawForallHom) (fun i {A R} l x => { entry := fun i j => cell x i (ieval l j), legal := q109 l x }) q116 :))

/-- Interpretation: run the wire matrix on `X`. -/
abbrev scan (l : Line R) (x : Sigil p A) := run h X (form l x)

lemma legal_scan : Legal (@scan D G kx C h X p) := by unfold scan; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => Plot.app (Plot.app (Plot.app (Plot.app
                                                        (Plot.app (legal_run J_3) (plot_proof fun i => h)) (legal_auto X J_3)) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                                        (plot_id J_3))))) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))
                                                        (Plot.app (Plot.app (Plot.app (Plot.app (legal_form J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
  (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app
  (legal_ieval_const r_2 J_3) (plot_id J_3)))) a_3)

def empty (p : Plate h X) (A : Wire D) : Sigil p A := ⟨0,(budget p).good_zero⟩

def less (x y : Sigil p A) : Sigil p A := ⟨x.val-y.val,x.prop.sub y.prop⟩

/-- Output transformation by wire arrow. -/
def via (f : Arr A B) (x : Sigil p A) : Sigil p B :=
  ⟨(route f).map x.val, x.prop.map _ fun _ _ => route_safe f _⟩

lemma form_apply (l : Line R) (x : Sigil p A) (i j) :
    (form l x i j : ℤˢ) = dot (x.val.row (Key.tag (l j)) (Key.time (l j)) (Key.store (l j))) i := rfl

lemma scan_empty (l : Line R) : scan l (empty p A) = 0 := by
  have : form l (empty p A) = 0 :=
    MatZ.eq_of_entries fun _ _ => Subtype.ext (by simp [form_apply,empty])
  rw [scan,this,run_zero]

lemma scan_less (l : Line R) (x y : Sigil p A) :
    scan l (less x y) = scan l x - scan l y := by
  have : form l (less x y) = form l x - form l y :=
    MatZ.eq_of_entries fun _ _ => Subtype.ext (by simp [form_apply,less]; exact dot_sub _ _ _)
  rw [scan,this,run_sub]

lemma scan_via (l : Line R) (f : Arr A B) (x : Sigil p A) :
    scan l (via f x) = (run h X f).comp (scan l x) := by
  have e : form l (via f x) = f.comp (form l x) := by
    have := D.small_hFinite A.ix
    refine MatZ.eq_of_entries fun i j => Integer.real_inj ?_
    unfold Integer.real
    rw [form_apply,←MatZ.raw_apply,raw_comp]
    simp only [via,Expr.row_map,route,mv_real,MatZ.raw_apply,form_apply]
  rw [scan,e,run_comp]

def ci (c : Claim letters) := ix c.target

def cr (c : Claim letters) : Sensor (tgt (ci c)) := Transfer.Prog.read ((_ : PUnit.{1}) × Alphabet.Claim font) (fun ρ => font.Sensor (delta% ρ.2).target) (fun ρ => (delta% ρ.2).sensor) (Transfer.Prog.push PUnit.{1} (fun ρ =>
  Alphabet.Claim font) (claims letters) Transfer.Prog.empty c) (sensors (tgt (ci c))) (by
                                                        (set_option backward.isDefEq.respectTransparency false in
                                                         have q17 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ letters _ (fun i => font) (@Transfer.Prog.models_empty q1)
                                                           (@Transfer.tr_std q1 Alphabet font) :); have q15 := (fun (q2 : ShelfModel.Sample → Alphabet.Claim font) (q3 : Rep q1 c q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           Alphabet.Claim font) (claims letters) _ c _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Claim ρ.2)
                                                           (claims letters) _ c _ q2 q5 q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@Claim.target._proof_1 letters c) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           font.Target) (targets letters) _ (Claim.target c) _ (fun i => (q2 i).target) (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                           ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (ci c) _ (fun i => (q2 i).target) (@Transfer.Prog.models_empty q1) q9 :);
                                                           have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 (ci c)) _ q10 :); have q12 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target)
                                                           (targets letters) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty letters) (tgt (ci c)) (fun i => ⟨PUnit.unit, font⟩) (fun i =>
                                                           (q2 i).target) q5 q11 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2.Sensor ρ.2) _ _ q12 :); have q14 := (Transfer.Prog.fits _ (fun ρ => font.Sensor ρ.2.target)
                                                           (fun ρ => ρ.2.sensor) _ (sensors (tgt (ci c))) _ q4 q13 :); (Transfer.doneBase q1 _ q14 :) :);
                                                           (Transfer.dischargeFixed _ _ (claims letters) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1)
                                                              (@Transfer.tr_std q1 _ _))) q15 :)
                                                         exact Transfer.doneClose _ _ q17))

def cx (c : Claim letters) : Expr (tgt (ci c)) := Transfer.Prog.read ((_ : PUnit.{1}) × Alphabet.Claim font) (fun ρ => Alphabet.Expr font (delta% ρ.2).target) (fun ρ => (delta% ρ.2).expr) (Transfer.Prog.push PUnit.{1} (fun ρ =>
  Alphabet.Claim font) (claims letters) Transfer.Prog.empty c) (exprs (tgt (ci c))) (by
                                                      (set_option backward.isDefEq.respectTransparency false in
                                                       have q17 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ letters _ (fun i => font) (@Transfer.Prog.models_empty q1)
                                                         (@Transfer.tr_std q1 Alphabet font) :); have q15 := (fun (q2 : ShelfModel.Sample → Alphabet.Claim font) (q3 : Rep q1 c q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ =>
                                                         Alphabet.Claim font) (claims letters) _ c _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Claim ρ.2)
                                                         (claims letters) _ c _ q2 q5 q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@Claim.target._proof_1 letters c) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ =>
                                                         font.Target) (targets letters) _ (Claim.target c) _ (fun i => (q2 i).target) (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2) _ _ q8 :);
                                                         have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (ci c) _ (fun i => (q2 i).target) (@Transfer.Prog.models_empty q1) q9 :);
                                                         have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 (ci c)) _ q10 :); have q12 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target)
                                                         (targets letters) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty letters) (tgt (ci c)) (fun i => ⟨PUnit.unit, font⟩) (fun i =>
                                                         (q2 i).target) q5 q11 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q12 :); have q14 := (@Transfer.Prog.fits q1
                                                         ((_ : PUnit.{1}) × Alphabet.Claim font) (fun ρ => Alphabet.Expr font ρ.2.target) (fun ρ => ρ.2.expr) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet.Claim font)
                                                         (claims letters) Transfer.Prog.empty c) (exprs (tgt (ci c))) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q13 :); (Transfer.doneBase q1 _ q14 :) :);
                                                         (Transfer.dischargeFixed _ _ (claims letters) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1)
                                                            (@Transfer.tr_std q1 _ _))) q15 :)
                                                       exact Transfer.doneClose _ _ q17))

lemma parsed (c : Claim letters) : see (cr c) c.offset (cx c) = c := by (suffices q0 : ∀ (x2 : Alphabet.Claim font), @Eq (Alphabet.Claim font) (@Alphabet.Claim.mk font x2.target x2.sensor x2.offset x2.expr) x2 from (by
                                                                            set_option backward.isDefEq.respectTransparency false in
                                                                            let q4 := claims letters
                                                                            let q5 := tgt (ci c)
                                                                            have q6 := @see._proof_1 letters q5 (cr c) (Claim.offset c) (cx c)
                                                                            let q10 := targets letters
                                                                            let q15 := Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty letters
                                                                            let q31 := sensors q5
                                                                            have q34 := fun (q17 : ShelfModel.Stage) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ letters _ (fun i => font)
                                                                              (@Transfer.Prog.models_empty q17) (@Transfer.tr_std q17 Alphabet font) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q18 :);
                                                                              have q33 := (fun (q20 : ShelfModel.Sample → Alphabet.Claim font) (q21 : Rep q17 c q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                              Alphabet.Claim font) q4 _ c _ q20 (@Transfer.Prog.models_empty q17) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                              Alphabet.Claim ρ.2) q4 _ c _ q20 q18 q21 :); have q24 := (@Transfer.Prog.rep_read q17 ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Claim ρ.2) (fun ρ =>
                                                                              ρ.1.2.Target) (fun ρ => ρ.2.target) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Claim ρ.2) q4 q15 c) q10
                                                                              (@Claim.target._proof_1 letters c) (fun i => ⟨⟨PUnit.unit, font⟩, q20 i⟩) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => font.Target) q10 _
                                                                              (Claim.target c) _ (fun i => (q20 i).target) (@Transfer.Prog.models_empty q17) q24 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2) _ _ q25 :);
                                                                              have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (ci c) _ (fun i => (q20 i).target) (@Transfer.Prog.models_empty q17) q26 :);
                                                                              have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 (ci c)) _ q27 :); have q29 := (@Transfer.Prog.models_push q17 ((_ : PUnit.{1}) × Alphabet) (fun ρ =>
                                                                              ρ.2.Target) q10 q15 q5 (fun i => ⟨PUnit.unit, font⟩) (fun i => (q20 i).target) q18 q28 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                              ρ.1.2.Sensor ρ.2) _ _ q29 :); have q32 := (Transfer.Prog.fits _ (fun ρ => font.Sensor ρ.2.target) (fun ρ => ρ.2.sensor) _ q31 _ q22 q30 :);
                                                                              (Transfer.doneBase q17 _ q32 :) :); (Transfer.dischargeFixed _ _ q4 _ _ q19 q33 :)
                                                                            let q37 := Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q10 q15 q5
                                                                            have q57 := fun (q41 : ShelfModel.Stage) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ letters _ (fun i => font)
                                                                              (@Transfer.Prog.models_empty q41) (@Transfer.tr_std q41 Alphabet font) :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q42 :);
                                                                              have q56 := (fun (q44 : ShelfModel.Sample → Alphabet.Claim font) (q45 : Rep q41 c q44) => have q46 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                              Alphabet.Claim font) q4 _ c _ q44 (@Transfer.Prog.models_empty q41) q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                              Alphabet.Claim ρ.2) q4 _ c _ q44 q42 q45 :); have q48 := (@Transfer.Prog.rep_read q41 ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Claim ρ.2) (fun ρ =>
                                                                              ρ.1.2.Target) (fun ρ => ρ.2.target) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Claim ρ.2) q4 q15 c) q10
                                                                              (@Claim.target._proof_1 letters c) (fun i => ⟨⟨PUnit.unit, font⟩, q44 i⟩) q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => font.Target) q10 _
                                                                              (Claim.target c) _ (fun i => (q44 i).target) (@Transfer.Prog.models_empty q41) q48 :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2) _ _ q49 :);
                                                                              have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (ci c) _ (fun i => (q44 i).target) (@Transfer.Prog.models_empty q41) q50 :);
                                                                              have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (tgt._proof_1 (ci c)) _ q51 :); have q53 := (@Transfer.Prog.models_push q41 ((_ : PUnit.{1}) × Alphabet) (fun ρ =>
                                                                              ρ.2.Target) q10 q15 q5 (fun i => ⟨PUnit.unit, font⟩) (fun i => (q44 i).target) q42 q52 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                              Alphabet.Expr ρ.1.2 ρ.2) _ _ q53 :); have q55 := (@Transfer.Prog.fits q41 ((_ : PUnit.{1}) × Alphabet.Claim font) (fun ρ => Alphabet.Expr font ρ.2.target)
                                                                              (fun ρ => ρ.2.expr) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet.Claim font) q4 Transfer.Prog.empty c) (exprs q5) (fun i => ⟨PUnit.unit, q44 i⟩) q46 q54 :);
                                                                              (Transfer.doneBase q41 _ q55 :) :); (Transfer.dischargeFixed _ _ q4 _ _ q43 q56 :)
                                                                            have q65 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ letters _ (fun i => font)
                                                                              (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Alphabet font) :); have q63 := (fun (q2 : ShelfModel.Sample → Alphabet.Claim font) (q3 : Rep q1 c q2) =>
                                                                              have q8 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Claim ρ.2) q4 _ c _ q2 q7 q3 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                              (@Claim.target._proof_1 letters c) _ q8 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => font.Target) q10 _ (Claim.target c) _ (fun i => (q2 i).target)
                                                                              (@Transfer.Prog.models_empty q1) q9 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                              Type) (GermKit.U.standard Type) _ (ci c) _ (fun i => (q2 i).target) (@Transfer.Prog.models_empty q1) q12 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                              (tgt._proof_1 (ci c)) _ q13 :); have q16 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q10 q15 q5 (fun i =>
                                                                              ⟨PUnit.unit, font⟩) (fun i => (q2 i).target) q7 q14 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Claim font) q4 _ c _ q2
                                                                              (@Transfer.Prog.models_empty q1) q3 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q34) _ q35 :);
                                                                              have q38 := (@Transfer.Prog.models_push q1 ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => ρ.1.2.Sensor ρ.2) q31 q37 (cr c) (fun i =>
                                                                              ⟨⟨PUnit.unit, font⟩, (q2 i).target⟩) (fun i => (q2 i).sensor) q16 q36 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                              (@Claim.offset._proof_1 letters c) _ q8 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Claim.offset c) _ (fun i =>
                                                                              (q2 i).offset) q38 q39 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q57) _ q35 :); have q59 := (@Transfer.Prog.models_push q1
                                                                              ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) × ℝ) (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (exprs q5) (Transfer.Prog.push
                                                                              ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
                                                                              ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => ρ.1.2.Sensor ρ.2) q31 q37 (cr c)) (Claim.offset c)) (cx c) (fun i =>
                                                                              ⟨⟨⟨⟨PUnit.unit, font⟩, (q2 i).target⟩, (q2 i).sensor⟩, (q2 i).offset⟩) (fun i => (q2 i).expr) q40 q58 :); have q60 := (Transfer.tr_eq _ _ (see (cr c)
                                                                              (Claim.offset c) (cx c)) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q59) q3 :); have q62 := (Transfer.finish _ _ q60 (fun (q61 : ShelfModel.Sample) => q0
                                                                              (q2 q61)) :); (Transfer.doneBase q1 _ q62 :) :); (Transfer.dischargeFixed _ _ q4 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                                                                                                                  (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ _))) q63 :)
                                                                            exact Transfer.doneClose _ _ q65); clear c; intro c); rfl

lemma safe (c : Safe p) :
    Valid p (cr c.val) ∧ D.Mod c.val.offset ∧ (budget p).Good (cx c.val) :=
  ((budget p).safe_see ..).mp (by rw [parsed]; exact c.prop)

abbrev carrier (c : Safe p) : Wire D :=
  @Little.Wire.mk _ (ci c.val) (valid_small p (safe c).1)

/-- Read the expression of a safe claim. -/
abbrev parse (c : Safe p) : Sigil p (carrier c) := ⟨cx c.val,(safe c).2.2⟩

/-- Interpretation of a constraint: expression membership in a sensed cut. -/
def test (l : Line R) (c : Safe p) :=
  (scan l (parse c)).preimage (readValid p (carrier c) (cr c.val) (safe c).1)

lemma tight_test (l : Line R) (c : Safe p) : p.Tight (test l c) :=
  p.tight_preimage _ ((valid_iff p).mp (safe c).1).2

lemma legal_carrier : Legal (@carrier D G kx C h X p) := by unfold carrier; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (NSA.Arr ↑J ↑I)) (x : NSA.Obj.El ↑J → Safe p) (a : Plot x) => Plot.app (Plot.app (Wire.legal_mk J)
                                                              (Transfer.Prog.plot_readType ((_ : PUnit.{1}) × font.Target) (fun (ρ : (_ : PUnit.{1}) × font.Target) => ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun (ρ : PUnit.{1}) =>
                                                              font.Target) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Claim ρ.2) (fun
                                                              (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Claim ρ.2) => ρ.1.2.Target) (fun (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Claim ρ.2) => ρ.2.target)
                                                              (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Alphabet) (fun (ρ : (_ : PUnit.{1}) × Alphabet) => Alphabet.Claim ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun
                                                              (ρ : PUnit.{1}) => Alphabet) (fixed Alphabet) Transfer.Prog.empty letters) J) (plot_val a)))))) (plot_proof fun (i : NSA.Obj.El ↑J) =>
  (fun {D G : Scale} {kx : Sig G} {C : HX G kx} {h : D ≤ G} {X : HX.Obj C} {p : Plate h X} (c : Safe p) => valid_small p (safe c).left) (x i))
lemma legal_parse : Legal (@parse D G kx C h X p) := by unfold parse; exact fun I => plot_fun fun J r x a => plot_subtype_mk (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Alphabet.Claim font) (fun ρ => Alphabet.Expr font ρ.2.target) (fun ρ =>
  ρ.2.expr) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Alphabet.Claim font) (legal_auto Transfer.Prog.empty J) (plot_val a)))
lemma legal_test : Legal (@test D G kx C h X p) := by unfold test; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (NSA.Arr ↑J ↑I)) (x : NSA.Obj.El ↑J → Little.Wire D) (a : Plot x) => plot_fun fun (J_1 : Probe)
                                                        (r : NSA.Obj.El (NSA.Arr ↑J_1 ↑J)) (x_1 : (j : NSA.Obj.El ↑J_1) → Line (x (ieval r j))) (a_1 : Plot x_1) => plot_fun fun (J_2 : Probe) (r_1 : NSA.Obj.El (NSA.Arr ↑J_2 ↑J_1))
                                                        (x_2 : NSA.Obj.El ↑J_2 → Safe p) (a_2 : Plot x_2) => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_preimage J_2) (Plot.app (Plot.app (Plot.app (legal_on J_2) (plot_proof fun
                                                        (i : NSA.Obj.El ↑J_2) => h)) (legal_auto X J_2)) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app
                                                        (Plot.app (Plot.app (legal_on J_2) (plot_proof fun (i : NSA.Obj.El ↑J_2) => h)) (legal_auto X J_2)) (Plot.app (legal_carrier J_2) a_2))) (Plot.app (Plot.app (Plot.app (Plot.app
                                                        (legal_scan J_2) (Plot.app (legal_carrier J_2) a_2)) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))
                                                        (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (Plot.app (legal_parse J_2) a_2))) (Plot.app (Plot.app (Plot.app (legal_readValid p J_2)
  (Plot.app (legal_carrier J_2) a_2)) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Alphabet.Claim font) (fun (ρ : (_ : PUnit.{1}) × Alphabet.Claim font) => font.Sensor ρ.2.target) (fun (ρ : (_ : PUnit.{1}) × Alphabet.Claim font) =>
  ρ.2.sensor) (Transfer.Prog.plot_push PUnit.{1} (fun (ρ : PUnit.{1}) => Alphabet.Claim font) (legal_auto Transfer.Prog.empty J_2) (plot_val a_2)))) (plot_proof fun (i : NSA.Obj.El ↑J_2) =>
  (fun {D G : Scale} {kx : Sig G} {C : HX G kx} {h : D ≤ G} {X : HX.Obj C} {p : Plate h X} (c : Safe p) => (safe c).left) (x_2 i)))

lemma port_inj : Function.Injective (@port D) := by
  rintro ⟨a,_⟩ ⟨b,_⟩ e
  obtain rfl : a = b := tgt_inj e
  rfl

lemma test_eq (l : Line R) (c : Safe p) (x : Sigil p A)
    {r : Sensor (port A)} {d} (e : see r d x.val = c.val) :
    test l c = (scan l x).preimage (body p A r) := by
  have z : see r d x.val = see (cr c.val) c.val.offset (parse c).val :=
    e.trans (parsed c.val).symm
  obtain rfl : A = carrier c :=
    port_inj (by simpa only [Claim.target_see,carrier,port] using congrArg Claim.target z)
  obtain ⟨rfl,_,z'⟩ := Claim.injective z
  obtain rfl : x = parse c := Subtype.ext z'
  rfl

end OAI.NumberTheory.EllipticRank.PlateBuild
