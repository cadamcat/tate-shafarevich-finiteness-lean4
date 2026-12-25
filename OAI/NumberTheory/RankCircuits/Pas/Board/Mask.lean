-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Board.Tune

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth Matrix

abbrev Swatch (S : Obj.{0}) : Obj := S ⟶ᵢ fixed Bool

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X : C.Obj}
variable {S A : Obj.{0}}

def toggle (c : Swatch S) : Swatch S := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → Bool)) (fun ρ => (delta% (delta% ρ.1).2) → Bool) (fun ρ s => !(delta% ρ.2) s) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
  (delta% ρ.2) → Bool) (Swatch S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) c) (Swatch S) (by
                                            (set_option backward.isDefEq.respectTransparency false in
                                             have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                               (GermKit.U.standard Type) _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _ (fun i => Bool) q4
                                               (@Transfer.tr_std q1 Type Bool) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q15 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2
                                               (q7.run i) → Bool) (q9 : Rep q7.stage c q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i))
                                               (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _ (fun i => Bool) q10
                                               (@Transfer.tr_std q7.stage Type Bool) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Bool)
                                               (Swatch S) _ c _ q8 q10 q9 :); have q14 := (@Transfer.Prog.fits q7.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Bool)) (fun ρ => ρ.1.2 → Bool) (fun ρ s => !ρ.2 s) (Transfer.Prog.push
                                               ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Bool) (Swatch S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) c) (Swatch S) (fun i => ⟨⟨PUnit.unit, q2
                                               (q7.run i)⟩, q8 i⟩) q13 q12 :); (Transfer.doneBase q7.stage _ q14 :) :); (Transfer.discharge _ _ (Swatch S) _ _ q6 q15 :) :);
                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q16 :)
                                             exact Transfer.doneClose _ _ q18))

variable [HIdx S]

def zMask (c : Swatch S) : zMat S :=
  @Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq (delta% ρ.2)) × ((delta% (delta% ρ.1).2) → Bool)) (fun ρ => Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) ℤ) (fun
    (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq (delta% ρ.2)) × ((delta% (delta% ρ.1).2) → Bool)) => @diagonal (delta% (delta% (delta% ρ.1).1).2) ℤ (delta% (delta% ρ.1).2) _ (fun s => if (delta% ρ.2) s = true then 1 else 0))
    (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq (delta% ρ.2)) (fun ρ => (delta% (delta% ρ.1).2) → Bool) (Swatch S) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => DecidableEq (delta% ρ.2)) (DecEqObj S)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) idxDec) c) (zMat S) (by
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1
       have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q20 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → DecidableEq (q2 (q4.run i))) (q6 : Rep q4.stage
         (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q4.run i))) idxDec q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i))
         (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _ (fun i => Bool) q7 (@Transfer.tr_std q4.stage Type Bool) :);
         have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q19 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → q2 (q4.run (q10.run i)) → Bool) (q12 : Rep q10.stage c q11) =>
         have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :);
         have q14 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ (fun i => q5 (q10.run i)) q13 (Rep.reidx q6 q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Bool)
         (Swatch S) _ c _ q11 q14 q12 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run i))) q13 (Rep.reidx (Rep.reidx q3 q4) q10) :);
         have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q16 :); have q18 := (@Transfer.Prog.fits q10.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) × (ρ.1.2 → Bool)) (fun ρ =>
         Matrix ρ.1.1.2 ρ.1.1.2 ℤ) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) × (ρ.1.2 → Bool)) => @diagonal ρ.1.1.2 ℤ ρ.1.2 _ (fun s => if ρ.2 s = true then 1 else 0)) (Transfer.Prog.push
         ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) (fun ρ => ρ.1.2 → Bool) (Swatch S) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => DecidableEq ρ.2) (DecEqObj S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
         (GermKit.U.standard Type) Transfer.Prog.empty S) idxDec) c) (zMat S) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run i))⟩, q5 (q10.run i)⟩, q11 i⟩) q15 q17 :); (Transfer.doneBase q10.stage _ q18 :) :); (Transfer.discharge _ _
         (Swatch S) _ _ q9 q19 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q20 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q22 :)
       exact Transfer.doneClose _ _ q24))

def zRot (σ : HPerm S) : zMat S :=
  @Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) ≃ (delta% ρ.2))) × DecidableEq (delta% (delta% ρ.1).2)) (fun ρ => Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) ℤ) (fun
    (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) ≃ (delta% ρ.2))) × DecidableEq (delta% (delta% ρ.1).2)) => @DFunLike.coe (((delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% (delta% ρ.1).1).2) → ℤ) ≃ Matrix
    (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) ℤ) ((delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% (delta% ρ.1).1).2) → ℤ) (fun x => Matrix (delta% (delta% (delta% ρ.1).1).2)
    (delta% (delta% (delta% ρ.1).1).2) ℤ) _ of (fun (s : (delta% (delta% (delta% ρ.1).1).2)) => fun (t : (delta% (delta% (delta% ρ.1).1).2)) => @ite ℤ (DFunLike.coe (delta% (delta% ρ.1).2) s = t) ((delta% ρ.2) (DFunLike.coe
    (delta% (delta% ρ.1).2) s) t) 1 0)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) ≃ (delta% ρ.2))) (fun ρ => DecidableEq (delta% (delta% ρ.1).2)) (DecEqObj S) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
    (delta% ρ.2) ≃ (delta% ρ.2)) (HPerm S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) σ) idxDec) (zMat S) (by
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1
       have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q20 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → DecidableEq (q2 (q4.run i))) (q6 : Rep q4.stage
         (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q4.run i))) idxDec q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i))
         (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i)) q7 (Rep.reidx q3 q4) :);
         have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q8 :); have q19 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → q2 (q4.run (q10.run i)) ≃ q2 (q4.run (q10.run i))) (q12 : Rep q10.stage σ q11) =>
         have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :);
         have q14 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 ≃ ρ.2) (HPerm S) _ σ _ q11 q13 q12 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj S) _ idxDec _ (fun i => q5 (q10.run i)) q14
         (Rep.reidx q6 q10) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run i))) q13 (Rep.reidx (Rep.reidx q3 q4) q10) :); have q17 := (Transfer.Prog.rep_readType _
         (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q16 :); have q18 := (@Transfer.Prog.fits q10.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 ≃ ρ.2)) × DecidableEq ρ.1.2) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ℤ) (fun
         (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 ≃ ρ.2)) × DecidableEq ρ.1.2) => @DFunLike.coe ((ρ.1.1.2 → ρ.1.1.2 → ℤ) ≃ Matrix ρ.1.1.2 ρ.1.1.2 ℤ) (ρ.1.1.2 → ρ.1.1.2 → ℤ) (fun x => Matrix ρ.1.1.2 ρ.1.1.2 ℤ) _ of (fun (s : ρ.1.1.2) =>
         fun (t : ρ.1.1.2) => @ite ℤ (DFunLike.coe ρ.1.2 s = t) (ρ.2 (DFunLike.coe ρ.1.2 s) t) 1 0)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 ≃ ρ.2)) (fun ρ => DecidableEq ρ.1.2) (DecEqObj S) (Transfer.Prog.push
         ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 ≃ ρ.2) (HPerm S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) σ) idxDec) (zMat S) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run
         (q10.run i))⟩, q11 i⟩, q5 (q10.run i)⟩) q15 q17 :); (Transfer.doneBase q10.stage _ q18 :) :); (Transfer.discharge _ _ (HPerm S) _ _ q9 q19 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
         (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q22 :)
       exact Transfer.doneClose _ _ q24))

lemma zHt_mask (c : Swatch S) : zHt (zMask c) = 0 := by
  have h : HFinite S := inferInstance
  (suffices q0 : ∀ {S : Type}, Finite S → ∀ (capture : DecidableEq S) (c : S → Bool), zHeight (diagonal fun s => if c s = true then 1 else 0) = 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := GermKit.U.standard Type
      have q41 := fun (q18 : ShelfModel.Stage) => have q39 := (fun (q19 : ShelfModel.Sample → Type) (q20 : Rep q18 S q19) => have q37 := (fun (q21 : Reidx q18) (q22 : (i : ShelfModel.Sample) → DecidableEq (q19 (q21.run i)))
        (q23 : Rep q21.stage (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q19 (q21.run i))) idxDec q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q19 (q21.run i))
        (@Transfer.Prog.models_empty q21.stage) (Rep.reidx q20 q21) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Bool) _ (fun i => Bool) q24 (@Transfer.tr_std q21.stage Type Bool) :);
        have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q25 :); have q36 := (fun (q27 : Reidx q21.stage) (q28 : (i : ShelfModel.Sample) → q19 (q21.run (q27.run i)) → Bool) (q29 : Rep q27.stage c q28) =>
        have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q19 (q21.run (q27.run i))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx q20 q21) q27) :); have q31 := (Transfer.Prog.models_push _
        (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ (fun i => q22 (q27.run i)) q30 (Rep.reidx q23 q27) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Bool) (Swatch S) _ c _ q28 q31 q29 :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q19 (q21.run (q27.run i))) q30 (Rep.reidx (Rep.reidx q20 q21) q27) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q33 :);
        have q35 := (@Transfer.Prog.fits q27.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) × (ρ.1.2 → Bool)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ℤ) (fun
        (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) × (ρ.1.2 → Bool)) => @diagonal ρ.1.1.2 ℤ ρ.1.2 _ (fun s => if ρ.2 s = true then 1 else 0)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) (fun ρ =>
        ρ.1.2 → Bool) (Swatch S) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => DecidableEq ρ.2) (DecEqObj S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) idxDec) c) (zMat S) (fun i => ⟨⟨⟨PUnit.unit, q19
        (q21.run (q27.run i))⟩, q22 (q27.run i)⟩, q28 i⟩) q32 q34 :); (Transfer.doneBase q27.stage _ q35 :) :); (Transfer.discharge _ _ (Swatch S) _ _ q26 q36 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _
        (@Transfer.Prog.rep_readType q18 _ _ _ _ (@Transfer.Prog.models_push q18 (PUnit.{1}) _ q4 _ S _ q19 (@Transfer.Prog.models_empty q18) q20)) q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 (Type 1) Type) q39 :)
      have q56 := fun (q1 : ShelfModel.Stage) => have q54 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q5 := (Transfer.tr_fact (IsHFinite S) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q53 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), Finite (q2 (q6.run i))) => have q51 := (fun (q8 : Reidx q6.stage)
        (q9 : (i : ShelfModel.Sample) → DecidableEq (q2 (q6.run (q8.run i)))) (q10 : Rep q8.stage (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q6.run (q8.run i)))) idxDec q9) =>
        have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q6.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q6) q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ (fixed Bool) _ (fun i => Bool) q11 (@Transfer.tr_std q8.stage Type Bool) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q50 := (fun (q14 : Reidx q8.stage)
        (q15 : (i : ShelfModel.Sample) → q2 (q6.run (q8.run (q14.run i))) → Bool) (q16 : Rep q14.stage c q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q6.run (q8.run (q14.run i))))
        (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q8) q14) :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q41) _ (@Transfer.Prog.models_push _ _ _ _ _ c _ q15
        (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q17 (@Rep.reidx _ _ _ _ q9 q10 q14)) q16) :); have q43 := (@Transfer.Prog.models_push q14.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 ℤ) (zMat S)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) (zMask c) (fun i => ⟨PUnit.unit, q2 (q6.run (q8.run (q14.run i)))⟩) (fun i => diagonal fun s => if q15 i s = true then 1 else 0) q17 q42 :);
        have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@zHt._proof_1 S (zMask c)) _ q43 :); have q45 := (Transfer.tr_eq _ _ (zHt (zMask c)) _ _ _ q44 (@Transfer.tr_std q14.stage ℝ 0) :); have q48 := (fun (q46 : ShelfModel.Sample) => q0 (q7
        (q8.run (q14.run q46))) (q9 (q14.run q46)) (q15 q46) :); (Transfer.doneBase q14.stage _ (Transfer.finish _ _ q45 q48) :) :); (Transfer.discharge _ _ (Swatch S) _ _ q13 q50 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ S q2 q3 q6))) q51 :) :); (Transfer.dischargeProof _ _ _ h _ q5 q53 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q54 :)
      exact Transfer.doneClose _ _ q56); rename_i qc0; clear S qc0 zHt_mask c h; intro S h capture c)
  let := Fintype.ofFinite S
  apply le_antisymm _ (zHeight_nonneg _)
  refine zHeight_le.mpr ⟨le_rfl,fun s => ?_⟩
  rw [Finset.sum_eq_single s]
  · rw [diagonal_apply_eq]; split <;> simp
  · intro t _ h; simp [h.symm]
  · simp

lemma zHt_rot (σ : HPerm S) : zHt (zRot σ) = 0 := by
  have h : HFinite S := inferInstance
  (suffices q0 : ∀ {S : Type}, Finite S → ∀ (σ : S ≃ S) (capture : DecidableEq S), zHeight (DFunLike.coe of fun s t => if DFunLike.coe σ s = t then 1 else 0) = 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := GermKit.U.standard Type
      have q41 := fun (q18 : ShelfModel.Stage) => have q39 := (fun (q19 : ShelfModel.Sample → Type) (q20 : Rep q18 S q19) => have q37 := (fun (q21 : Reidx q18) (q22 : (i : ShelfModel.Sample) → DecidableEq (q19 (q21.run i)))
        (q23 : Rep q21.stage (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q19 (q21.run i))) idxDec q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q19 (q21.run i))
        (@Transfer.Prog.models_empty q21.stage) (Rep.reidx q20 q21) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q19 (q21.run i)) q24 (Rep.reidx q20 q21) :); have q26 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q25 :); have q36 := (fun (q27 : Reidx q21.stage) (q28 : (i : ShelfModel.Sample) → q19 (q21.run (q27.run i)) ≃ q19 (q21.run (q27.run i))) (q29 : Rep q27.stage σ q28) =>
        have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q19 (q21.run (q27.run i))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx q20 q21) q27) :); have q31 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2 ≃ ρ.2) (HPerm S) _ σ _ q28 q30 q29 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj S) _ idxDec _ (fun i => q22 (q27.run i)) q31 (Rep.reidx q23 q27) :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q19 (q21.run (q27.run i))) q30 (Rep.reidx (Rep.reidx q20 q21) q27) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q33 :);
        have q35 := (@Transfer.Prog.fits q27.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 ≃ ρ.2)) × DecidableEq ρ.1.2) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ℤ) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 ≃ ρ.2)) × DecidableEq ρ.1.2) =>
        @DFunLike.coe ((ρ.1.1.2 → ρ.1.1.2 → ℤ) ≃ Matrix ρ.1.1.2 ρ.1.1.2 ℤ) (ρ.1.1.2 → ρ.1.1.2 → ℤ) (fun x => Matrix ρ.1.1.2 ρ.1.1.2 ℤ) _ of (fun (s : ρ.1.1.2) => fun (t : ρ.1.1.2) => @ite ℤ (DFunLike.coe ρ.1.2 s = t) (ρ.2
        (DFunLike.coe ρ.1.2 s) t) 1 0)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 ≃ ρ.2)) (fun ρ => DecidableEq ρ.1.2) (DecEqObj S) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 ≃ ρ.2) (HPerm S)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) σ) idxDec) (zMat S) (fun i => ⟨⟨⟨PUnit.unit, q19 (q21.run (q27.run i))⟩, q28 i⟩, q22 (q27.run i)⟩) q32 q34 :); (Transfer.doneBase q27.stage _ q35 :) :);
        (Transfer.discharge _ _ (HPerm S) _ _ q26 q36 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType q18 _ _ _ _ (@Transfer.Prog.models_push q18 (PUnit.{1}) _ q4 _ S _ q19
        (@Transfer.Prog.models_empty q18) q20)) q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 (Type 1) Type) q39 :)
      have q58 := fun (q1 : ShelfModel.Stage) => have q56 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q5 := (Transfer.tr_fact (IsHFinite S) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q55 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), Finite (q2 (q6.run i))) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _
        (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q6.run i)) q8 (Rep.reidx q3 q6) :);
        have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q9 :); have q54 := (fun (q11 : Reidx q6.stage) (q12 : (i : ShelfModel.Sample) → q2 (q6.run (q11.run i)) ≃ q2 (q6.run (q11.run i))) (q13 : Rep q11.stage σ q12) =>
        have q52 := (fun (q14 : Reidx q11.stage) (q15 : (i : ShelfModel.Sample) → DecidableEq (q2 (q6.run (q11.run (q14.run i))))) (q16 : Rep q14.stage (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q6.run (q11.run
        (q14.run i))))) idxDec q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q6.run (q11.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q6) q11) q14) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 ≃ ρ.2) (HPerm S) _ σ _ (fun i => q12 (q14.run i)) q17 (@Rep.reidx _ _ _ σ q12 q13 q14) :); have q43 := (Transfer.Prog.models_push _ (fun ρ =>
        DecidableEq ρ.1.2) (DecEqObj S) _ idxDec _ q15 q42 q16 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q41) _ q43 :); have q45 := (@Transfer.Prog.models_push q14.stage ((_ : PUnit.{1}) × Type) (fun ρ =>
        Matrix ρ.2 ρ.2 ℤ) (zMat S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) (zRot σ) (fun i => ⟨PUnit.unit, q2 (q6.run (q11.run (q14.run i)))⟩) (fun i => DFunLike.coe of fun s t => if DFunLike.coe (q12
        (q14.run i)) s = t then 1 else 0) q17 q44 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@zHt._proof_1 S (zRot σ)) _ q45 :); have q47 := (Transfer.tr_eq _ _ (zHt (zRot σ)) _ _ _ q46 (@Transfer.tr_std q14.stage ℝ 0) :);
        have q50 := (fun (q48 : ShelfModel.Sample) => q0 (q7 (q11.run (q14.run q48))) (q12 (q14.run q48)) (q15 q48) :); (Transfer.doneBase q14.stage _ (Transfer.finish _ _ q47 q50) :) :); (Transfer.discharge _ _ (DecEqObj S) _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ S _ (Rep.reidx q3 q6) q11))) q52 :) :); (Transfer.discharge _ _
        (HPerm S) _ _ q10 q54 :) :); (Transfer.dischargeProof _ _ _ h _ q5 q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q56 :)
      exact Transfer.doneClose _ _ q58); rename_i qc0; clear S qc0 zHt_rot σ h; intro S h σ capture)
  let := Fintype.ofFinite S
  apply le_antisymm _ (zHeight_nonneg _)
  refine zHeight_le.mpr ⟨le_rfl,fun s => ?_⟩
  rw [Finset.sum_eq_single (σ s)]
  · simp
  · intro t _ h; simp [h.symm]
  · simp


omit [HIdx S] in
lemma toggle_toggle (c : Swatch S) : toggle (toggle c) = c := by
  (suffices q0 : ∀ {S : Type} (c : S → Bool), (fun s => !(fun s => !c s) s) = c from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q11 := Swatch S
      let q25 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S
      have q30 := fun (q12 : ShelfModel.Stage) => have q28 := (fun (q13 : ShelfModel.Sample → Type) (q14 : Rep q12 S q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q13 (@Transfer.Prog.models_empty q12) q14 :);
        have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Bool) _ (fun i => Bool) q15 (@Transfer.tr_std q12 Type Bool) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :); have q27 := (fun
        (q18 : Reidx q12) (q19 : (i : ShelfModel.Sample) → q13 (q18.run i) → Bool) (q20 : Rep q18.stage (toggle c) q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q13 (q18.run i))
        (@Transfer.Prog.models_empty q18.stage) (Rep.reidx q14 q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Bool) _ (fun i => Bool) q21 (@Transfer.tr_std q18.stage Type Bool) :);
        have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Bool) q11 _ (toggle c) _ q19 q21 q20 :); have q26 := (@Transfer.Prog.fits q18.stage
        ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Bool)) (fun ρ => ρ.1.2 → Bool) (fun ρ s => !ρ.2 s) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Bool) q11 q25 (toggle c)) q11 (fun i => ⟨⟨PUnit.unit, q13
        (q18.run i)⟩, q19 i⟩) q24 q23 :); (Transfer.doneBase q18.stage _ q26 :) :); (Transfer.discharge _ _ q11 _ _ q17 q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 (Type 1) Type) q28 :)
      have q49 := fun (q32 : ShelfModel.Stage) => have q47 := (fun (q33 : ShelfModel.Sample → Type) (q34 : Rep q32 S q33) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q33 (@Transfer.Prog.models_empty q32) q34 :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Bool) _ (fun i => Bool) q35 (@Transfer.tr_std q32 Type Bool) :); have q37 := (@Transfer.Prog.rep_readType q32 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
        ρ.1.2 → ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 q25 (fixed Bool)) (fun i => ⟨⟨PUnit.unit, q33 i⟩, Bool⟩) q36 :); have q46 := (fun (q38 : Reidx q32) (q39 : (i : ShelfModel.Sample) → q33
        (q38.run i) → Bool) (q40 : Rep q38.stage c q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q33 (q38.run i)) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx q34 q38) :);
        have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Bool) q11 _ c _ q39 q41 q40 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Bool) _ (fun i => Bool) q41 (@Transfer.tr_std q38.stage Type Bool) :);
        have q44 := (@Transfer.Prog.rep_readType q38.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 q25 (fixed Bool)) (fun i => ⟨⟨PUnit.unit, q33
        (q38.run i)⟩, Bool⟩) q43 :); have q45 := (@Transfer.Prog.fits q38.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Bool)) (fun ρ => ρ.1.2 → Bool) (fun ρ s => !ρ.2 s) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        ρ.2 → Bool) q11 q25 c) q11 (fun i => ⟨⟨PUnit.unit, q33 (q38.run i)⟩, q39 i⟩) q42 q44 :); (Transfer.doneBase q38.stage _ q45 :) :); (Transfer.discharge _ _ q11 _ _ q37 q46 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 (Type 1) Type) q47 :)
      have q61 := fun (q1 : ShelfModel.Stage) => have q59 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Bool) _ (fun i => Bool) q5 (@Transfer.tr_std q1 Type Bool) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q58 := (fun
        (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → Bool) (q10 : Rep q8.stage c q9) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage)
        (Rep.reidx q3 q8) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Bool) q11 _ c _ q9 q31 q10 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q49) _ q50 :);
        have q52 := (@Transfer.Prog.models_push q8.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Bool) q11 q25 (toggle c) (fun i => ⟨PUnit.unit, q2 (q8.run i)⟩) (fun i s => !q9 i s) q31 q51 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q30) _ q52 :); have q54 := (Transfer.tr_eq _ _ (toggle (toggle c)) _ _ _ q53 q10 :); have q56 := (fun (q55 : ShelfModel.Sample) => @q0 (q2 (q8.run q55)) (q9 q55) :); (Transfer.doneBase q8.stage _
        (Transfer.finish _ _ q54 q56) :) :); (Transfer.discharge _ _ q11 _ _ q7 q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q59 :)
      exact Transfer.doneClose _ _ q61); clear S toggle_toggle c; intro S c); simp

lemma fits_mask {c : Swatch S} {f g : S ⟶ᵢ A}
    (h : ∀ s, c s = std true → f s = g s) : Fits (zMask c) f g := by
  (suffices q0 : ∀ {x8 : Type}, ∀ {x9 : x8 → Bool}, ∀ {x10 : Type}, ∀ {x11 : x8 → x10}, ∀ {x12 : x8 → x10}, (∀ (s : x8), x9 s = true → x11 s = x12 s) → ∀ (capture : DecidableEq x8), ∀ (i : x8), ∀ (j : x8), (@Not (@Eq ℤ (diagonal (fun s =>
     if x9 s = true then 1 else 0) i j) (@OfNat.ofNat ℤ (nat_lit 0) Zero.toOfNat0))) → x11 j = x12 i from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := GermKit.U.standard Type
      have q87 := fun (q64 : ShelfModel.Stage) => have q85 := (fun (q65 : ShelfModel.Sample → Type) (q66 : Rep q64 S q65) => have q83 := (fun (q67 : Reidx q64) (q68 : (i : ShelfModel.Sample) → DecidableEq (q65 (q67.run i)))
        (q69 : Rep q67.stage (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q65 (q67.run i))) idxDec q68) => have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q65 (q67.run i))
        (@Transfer.Prog.models_empty q67.stage) (Rep.reidx q66 q67) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Bool) _ (fun i => Bool) q70 (@Transfer.tr_std q67.stage Type Bool) :);
        have q72 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q71 :); have q82 := (fun (q73 : Reidx q67.stage) (q74 : (i : ShelfModel.Sample) → q65 (q67.run (q73.run i)) → Bool) (q75 : Rep q73.stage c q74) =>
        have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q65 (q67.run (q73.run i))) (@Transfer.Prog.models_empty q73.stage) (Rep.reidx (Rep.reidx q66 q67) q73) :); have q77 := (Transfer.Prog.models_push _
        (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ (fun i => q68 (q73.run i)) q76 (Rep.reidx q69 q73) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Bool) (Swatch S) _ c _ q74 q77 q75 :);
        have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q65 (q67.run (q73.run i))) q76 (Rep.reidx (Rep.reidx q66 q67) q73) :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q79 :);
        have q81 := (@Transfer.Prog.fits q73.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) × (ρ.1.2 → Bool)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ℤ) (fun
        (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) × (ρ.1.2 → Bool)) => @diagonal ρ.1.1.2 ℤ ρ.1.2 _ (fun s => if ρ.2 s = true then 1 else 0)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) (fun ρ =>
        ρ.1.2 → Bool) (Swatch S) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => DecidableEq ρ.2) (DecEqObj S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) idxDec) c) (zMat S) (fun i => ⟨⟨⟨PUnit.unit, q65
        (q67.run (q73.run i))⟩, q68 (q73.run i)⟩, q74 i⟩) q78 q80 :); (Transfer.doneBase q73.stage _ q81 :) :); (Transfer.discharge _ _ (Swatch S) _ _ q72 q82 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _
        (@Transfer.Prog.rep_readType q64 _ _ _ _ (@Transfer.Prog.models_push q64 (PUnit.{1}) _ q4 _ S _ q65 (@Transfer.Prog.models_empty q64) q66)) q83 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q64 (Type 1) Type) q85 :)
      have q126 := fun (q1 : ShelfModel.Stage) => have q124 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Bool) _ (fun i => Bool) q5 (@Transfer.tr_std q1 Type Bool) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q123 := (fun
        (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → Bool) (q10 : Rep q8.stage c q9) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage)
        (Rep.reidx q3 q8) :); have q121 := (fun (q11 : ShelfModel.Sample → Type) (q12 : Rep q8.stage A q11) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q11 q13 q12 :); have q15 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q120 := (fun (q16 : Reidx q8.stage) (q17 : (i : ShelfModel.Sample) → q2 (q8.run (q16.run i)) → q11 (q16.run i)) (q18 : Rep q16.stage f q17) => have q19 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q3 q8) q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q11
        (q16.run i)) q19 (Rep.reidx q12 q16) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q119 := (fun (q22 : Reidx q16.stage) (q23 : (i : ShelfModel.Sample) → q2 (q8.run (q16.run (q22.run i))) → q11
        (q16.run (q22.run i))) (q24 : Rep q22.stage g q23) => have q46 := (fun (q25 : Obj.El S) (q26 : Reidx q22.stage) (q27 : (i : ShelfModel.Sample) → q2 (q8.run (q16.run (q22.run (q26.run i))))) (q28 : Rep q26.stage q25 q27) =>
        have q29 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q16) q22) q26 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q16.run (q22.run (q26.run i)))))
        (@Transfer.Prog.models_empty q26.stage) q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Bool) _ (fun i => Bool) q30 (@Transfer.tr_std q26.stage Type Bool) :); have q32 := (Rep.reidx (Rep.reidx
        (Rep.reidx q10 q16) q22) q26 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr S (fixed Bool)) _ c _ (fun i => q9 (q16.run (q22.run (q26.run i)))) q31 q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) S _ q25 _ q27 q33 q28 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S (fixed Bool) c q25) _ q34 :); have q36 := (Transfer.tr_eq _ _ (ieval c q25) _ _ _ q35 (@Transfer.tr_std q26.stage Bool true) :);
        have q37 := (Rep.reidx (Rep.reidx (Rep.reidx q12 q16) q22) q26 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q11 (q16.run (q22.run (q26.run i)))) q30 q37 :); have q39 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2 → ρ.2) (Arr S A) _ f _ (fun i => q17 (q22.run (q26.run i))) q38 (Rep.reidx (@Rep.reidx _ _ _ f q17 q18 q22) q26) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q25 _ q27 q39 q28 :);
        have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S A f q25) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr S A) _ g _ (fun i => q23 (q26.run i)) q38 (@Rep.reidx _ _ _ g q23 q24 q26) :);
        have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q25 _ q27 q42 q28 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S A g q25) _ q43 :); have q45 := (Transfer.tr_eq _ _ (ieval f q25)
        (ieval g q25) _ _ q41 q44 :); (Transfer.tr_arrow _ _ _ _ q36 q45 :) :); have q47 := (Transfer.tr_all _ _ (fun s => ieval c s = std true → ieval f s = ieval g s) (fun i s => q9 (q16.run (q22.run i)) s = true → q17
        (q22.run i) s = q23 i s) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q16) q22) q46 :); have q118 := (fun (q48 : Reidx q22.stage) (q49 : ∀ (i : ShelfModel.Sample) (s : q2 (q8.run (q16.run (q22.run (q48.run i))))), q9 (q16.run (q22.run
        (q48.run i))) s = true → q17 (q22.run (q48.run i)) s = q23 (q48.run i) s) => have q116 := (fun (q50 : Reidx q48.stage) (q51 : (i : ShelfModel.Sample) → DecidableEq (q2 (q8.run (q16.run (q22.run (q48.run (q50.run i)))))))
        (q52 : Rep q50.stage (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q8.run (q16.run (q22.run (q48.run (q50.run i))))))) idxDec q51) => have q111 := (fun (q53 : Obj.El S) (q54 : Reidx q50.stage)
        (q55 : (i : ShelfModel.Sample) → q2 (q8.run (q16.run (q22.run (q48.run (q50.run (q54.run i))))))) (q56 : Rep q54.stage q53 q55) => have q99 := (Rep.reidx (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f _
        (@Rep.reidx _ _ _ f q17 q18 q22) q48) q50) q54 :); have q109 := (fun (q57 : Obj.El S) (q58 : Reidx q54.stage) (q59 : (i : ShelfModel.Sample) → q2 (q8.run (q16.run (q22.run (q48.run (q50.run (q54.run (q58.run i))))))))
        (q60 : Rep q58.stage q57 q59) => have q61 := (Rep.reidx (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q16) q22) q48) q50) q54) q58 :);
        have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q16.run (q22.run (q48.run (q50.run (q54.run (q58.run i)))))))) (@Transfer.Prog.models_empty q58.stage) q61 :);
        have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q16.run (q22.run (q48.run (q50.run (q54.run (q58.run i)))))))) q62 q61 :); have q88 := (Rep.reidx (@Rep.reidx _ _ _ c _ (@Rep.reidx _ _ _ c _
        (@Rep.reidx _ _ _ c _ (Rep.reidx (Rep.reidx q10 q16) q22) q48) q50) q54) q58 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ (fun i => q51 (q54.run (q58.run i))) q62
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q51 q52 q54) q58) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Bool) (Swatch S) _ c _ (fun i => q9 (q16.run (q22.run (q48.run (q50.run (q54.run
        (q58.run i))))))) q89 q88 :); have q91 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q87) _ q90 :); have q92 := (@Transfer.Prog.models_push q58.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ℤ)
        (HMatrix S S ℤ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) S) (zMask c) (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q16.run (q22.run (q48.run
        (q50.run (q54.run (q58.run i)))))))⟩, q2 (q8.run (q16.run (q22.run (q48.run (q50.run (q54.run (q58.run i)))))))⟩) (fun i => diagonal fun s => if q9 (q16.run (q22.run (q48.run (q50.run (q54.run
        (q58.run i)))))) s = true then 1 else 0) q63 q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q53 _ (fun i => q55 (q58.run i)) q92 (@Rep.reidx _ S _ q53 q55 q56 q58) :);
        have q94 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q57 _ q59 q93 q60 :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMatrix.entry._proof_1 S S ℤ (zMask c) q53 q57) _ q94 :); have q96 := (Transfer.tr_eq _ _
        (HMatrix.entry (zMask c) q53 q57) _ _ _ q95 (@Transfer.tr_std q58.stage ℤ 0) :); have q97 := (Rep.reidx (@Rep.reidx _ q4 _ A _ (@Rep.reidx _ q4 _ A _ (@Rep.reidx _ q4 _ A _ (Rep.reidx (Rep.reidx q12 q16) q22) q48) q50) q54) q58 :);
        have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q11 (q16.run (q22.run (q48.run (q50.run (q54.run (q58.run i))))))) q62 q97 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
        (Arr S A) _ f _ (fun i => q17 (q22.run (q48.run (q50.run (q54.run (q58.run i)))))) q98 (Rep.reidx q99 q58) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q57 _ q59 q100 q60 :);
        have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S A f q57) _ q101 :); have q103 := (Rep.reidx (@Rep.reidx _ _ _ g _ (@Rep.reidx _ _ _ g _ (@Rep.reidx _ _ _ g q23 q24 q48) q50) q54) q58 :);
        have q104 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr S A) _ g _ (fun i => q23 (q48.run (q50.run (q54.run (q58.run i))))) q98 q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q53 _ (fun i =>
        q55 (q58.run i)) q104 (@Rep.reidx _ S _ q53 q55 q56 q58) :); have q106 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S A g q53) _ q105 :); have q107 := (Transfer.tr_eq _ _ (ieval f q57) (ieval g q53) _ _ q102 q106 :);
        (Transfer.tr_arrow _ _ _ _ (Transfer.tr_not _ _ q96) q107 :) :); (Transfer.tr_all _ _ (fun j => HMatrix.entry (zMask c) q53 j ≠ 0 → ieval f j = ieval g q53) (fun (i : ShelfModel.Sample) => fun (j : q2 (q8.run (q16.run (q22.run
        (q48.run (q50.run (q54.run i))))))) => (@Not (@Eq ℤ (diagonal (fun s => if q9 (q16.run (q22.run (q48.run (q50.run (q54.run i))))) s = true then 1 else 0) (q55 i) j) 0)) → q17 (q22.run (q48.run (q50.run (q54.run i)))) j = q23
        (q48.run (q50.run (q54.run i))) (q55 i)) (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q16) q22) q48) q50) q54) q109 :) :); have q112 := (Transfer.tr_all _ _ (fun i =>
        ∀ (j : Obj.El S), HMatrix.entry (zMask c) i j ≠ 0 → ieval f j = ieval g i) (fun (i : ShelfModel.Sample) => fun (x43 : q2 (q8.run (q16.run (q22.run (q48.run (q50.run i)))))) => ∀ (j : q2 (q8.run (q16.run (q22.run (q48.run
        (q50.run i)))))), (@Not (@Eq ℤ (diagonal (fun s => if q9 (q16.run (q22.run (q48.run (q50.run i)))) s = true then 1 else 0) x43 j) 0)) → q17 (q22.run (q48.run (q50.run i))) j = q23 (q48.run (q50.run i)) x43) (@Rep.reidx _ q4 _ S _
        (@Rep.reidx _ q4 _ S _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q16) q22) q48) q50) q111 :); have q114 := (fun (q113 : ShelfModel.Sample) => q0 (q49 (q50.run q113)) (q51 q113) :); (Transfer.doneBase q50.stage _ (Transfer.finish (Fits
        (zMask c) f g) _ q112 q114) :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ S _
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q16) q22) q48))) q116 :) :); (Transfer.dischargeProof _ _ _ h _ q47 q118 :) :); (Transfer.discharge _ _ (Arr S A) _ _ q21 q119 :) :); (Transfer.discharge _ _ (Arr S A) _ _ q15 q120 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage (Type 1) Type) q121 :) :); (Transfer.discharge _ _ (Swatch S) _ _ q7 q123 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q124 :)
      exact Transfer.doneClose _ _ q126); rename_i qc0; clear S A qc0 fits_mask c f g h; intro S c A f g h capture)
  intro i j
  rw [diagonal_apply]
  split
  · rename_i e; subst j; simpa using h i
  · simp

lemma zMask_inf [HIdx A] (x : HP S A) (c : Swatch A) :
    hpInf x (zMask c) = zMask (icomp c (hpGet x)) := by
  (suffices q0 : ∀ {S A : Type} (x : Port S A) (capture : DecidableEq A) (c : A → Bool) (capture_1 : DecidableEq S), Eq (α := Matrix S S ℤ) (Port.infM x (diagonal fun (s : A) => if c s = true then OfNat.ofNat (nat_lit 1) else OfNat.ofNat
     (nat_lit 0))) (diagonal fun (s : S) => if (c ∘ x.get) s = true then OfNat.ofNat (nat_lit 1) else OfNat.ofNat (nat_lit 0)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2
      let q4 := GermKit.U.standard Type
      let q17 := fixed Bool
      have q57 := fun (q34 : ShelfModel.Stage) => have q55 := (fun (q35 : ShelfModel.Sample → Type) (q36 : Rep q34 A q35) => have q53 := (fun (q37 : Reidx q34) (q38 : (i : ShelfModel.Sample) → DecidableEq (q35 (q37.run i)))
        (q39 : Rep q37.stage (I := DecEqObj A) (α := fun (i : ShelfModel.Sample) => DecidableEq (q35 (q37.run i))) idxDec q38) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q35 (q37.run i))
        (@Transfer.Prog.models_empty q37.stage) (Rep.reidx q36 q37) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q17 _ (fun i => Bool) q40 (@Transfer.tr_std q37.stage Type Bool) :);
        have q42 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q41 :); have q52 := (fun (q43 : Reidx q37.stage) (q44 : (i : ShelfModel.Sample) → q35 (q37.run (q43.run i)) → Bool) (q45 : Rep q43.stage c q44) =>
        have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q35 (q37.run (q43.run i))) (@Transfer.Prog.models_empty q43.stage) (Rep.reidx (Rep.reidx q36 q37) q43) :); have q47 := (Transfer.Prog.models_push _
        (fun ρ => DecidableEq ρ.2) (DecEqObj A) _ idxDec _ (fun i => q38 (q43.run i)) q46 (Rep.reidx q39 q43) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Bool) (Swatch A) _ c _ q44 q47 q45 :);
        have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q35 (q37.run (q43.run i))) q46 (Rep.reidx (Rep.reidx q36 q37) q43) :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q49 :);
        have q51 := (@Transfer.Prog.fits q43.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) × (ρ.1.2 → Bool)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ℤ) (fun
        (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) × (ρ.1.2 → Bool)) => @diagonal ρ.1.1.2 ℤ ρ.1.2 _ (fun s => if ρ.2 s = true then 1 else 0)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) (fun ρ =>
        ρ.1.2 → Bool) (Swatch A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => DecidableEq ρ.2) (DecEqObj A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) idxDec) c) (zMat A) (fun i => ⟨⟨⟨PUnit.unit, q35
        (q37.run (q43.run i))⟩, q38 (q43.run i)⟩, q44 i⟩) q48 q50 :); (Transfer.doneBase q43.stage _ q51 :) :); (Transfer.discharge _ _ (Swatch A) _ _ q42 q52 :) :); (Transfer.discharge _ _ (DecEqObj A) _ _
        (@Transfer.Prog.rep_readType q34 _ _ _ _ (@Transfer.Prog.models_push q34 (PUnit.{1}) _ q4 _ A _ q35 (@Transfer.Prog.models_empty q34) q36)) q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q34 (Type 1) Type) q55 :)
      let q62 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) A
      let q77 := icomp c (hpGet x)
      let q83 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => DecidableEq ρ.2) (DecEqObj S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) idxDec
      have q90 := fun (q65 : ShelfModel.Stage) => have q88 := (fun (q66 : ShelfModel.Sample → Type) (q67 : Rep q65 S q66) => have q86 := (fun (q68 : Reidx q65) (q69 : (i : ShelfModel.Sample) → DecidableEq (q66 (q68.run i)))
        (q70 : Rep q68.stage (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q66 (q68.run i))) idxDec q69) => have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q66 (q68.run i))
        (@Transfer.Prog.models_empty q68.stage) (Rep.reidx q67 q68) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q17 _ (fun i => Bool) q71 (@Transfer.tr_std q68.stage Type Bool) :);
        have q73 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q72 :); have q85 := (fun (q74 : Reidx q68.stage) (q75 : (i : ShelfModel.Sample) → q66 (q68.run (q74.run i)) → Bool) (q76 : Rep q74.stage q77 q75) =>
        have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q66 (q68.run (q74.run i))) (@Transfer.Prog.models_empty q74.stage) (Rep.reidx (Rep.reidx q67 q68) q74) :); have q79 := (Transfer.Prog.models_push _
        (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ (fun i => q69 (q74.run i)) q78 (Rep.reidx q70 q74) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Bool) (Swatch S) _ q77 _ q75 q79 q76 :);
        have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q66 (q68.run (q74.run i))) q78 (Rep.reidx (Rep.reidx q67 q68) q74) :); have q82 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q81 :);
        have q84 := (@Transfer.Prog.fits q74.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) × (ρ.1.2 → Bool)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ℤ) (fun
        (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) × (ρ.1.2 → Bool)) => @diagonal ρ.1.1.2 ℤ ρ.1.2 _ (fun s => if ρ.2 s = true then 1 else 0)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) (fun ρ =>
        ρ.1.2 → Bool) (Swatch S) q83 q77) (zMat S) (fun i => ⟨⟨⟨PUnit.unit, q66 (q68.run (q74.run i))⟩, q69 (q74.run i)⟩, q75 i⟩) q80 q82 :); (Transfer.doneBase q74.stage _ q84 :) :); (Transfer.discharge _ _ (Swatch S) _ _ q73 q85 :) :);
        (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType q65 _ _ _ _ (@Transfer.Prog.models_push q65 (PUnit.{1}) _ q4 _ S _ q66 (@Transfer.Prog.models_empty q65) q67)) q86 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q65 (Type 1) Type) q88 :)
      have q114 := fun (q1 : ShelfModel.Stage) => have q112 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q110 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 A q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q8 :);
        have q109 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → Port (q2 (q10.run i)) (q5 (q10.run i))) (q12 : Rep q10.stage x q11) => have q107 := (fun (q13 : Reidx q10.stage) (q14 : (i : ShelfModel.Sample) → DecidableEq (q5
        (q10.run (q13.run i)))) (q15 : Rep q13.stage (I := DecEqObj A) (α := fun (i : ShelfModel.Sample) => DecidableEq (q5 (q10.run (q13.run i)))) idxDec q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i =>
        q5 (q10.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q6 q10) q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q17 _ (fun i => Bool) q16
        (@Transfer.tr_std q13.stage Type Bool) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :); have q106 := (fun (q20 : Reidx q13.stage) (q21 : (i : ShelfModel.Sample) → q5 (q10.run (q13.run
        (q20.run i))) → Bool) (q22 : Rep q20.stage c q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q10.run (q13.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q10) q13) q20) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => DecidableEq ρ.2) _ _ q23 :); have q105 := (fun (q25 : Reidx q20.stage) (q26 : (i : ShelfModel.Sample) → DecidableEq (q2 (q10.run (q13.run (q20.run
        (q25.run i)))))) (q27 : Rep q25.stage (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q10.run (q13.run (q20.run (q25.run i)))))) idxDec q26) => have q28 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q6 q10) q13) q20) q25 :); have q29 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q13) q20) q25 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q10.run (q13.run (q20.run
        (q25.run i))))) (@Transfer.Prog.models_empty q25.stage) q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run (q13.run (q20.run (q25.run i))))) q30 q28 :); have q32 := (Rep.reidx
        (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q11 q12 q13) q20) q25 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP S A) _ x _ (fun i => q11 (q13.run (q20.run (q25.run i)))) q31 q32 :);
        have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run (q13.run (q20.run (q25.run i))))) (@Transfer.Prog.models_empty q25.stage) q28 :); have q59 := (Transfer.Prog.models_push _ (fun ρ =>
        DecidableEq ρ.2) (DecEqObj A) _ idxDec _ (fun i => q14 (q20.run (q25.run i))) q58 (Rep.reidx (Rep.reidx q15 q20) q25) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Bool) (Swatch A) _ c _ (fun i => q21
        (q25.run i)) q59 (Rep.reidx q22 q25) :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q57) _ q60 :); have q63 := (@Transfer.Prog.models_push q25.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℤ) (zMat A) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) (HP S A) q62 x) (zMask c) (fun i =>
        ⟨⟨⟨PUnit.unit, q2 (q10.run (q13.run (q20.run (q25.run i))))⟩, q5 (q10.run (q13.run (q20.run (q25.run i))))⟩, q11 (q13.run (q20.run (q25.run i)))⟩) (fun i => diagonal fun s => if q21 (q25.run i) s = true then 1 else 0) q33 q61 :);
        have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpInf._proof_1 S A x (zMask c)) _ q63 :); have q91 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 S A x) _ q33 :); have q92 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q17 _ (fun i => Bool) q31 (@Transfer.tr_std q25.stage Type Bool) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr A q17) _ c _ (fun i => q21 (q25.run i)) q92 (Rep.reidx q22 q25) :);
        have q94 := (@Transfer.Prog.models_push q25.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr S A) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr A q17) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 q62 q17) c) (hpGet x) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q10.run (q13.run
        (q20.run (q25.run i))))⟩, q5 (q10.run (q13.run (q20.run (q25.run i))))⟩, Bool⟩, q21 (q25.run i)⟩) (fun i => (q11 (q13.run (q20.run (q25.run i)))).get) q93 q91 :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _
        (@icomp._proof_1 S A q17 c (hpGet x)) _ q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ q26 q30 q27 :); have q97 := (@Transfer.Prog.models_push q25.stage
        ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) (fun ρ => ρ.1.2 → Bool) (Swatch S) q83 q77 (fun i => ⟨⟨PUnit.unit, q2 (q10.run (q13.run (q20.run (q25.run i))))⟩, q26 i⟩) (fun i => q21 (q25.run i) ∘ (q11 (q13.run (q20.run
        (q25.run i)))).get) q96 q95 :); have q98 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q90) _ q97 :); have q99 := (Transfer.tr_eq _ _ (hpInf x (zMask c)) (zMask q77) _ _ q64 q98 :);
        have q103 : (∀ (q100 : ShelfModel.Sample), Eq (α := Matrix (q2 (q10.run (q13.run (q20.run (q25.run q100))))) (q2 (q10.run (q13.run (q20.run (q25.run q100))))) ℤ) (Port.infM (q11 (q13.run (q20.run (q25.run q100)))) (diagonal fun
          (s : q5 (q10.run (q13.run (q20.run (q25.run q100))))) => if q21 (q25.run q100) s = true then OfNat.ofNat (nat_lit 1) else OfNat.ofNat (nat_lit 0))) (diagonal fun (s : q2 (q10.run (q13.run (q20.run (q25.run q100))))) => if (q21
          (q25.run q100) ∘ Port.get (q11 (q13.run (q20.run (q25.run q100))))) s = true then OfNat.ofNat (nat_lit 1) else OfNat.ofNat (nat_lit 0))) := (fun (q100 : ShelfModel.Sample) => let q101 := (q13.run (q20.run (q25.run q100)) :); (@q0
        (q2 (q10.run q101)) (q5 (q10.run q101)) (q11 q101) (q14 (q20.run (q25.run q100))) (q21 (q25.run q100)) (q26 q100) :) :); (Transfer.doneBase q25.stage _ (Transfer.finish _ _ q99 q103) :) :); (Transfer.discharge _ _
        (DecEqObj S) _ _ q24 q105 :) :); (Transfer.discharge _ _ (Swatch A) _ _ q19 q106 :) :); (Transfer.discharge _ _ (DecEqObj A) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ A _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ A q5 q6 q10))) q107 :) :); (Transfer.discharge _ _ (HP S A) _ _ q9 q109 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q110 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q112 :)
      exact Transfer.doneClose _ _ q114); rename_i qc1 qc0; clear S A qc1 zMask_inf qc0 x c; intro S A x capture c capture); exact x.vary_diagonal _

lemma zRot_mul_inv (σ : HPerm S) : zRot σ * zRot σ⁻¹ = 1 := by
  (suffices q0 : ∀ {x4 : Type}, ∀ (capture : Fintype x4), ∀ (x6 : x4 ≃ x4), ∀ (x7 : DecidableEq x4), @Eq (Matrix x4 x4 ℤ) (@HMul.hMul (Matrix x4 x4 ℤ) (Matrix x4 x4 ℤ) (Matrix x4 x4 ℤ)
     (@instHMulOfFintypeOfMulOfAddCommMonoid x4 x4 x4 ℤ _ instDistribOfSemiring.toMul Int.instSemiring.toAddCommMonoid) (DFunLike.coe of fun s t => if DFunLike.coe x6 s = t then 1 else 0) (DFunLike.coe of fun s t => if DFunLike.coe
     (Equiv.symm x6) s = t then 1 else 0)) 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := GermKit.U.standard Type
      let q17 := DecEqObj S
      have q18 := @HMatrix.mul._proof_1 S S S ℤ Int.instSemiring qi1 (zRot σ) (zRot σ⁻¹)
      let q40 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S
      have q47 := fun (q23 : ShelfModel.Stage) => have q45 := (fun (q24 : ShelfModel.Sample → Type) (q25 : Rep q23 S q24) => have q43 := (fun (q26 : Reidx q23) (q27 : (i : ShelfModel.Sample) → DecidableEq (q24 (q26.run i)))
        (q28 : Rep q26.stage (I := q17) (α := fun (i : ShelfModel.Sample) => DecidableEq (q24 (q26.run i))) idxDec q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q24 (q26.run i))
        (@Transfer.Prog.models_empty q26.stage) (Rep.reidx q25 q26) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q24 (q26.run i)) q29 (Rep.reidx q25 q26) :); have q31 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q30 :); have q42 := (fun (q32 : Reidx q26.stage) (q33 : (i : ShelfModel.Sample) → q24 (q26.run (q32.run i)) ≃ q24 (q26.run (q32.run i))) (q34 : Rep q32.stage σ q33) =>
        have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q24 (q26.run (q32.run i))) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx (Rep.reidx q25 q26) q32) :); have q36 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2 ≃ ρ.2) (HPerm S) _ σ _ q33 q35 q34 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) q17 _ idxDec _ (fun i => q27 (q32.run i)) q36 (Rep.reidx q28 q32) :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q24 (q26.run (q32.run i))) q35 (Rep.reidx (Rep.reidx q25 q26) q32) :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q38 :);
        have q41 := (@Transfer.Prog.fits q32.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 ≃ ρ.2)) × DecidableEq ρ.1.2) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ℤ) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 ≃ ρ.2)) × DecidableEq ρ.1.2) =>
        @DFunLike.coe ((ρ.1.1.2 → ρ.1.1.2 → ℤ) ≃ Matrix ρ.1.1.2 ρ.1.1.2 ℤ) (ρ.1.1.2 → ρ.1.1.2 → ℤ) (fun x => Matrix ρ.1.1.2 ρ.1.1.2 ℤ) _ of (fun (s : ρ.1.1.2) => fun (t : ρ.1.1.2) => @ite ℤ (DFunLike.coe ρ.1.2 s = t) (ρ.2
        (DFunLike.coe ρ.1.2 s) t) 1 0)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 ≃ ρ.2)) (fun ρ => DecidableEq ρ.1.2) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 ≃ ρ.2) (HPerm S) q40 σ) idxDec) (zMat S)
        (fun i => ⟨⟨⟨PUnit.unit, q24 (q26.run (q32.run i))⟩, q33 i⟩, q27 (q32.run i)⟩) q37 q39 :); (Transfer.doneBase q32.stage _ q41 :) :); (Transfer.discharge _ _ (HPerm S) _ _ q31 q42 :) :); (Transfer.discharge _ _ q17 _ _
        (@Transfer.Prog.rep_readType q23 _ _ _ _ (@Transfer.Prog.models_push q23 (PUnit.{1}) _ q4 _ S _ q24 (@Transfer.Prog.models_empty q23) q25)) q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 (Type 1) Type) q45 :)
      let q51 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 q40 S) S) idxFin
      have q77 := fun (q53 : ShelfModel.Stage) => have q75 := (fun (q54 : ShelfModel.Sample → Type) (q55 : Rep q53 S q54) => have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q54 (@Transfer.Prog.models_empty q53) q55 :);
        have q57 := (Transfer.Prog.rep_readType _ (fun ρ => DecidableEq ρ.2) _ _ q56 :); have q74 := (fun (q58 : Reidx q53) (q59 : (i : ShelfModel.Sample) → DecidableEq (q54 (q58.run i))) (q60 : Rep q58.stage (I := q17) (α := fun
        (i : ShelfModel.Sample) => DecidableEq (q54 (q58.run i))) idxDec q59) => have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q54 (q58.run i)) (@Transfer.Prog.models_empty q58.stage) (Rep.reidx q55 q58) :);
        have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q54 (q58.run i)) q61 (Rep.reidx q55 q58) :); have q63 := (@Transfer.Prog.rep_readType q58.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 q40 S) (fun i => ⟨⟨PUnit.unit, q54 (q58.run i)⟩, q54 (q58.run i)⟩) q62 :); have q73 := (fun (q64 : Reidx q58.stage) (q65 : (i : ShelfModel.Sample) → q54 (q58.run
        (q64.run i)) ≃ q54 (q58.run (q64.run i))) (q66 : Rep q64.stage σ⁻¹ q65) => have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q54 (q58.run (q64.run i))) (@Transfer.Prog.models_empty q64.stage) (Rep.reidx
        (Rep.reidx q55 q58) q64) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 ≃ ρ.2) (HPerm S) _ (σ⁻¹) _ q65 q67 q66 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) q17 _ idxDec _ (fun i => q59
        (q64.run i)) q68 (Rep.reidx q60 q64) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q54 (q58.run (q64.run i))) q67 (Rep.reidx (Rep.reidx q55 q58) q64) :); have q71 := (Transfer.Prog.rep_readType _
        (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q70 :); have q72 := (@Transfer.Prog.fits q64.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 ≃ ρ.2)) × DecidableEq ρ.1.2) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ℤ) (fun
        (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 ≃ ρ.2)) × DecidableEq ρ.1.2) => @DFunLike.coe ((ρ.1.1.2 → ρ.1.1.2 → ℤ) ≃ Matrix ρ.1.1.2 ρ.1.1.2 ℤ) (ρ.1.1.2 → ρ.1.1.2 → ℤ) (fun x => Matrix ρ.1.1.2 ρ.1.1.2 ℤ) _ of (fun (s : ρ.1.1.2) =>
        fun (t : ρ.1.1.2) => @ite ℤ (DFunLike.coe ρ.1.2 s = t) (ρ.2 (DFunLike.coe ρ.1.2 s) t) 1 0)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 ≃ ρ.2)) (fun ρ => DecidableEq ρ.1.2) q17 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 ≃ ρ.2) (HPerm S) q40 σ⁻¹) idxDec) (zMat S) (fun i => ⟨⟨⟨PUnit.unit, q54 (q58.run (q64.run i))⟩, q65 i⟩, q59 (q64.run i)⟩) q69 q71 :); (Transfer.doneBase q64.stage _ q72 :) :);
        (Transfer.discharge _ _ (HPerm S) _ _ q63 q73 :) :); (Transfer.discharge _ _ q17 _ _ q57 q74 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q53 (Type 1) Type) q75 :)
      have q83 := @HMatrix.instOneElOfZero._proof_1 S ℤ qi1 instMulZeroClassOfSemiring.toZero Int.instRing.toAddGroupWithOne.toOne
      have q97 := fun (q1 : ShelfModel.Stage) => have q95 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q93 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Fintype (q2 (q5.run i))) (q7 : Rep q5.stage
        (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q5.run i))) idxFin q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage)
        (Rep.reidx q3 q5) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run i)) q8 (Rep.reidx q3 q5) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q9 :); have q92 := (fun
        (q11 : Reidx q5.stage) (q12 : (i : ShelfModel.Sample) → q2 (q5.run (q11.run i)) ≃ q2 (q5.run (q11.run i))) (q13 : Rep q11.stage σ q12) => have q90 := (fun (q14 : Reidx q11.stage) (q15 : (i : ShelfModel.Sample) → DecidableEq (q2
        (q5.run (q11.run (q14.run i))))) (q16 : Rep q14.stage (I := q17) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q5.run (q11.run (q14.run i))))) idxDec q15) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _
        (fun i => q2 (q5.run (q11.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q11) q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run
        (q11.run (q14.run i)))) q19 (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q11) q14) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q11.run (q14.run i)))) q20 (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q5) q11) q14) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj S) _ idxFin _ (fun i => q6 (q11.run (q14.run i))) q21 (Rep.reidx (Rep.reidx q7 q11) q14) :);
        have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 ≃ ρ.2) (HPerm S) _ σ _ (fun i => q12 (q14.run i)) q19 (@Rep.reidx _ _ _ σ q12 q13 q14) :); have q49 := (Transfer.Prog.models_push _ (fun ρ =>
        DecidableEq ρ.1.2) q17 _ idxDec _ q15 q48 q16 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q47) _ q49 :); have q52 := (@Transfer.Prog.models_push q14.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) (HMatrix S S ℤ) q51 (zRot σ) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q11.run (q14.run i)))⟩, q2 (q5.run (q11.run
        (q14.run i)))⟩, q2 (q5.run (q11.run (q14.run i)))⟩, q6 (q11.run (q14.run i))⟩) (fun i => DFunLike.coe of fun s t => if DFunLike.coe (q12 (q14.run i)) s = t then 1 else 0) q22 q50 :); have q78 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hsymm._proof_1 S S σ) _ (@Transfer.Prog.models_push _ _ _ _ _ σ _ _ q20 (@Rep.reidx _ _ _ σ q12 q13 q14)) :); have q79 := (@Transfer.Prog.models_push q14.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 ≃ ρ.2) (HPerm S) q40 (σ⁻¹)
        (fun i => ⟨PUnit.unit, q2 (q5.run (q11.run (q14.run i)))⟩) (fun i => Equiv.symm (q12 (q14.run i))) q19 q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) q17 _ idxDec _ q15 q79 q16 :);
        have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q77) _ q80 :); have q82 := (@Transfer.Prog.models_push q14.stage
        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) (HMatrix S S ℤ) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) (HMatrix S S ℤ) q51 (zRot σ)) (zRot σ⁻¹) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q11.run (q14.run i)))⟩, q2 (q5.run
        (q11.run (q14.run i)))⟩, q2 (q5.run (q11.run (q14.run i)))⟩, q6 (q11.run (q14.run i))⟩, DFunLike.coe of fun s t => if DFunLike.coe (q12 (q14.run i)) s = t then 1 else 0⟩) (fun i => DFunLike.coe of fun s t => if DFunLike.coe
        (Equiv.symm (q12 (q14.run i))) s = t then 1 else 0) q52 q81 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) q17 _ idxDec _ q15 q19 q16 :); have q85 := (Transfer.tr_eq _ _ (zRot σ * zRot σ⁻¹) _ _ _
        (Transfer.Prog.rep_read _ _ _ _ _ q18 _ q82) (Transfer.Prog.rep_read _ _ _ _ _ q83 _ q84) :); have q88 := (fun (q86 : ShelfModel.Sample) => @q0 (q2 (q5.run (q11.run (q14.run q86)))) (q6 (q11.run (q14.run q86))) (q12 (q14.run q86))
        (q15 q86) :); (Transfer.doneBase q14.stage _ (Transfer.finish _ _ q85 q88) :) :); (Transfer.discharge _ _ q17 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ S _ (Rep.reidx q3 q5) q11))) q90 :) :); (Transfer.discharge _ _ (HPerm S) _ _ q10 q92 :) :); (Transfer.discharge _ _ (FintObj S) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q93 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q95 :)
      exact Transfer.doneClose _ _ q97); rename_i qc0; clear S qc0 zRot_mul_inv σ; intro S capture σ capture); ext i j
  simp only [mul_apply, one_apply,of_apply,ite_mul,one_mul,zero_mul]; simp

namespace Board
set_option synthInstance.maxSize 4096

def mask (b : Board S X) (c : Swatch S) : X.End :=
  b.seat (zMask c)

def rot (b : Board S X) (σ : HPerm S) : X.Aut :=
  b.mount (zRot σ) (zRot σ⁻¹)

theorem legal_mask : Legal (@mask G _ C) := by unfold mask; exact fun I => plot_fun (α := fun i => HX.Obj C) (β := fun i x => {S : Obj.{0}} → [HIdx S] → Board S x → Obj.El (Swatch S) → HX.Obj.End x) fun J r x a => plot_fun (α := fun i =>
                                                 Obj) (β := fun i x_1 => [HIdx x_1] → Board x_1 (x i) → Obj.El (Swatch x_1) → HX.Obj.End (x i)) fun J_1 r x_1 a_1 => plot_fun (α := fun i => HIdx (x_1 i)) (β := fun i x_2 => Board (x_1 i) (x
                                                 (ieval r i)) → Obj.El (Swatch (x_1 i)) → HX.Obj.End (x (ieval r i))) fun J_2 r_1 x_2 a_2 => plot_fun (α := fun i => Board (x_1 (ieval r_1 i)) (x (ieval r (ieval r_1 i)))) (β := fun i x_3 =>
                                                 Obj.El (Swatch (x_1 (ieval r_1 i))) → HX.Obj.End (x (ieval r (ieval r_1 i)))) fun J_3 r_2 x_3 a_3 => plot_fun (α := fun i => Obj.El (Swatch (x_1 (ieval r_1 (ieval r_2 i)))))
                                                 (β := fun i x_4 => HX.Obj.End (x (ieval r (ieval r_1 (ieval r_2 i))))) fun J_4 r_3 x_4 a_4 => Plot.app (α := fun i => Obj.El (zMat (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))))
                                                 (β := fun i x_5 => HX.Obj.End (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i)))))) (Plot.app (α := fun i => Board (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))) (x (ieval r (ieval r_1 (ieval r_2
                                                 (ieval r_3 i)))))) (β := fun i x_5 => Obj.El (zMat (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) → HX.Obj.End (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i)))))) (Plot.app (α := fun i =>
                                                 HX.Obj C) (β := fun i x => Board (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))) x → Obj.El (zMat (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) → HX.Obj.End x) (Plot.app (α := fun i => Obj)
                                                 (β := fun i x => {X : HX.Obj C} → Board x X → Obj.El (zMat x) → HX.Obj.End X) (legal_seat J_4) (Plot.app (α := fun i => Obj.El ↑J_1) (β := fun i x => Obj) (Plot.asLegal (α := fun i =>
                                                 Obj) a_1 J_4) (Plot.app (α := fun i => Obj.El ↑J_2) (β := fun i x => Obj.El ↑J_1) (legal_ieval_const r_1 J_4) (Plot.app (α := fun i => Obj.El ↑J_3) (β := fun i x => Obj.El ↑J_2)
                                                 (legal_ieval_const r_2 J_4) (Plot.app (α := fun i => Obj.El ↑J_4) (β := fun i x => Obj.El ↑J_3) (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (α := fun i => Obj.El ↑J)
                                                 (β := fun i x => HX.Obj C) (Plot.asLegal (α := fun i => HX.Obj C) a J_4) (Plot.app (α := fun i => Obj.El ↑J_1) (β := fun i x => Obj.El ↑J) (legal_ieval_const r J_4) (Plot.app (α := fun i =>
                                                 Obj.El ↑J_2) (β := fun i x => Obj.El ↑J_1) (legal_ieval_const r_1 J_4) (Plot.app (α := fun i => Obj.El ↑J_3) (β := fun i x => Obj.El ↑J_2) (legal_ieval_const r_2 J_4) (Plot.app (α := fun i =>
                                                 Obj.El ↑J_4) (β := fun i x => Obj.El ↑J_3) (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (α := fun i => Obj.El ↑J_3) (β := fun i x_5 => Board (x_1 (ieval r_1 (ieval r_2 x_5))) (x
                                                 (ieval r (ieval r_1 (ieval r_2 x_5))))) (Plot.asLegal (α := fun i => Board (x_1 (ieval r_1 (ieval r_2 i))) (x (ieval r (ieval r_1 (ieval r_2 i))))) a_3 J_4) (Plot.app (α := fun i =>
                                                 Obj.El ↑J_4) (β := fun i x => Obj.El ↑J_3) (legal_ieval_const r_3 J_4) (plot_id J_4)))) (x := fun i => zMask (x_4 i)) (Transfer.Prog.plot_read
  ((ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) × (ρ.1.2 → Bool)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ℤ) (fun ρ => @diagonal _ _ ρ.1.2 _ fun s => if ρ.2 s = true then 1 else 0) (Transfer.Prog.plot_push
  ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) (fun ρ => ρ.1.2 → Bool) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => DecidableEq ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type) (legal_auto Transfer.Prog.empty J_4)
  (Plot.app (α := fun i => Obj.El ↑J_1) (β := fun i x => Obj) (Plot.asLegal (α := fun i => Obj) a_1 J_4) (Plot.app (α := fun i => Obj.El ↑J_2) (β := fun i x => Obj.El ↑J_1) (legal_ieval_const r_1 J_4) (Plot.app (α := fun i => Obj.El ↑J_3)
  (β := fun i x => Obj.El ↑J_2) (legal_ieval_const r_2 J_4) (Plot.app (α := fun i => Obj.El ↑J_4) (β := fun i x => Obj.El ↑J_3) (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (α := fun i => HIdx (x_1 (ieval r_1 (ieval r_2
  (ieval r_3 i))))) (β := fun i x => Obj.El (DecEqObj (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))))) (Plot.app (α := fun i => Obj) (β := fun i x => [self : HIdx x] → Obj.El (DecEqObj x)) (legal_idxDec J_4) (Plot.app (α := fun i =>
  Obj.El ↑J_1) (β := fun i x => Obj) (Plot.asLegal (α := fun i => Obj) a_1 J_4) (Plot.app (α := fun i => Obj.El ↑J_2) (β := fun i x => Obj.El ↑J_1) (legal_ieval_const r_1 J_4) (Plot.app (α := fun i => Obj.El ↑J_3) (β := fun i x =>
  Obj.El ↑J_2) (legal_ieval_const r_2 J_4) (Plot.app (α := fun i => Obj.El ↑J_4) (β := fun i x => Obj.El ↑J_3) (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (α := fun i => Obj.El ↑J_2) (β := fun i x => HIdx (x_1 (ieval r_1 x)))
  (Plot.asLegal (α := fun i => HIdx (x_1 (ieval r_1 i))) a_2 J_4) (Plot.app (α := fun i => Obj.El ↑J_3) (β := fun i x => Obj.El ↑J_2) (legal_ieval_const r_2 J_4) (Plot.app (α := fun i => Obj.El ↑J_4) (β := fun i x => Obj.El ↑J_3)
  (legal_ieval_const r_3 J_4) (plot_id J_4)))))) a_4))
theorem legal_rot : Legal (@rot G _ C) := by unfold rot; exact fun I => plot_fun (α := fun i => HX.Obj C) (β := fun i x => {S : Obj.{0}} → [HIdx S] → Board S x → Obj.El (HPerm S) → HX.Obj.Aut x) fun J r x a => plot_fun (α := fun i => Obj)
                                               (β := fun i x_1 => [HIdx x_1] → Board x_1 (x i) → Obj.El (HPerm x_1) → HX.Obj.Aut (x i)) fun J_1 r x_1 a_1 => plot_fun (α := fun i => HIdx (x_1 i)) (β := fun i x_2 => Board (x_1 i) (x
                                               (ieval r i)) → Obj.El (HPerm (x_1 i)) → HX.Obj.Aut (x (ieval r i))) fun J_2 r_1 x_2 a_2 => plot_fun (α := fun i => Board (x_1 (ieval r_1 i)) (x (ieval r (ieval r_1 i)))) (β := fun i x_3 =>
                                               Obj.El (HPerm (x_1 (ieval r_1 i))) → HX.Obj.Aut (x (ieval r (ieval r_1 i)))) fun J_3 r_2 x_3 a_3 => plot_fun (α := fun i => Obj.El (HPerm (x_1 (ieval r_1 (ieval r_2 i))))) (β := fun i x_4 =>
                                               HX.Obj.Aut (x (ieval r (ieval r_1 (ieval r_2 i))))) fun J_4 r_3 x_4 a_4 => Plot.app (α := fun i => Obj.El (zMat (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))))) (β := fun i x_5 => HX.Obj.Aut (x
                                               (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i)))))) (f := fun i => mount (x_3 (ieval r_3 i)) (zRot (x_4 i))) (Plot.app (α := fun i => Obj.El (zMat (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))))
                                               (β := fun i x_5 => Obj.El (zMat (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) → HX.Obj.Aut (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i)))))) (Plot.app (α := fun i => Board (x_1 (ieval r_1
                                               (ieval r_2 (ieval r_3 i)))) (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i)))))) (β := fun i x_5 => Obj.El (zMat (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) → Obj.El (zMat (x_1 (ieval r_1
                                               (ieval r_2 (ieval r_3 i))))) → HX.Obj.Aut (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i)))))) (Plot.app (α := fun i => HX.Obj C) (β := fun i x => Board (x_1 (ieval r_1 (ieval r_2
                                               (ieval r_3 i)))) x → Obj.El (zMat (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) → Obj.El (zMat (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) → HX.Obj.Aut x) (Plot.app (α := fun i => Obj)
                                               (β := fun i x => {X : HX.Obj C} → Board x X → Obj.El (zMat x) → Obj.El (zMat x) → HX.Obj.Aut X) (legal_mount J_4) (Plot.app (α := fun i => Obj.El ↑J_1) (β := fun i x => Obj) (Plot.asLegal
                                               (α := fun i => Obj) a_1 J_4) (Plot.app (α := fun i => Obj.El ↑J_2) (β := fun i x => Obj.El ↑J_1) (legal_ieval_const r_1 J_4) (Plot.app (α := fun i => Obj.El ↑J_3) (β := fun i x => Obj.El ↑J_2)
                                               (legal_ieval_const r_2 J_4) (Plot.app (α := fun i => Obj.El ↑J_4) (β := fun i x => Obj.El ↑J_3) (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (α := fun i => Obj.El ↑J)
                                               (β := fun i x => HX.Obj C) (Plot.asLegal (α := fun i => HX.Obj C) a J_4) (Plot.app (α := fun i => Obj.El ↑J_1) (β := fun i x => Obj.El ↑J) (legal_ieval_const r J_4) (Plot.app (α := fun i =>
                                               Obj.El ↑J_2) (β := fun i x => Obj.El ↑J_1) (legal_ieval_const r_1 J_4) (Plot.app (α := fun i => Obj.El ↑J_3) (β := fun i x => Obj.El ↑J_2) (legal_ieval_const r_2 J_4) (Plot.app (α := fun i =>
                                               Obj.El ↑J_4) (β := fun i x => Obj.El ↑J_3) (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (α := fun i => Obj.El ↑J_3) (β := fun i x_5 => Board (x_1 (ieval r_1 (ieval r_2 x_5))) (x
                                               (ieval r (ieval r_1 (ieval r_2 x_5))))) (Plot.asLegal (α := fun i => Board (x_1 (ieval r_1 (ieval r_2 i))) (x (ieval r (ieval r_1 (ieval r_2 i))))) a_3 J_4) (Plot.app (α := fun i =>
                                               Obj.El ↑J_4) (β := fun i x => Obj.El ↑J_3) (legal_ieval_const r_3 J_4) (plot_id J_4)))) (x := fun i => zRot (x_4 i)) (Transfer.Prog.plot_read
                                               ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 ≃ ρ.2)) × DecidableEq ρ.1.2) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ℤ) (fun ρ => of fun s t => ite (ρ.1.2 s = t) (h := ρ.2 (ρ.1.2 s) t) 1 0)
                                               (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 ≃ ρ.2)) (fun ρ => DecidableEq ρ.1.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 ≃ ρ.2)
                                               (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type) (legal_auto Transfer.Prog.empty J_4) (Plot.app (α := fun i => Obj.El ↑J_1) (β := fun i x => Obj) (Plot.asLegal (α := fun i => Obj) a_1 J_4)
                                               (Plot.app (α := fun i => Obj.El ↑J_2) (β := fun i x => Obj.El ↑J_1) (legal_ieval_const r_1 J_4) (Plot.app (α := fun i => Obj.El ↑J_3) (β := fun i x => Obj.El ↑J_2) (legal_ieval_const r_2 J_4)
                                               (Plot.app (α := fun i => Obj.El ↑J_4) (β := fun i x => Obj.El ↑J_3) (legal_ieval_const r_3 J_4) (plot_id J_4)))))) a_4) (Plot.app (α := fun i => HIdx (x_1 (ieval r_1 (ieval r_2
                                               (ieval r_3 i))))) (β := fun i x => Obj.El (DecEqObj (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))))) (Plot.app (α := fun i => Obj) (β := fun i x => [self : HIdx x] → Obj.El (DecEqObj x))
                                               (legal_idxDec J_4) (Plot.app (α := fun i => Obj.El ↑J_1) (β := fun i x => Obj) (Plot.asLegal (α := fun i => Obj) a_1 J_4) (Plot.app (α := fun i => Obj.El ↑J_2) (β := fun i x => Obj.El ↑J_1)
                                               (legal_ieval_const r_1 J_4) (Plot.app (α := fun i => Obj.El ↑J_3) (β := fun i x => Obj.El ↑J_2) (legal_ieval_const r_2 J_4) (Plot.app (α := fun i => Obj.El ↑J_4) (β := fun i x => Obj.El ↑J_3)
                                               (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (α := fun i => Obj.El ↑J_2) (β := fun i x => HIdx (x_1 (ieval r_1 x))) (Plot.asLegal (α := fun i => HIdx (x_1 (ieval r_1 i))) a_2 J_4)
                                               (Plot.app (α := fun i => Obj.El ↑J_3) (β := fun i x => Obj.El ↑J_2) (legal_ieval_const r_2 J_4) (Plot.app (α := fun i => Obj.El ↑J_4) (β := fun i x => Obj.El ↑J_3) (legal_ieval_const r_3 J_4)
                                               (plot_id J_4)))))))) (x := fun i => zRot (x_4 i)⁻¹) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 ≃ ρ.2)) × DecidableEq ρ.1.2) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ℤ) (fun ρ =>
  of fun s t => ite (ρ.1.2 s = t) (h := ρ.2 (ρ.1.2 s) t) 1 0) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 ≃ ρ.2)) (fun ρ => DecidableEq ρ.1.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 ≃ ρ.2)
  (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type) (legal_auto Transfer.Prog.empty J_4) (Plot.app (α := fun i => Obj.El ↑J_1) (β := fun i x => Obj) (Plot.asLegal (α := fun i => Obj) a_1 J_4) (Plot.app (α := fun i => Obj.El ↑J_2)
  (β := fun i x => Obj.El ↑J_1) (legal_ieval_const r_1 J_4) (Plot.app (α := fun i => Obj.El ↑J_3) (β := fun i x => Obj.El ↑J_2) (legal_ieval_const r_2 J_4) (Plot.app (α := fun i => Obj.El ↑J_4) (β := fun i x => Obj.El ↑J_3)
  (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.2 ≃ ρ.1.1.2) (fun ρ => Equiv.symm ρ.2) (Transfer.Prog.plot_push
  ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type) (legal_auto Transfer.Prog.empty J_4) (Plot.app
  (α := fun i => Obj.El ↑J_1) (β := fun i x => Obj) (Plot.asLegal (α := fun i => Obj) a_1 J_4) (Plot.app (α := fun i => Obj.El ↑J_2) (β := fun i x => Obj.El ↑J_1) (legal_ieval_const r_1 J_4) (Plot.app (α := fun i => Obj.El ↑J_3)
  (β := fun i x => Obj.El ↑J_2) (legal_ieval_const r_2 J_4) (Plot.app (α := fun i => Obj.El ↑J_4) (β := fun i x => Obj.El ↑J_3) (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (α := fun i => Obj.El ↑J_1) (β := fun i x => Obj)
  (Plot.asLegal (α := fun i => Obj) a_1 J_4) (Plot.app (α := fun i => Obj.El ↑J_2) (β := fun i x => Obj.El ↑J_1) (legal_ieval_const r_1 J_4) (Plot.app (α := fun i => Obj.El ↑J_3) (β := fun i x => Obj.El ↑J_2) (legal_ieval_const r_2 J_4)
  (Plot.app (α := fun i => Obj.El ↑J_4) (β := fun i x => Obj.El ↑J_3) (legal_ieval_const r_3 J_4) (plot_id J_4)))))) a_4))) (Plot.app (α := fun i => HIdx (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (β := fun i x => Obj.El (DecEqObj (x_1
  (ieval r_1 (ieval r_2 (ieval r_3 i)))))) (Plot.app (α := fun i => Obj) (β := fun i x => [self : HIdx x] → Obj.El (DecEqObj x)) (legal_idxDec J_4) (Plot.app (α := fun i => Obj.El ↑J_1) (β := fun i x => Obj) (Plot.asLegal (α := fun i =>
  Obj) a_1 J_4) (Plot.app (α := fun i => Obj.El ↑J_2) (β := fun i x => Obj.El ↑J_1) (legal_ieval_const r_1 J_4) (Plot.app (α := fun i => Obj.El ↑J_3) (β := fun i x => Obj.El ↑J_2) (legal_ieval_const r_2 J_4) (Plot.app (α := fun i =>
  Obj.El ↑J_4) (β := fun i x => Obj.El ↑J_3) (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (α := fun i => Obj.El ↑J_2) (β := fun i x => HIdx (x_1 (ieval r_1 x))) (Plot.asLegal (α := fun i => HIdx (x_1 (ieval r_1 i))) a_2 J_4)
  (Plot.app (α := fun i => Obj.El ↑J_3) (β := fun i x => Obj.El ↑J_2) (legal_ieval_const r_2 J_4) (Plot.app (α := fun i => Obj.El ↑J_4) (β := fun i x => Obj.El ↑J_3) (legal_ieval_const r_3 J_4) (plot_id J_4)))))))


namespace Covers

variable {b : Board S X} {ok} (h : b.Covers ok)
include h

lemma ok_mask (c : Swatch S) : ok (zMask c) := h.cheap (by rw [zHt_mask]; (set_option backward.isDefEq.respectTransparency false in
                                                                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                           have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                           let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                           have q6 := fun (q1 : @Not (@Grow (Obj.El (fixed ℝ)) _ _ 2 0 1)) => Tropic.Step.cmp_z _ (Tropic.Step.two q4) (Tropic.Step.zero q4) (Tropic.Step.one q4) q1 rfl
                                                                           exact Classical.byContradiction q6))

lemma ok_rot (σ : HPerm S) : ok (zRot σ) := h.cheap (by rw [zHt_rot]; (set_option backward.isDefEq.respectTransparency false in
                                                                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                       have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                       let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                       have q6 := fun (q1 : @Not (@Grow (Obj.El (fixed ℝ)) _ _ 2 0 1)) => Tropic.Step.cmp_z _ (Tropic.Step.two q4) (Tropic.Step.zero q4) (Tropic.Step.one q4) q1 rfl
                                                                       exact Classical.byContradiction q6))

lemma rot_hom (σ : HPerm S) :
    (b.rot σ).hom = b.seat (zRot σ) :=
  h.mount (h.ok_rot _) (h.ok_rot _) (zRot_mul_inv σ)
    (by simpa only [inv_inv] using zRot_mul_inv σ⁻¹)

lemma mask_false : b.mask (iconst S (std false)) = 0 := by
  unfold mask
  refine (congrArg _ ?_).trans h.zero
  (suffices q0 : ∀ {x10 : Type}, ∀ (capture : DecidableEq x10), @Eq (Matrix x10 x10 ℤ) (diagonal fun s => if (fun x => false) s = true then 1 else 0) 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q19 := iconst S (std false)
      let q25 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => DecidableEq ρ.2) (DecEqObj S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) idxDec
      have q32 := fun (q7 : ShelfModel.Stage) => have q30 := (fun (q8 : ShelfModel.Sample → Type) (q9 : Rep q7 S q8) => have q28 := (fun (q10 : Reidx q7) (q11 : (i : ShelfModel.Sample) → DecidableEq (q8 (q10.run i))) (q12 : Rep q10.stage
        (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q8 (q10.run i))) idxDec q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q8 (q10.run i))
        (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q9 q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _ (fun i => Bool) q13 (@Transfer.tr_std q10.stage Type Bool) :);
        have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q27 := (fun (q16 : Reidx q10.stage) (q17 : (i : ShelfModel.Sample) → q8 (q10.run (q16.run i)) → Bool) (q18 : Rep q16.stage q19 q17) =>
        have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q8 (q10.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q9 q10) q16) :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ (fun i => q11 (q16.run i)) q20 (Rep.reidx q12 q16) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Bool)
        (Swatch S) _ q19 _ q17 q21 q18 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q8 (q10.run (q16.run i))) q20 (Rep.reidx (Rep.reidx q9 q10) q16) :);
        have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q23 :); have q26 := (@Transfer.Prog.fits q16.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) × (ρ.1.2 → Bool)) (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.1.2 ℤ) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) × (ρ.1.2 → Bool)) => @diagonal ρ.1.1.2 ℤ ρ.1.2 _ (fun s => if ρ.2 s = true then 1 else 0)) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) (fun ρ => ρ.1.2 → Bool) (Swatch S) q25 q19) (zMat S) (fun i => ⟨⟨⟨PUnit.unit, q8 (q10.run (q16.run i))⟩, q11 (q16.run i)⟩, q17 i⟩) q22 q24 :);
        (Transfer.doneBase q16.stage _ q26 :) :); (Transfer.discharge _ _ (Swatch S) _ _ q15 q27 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType q7 _ _ _ _ (@Transfer.Prog.models_push q7 (PUnit.{1}) _ _ _ S _ q8
        (@Transfer.Prog.models_empty q7) q9)) q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 (Type 1) Type) q30 :)
      have q40 := @HMatrix.instZeroEl._proof_1 S S ℤ instMulZeroClassOfSemiring.toZero
      have q49 := fun (q1 : ShelfModel.Stage) => have q47 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q45 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → DecidableEq (q2 (q4.run i))) (q6 : Rep q4.stage
        (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q4.run i))) idxDec q5) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i))
        (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _ (fun i => Bool) q33 (@Transfer.tr_std q4.stage Type Bool) :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) (fixed Bool) _ (std false) _ (fun i => false) q34 (@Transfer.tr_std q4.stage Bool false) :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@iconst._proof_1 (fixed Bool) S
        (std false)) _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ q5 q33 q6 :); have q38 := (@Transfer.Prog.models_push q4.stage ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2)
        (fun ρ => ρ.1.2 → Bool) (Swatch S) q25 q19 (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) (fun i x => false) q37 q36 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q32) _ q38 :);
        have q41 := (Transfer.Prog.rep_read _ _ _ _ _ q40 _ (@Transfer.Prog.models_push _ _ _ _ _ S _ _ q33 (Rep.reidx q3 q4)) :); have q43 := (fun (q42 : ShelfModel.Sample) => @q0 (q2 (q4.run q42)) (q5 q42) :);
        have q44 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (zMask q19) _ _ _ q39 q41) q43 :); (Transfer.doneBase q4.stage _ q44 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q47 :)
      exact Transfer.doneClose _ _ q49); rename_i qc0; clear S qc0 b ok h mask_false; intro S capture); simp

lemma mask_true : b.mask (iconst S (std true)) = 1 := by
  unfold mask
  refine (congrArg _ ?_).trans h.one
  (suffices q0 : ∀ {x10 : Type}, ∀ (capture : DecidableEq x10), @Eq (Matrix x10 x10 ℤ) (diagonal fun s => if (fun x => true) s = true then 1 else 0) 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q19 := iconst S (std true)
      let q25 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => DecidableEq ρ.2) (DecEqObj S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) idxDec
      have q32 := fun (q7 : ShelfModel.Stage) => have q30 := (fun (q8 : ShelfModel.Sample → Type) (q9 : Rep q7 S q8) => have q28 := (fun (q10 : Reidx q7) (q11 : (i : ShelfModel.Sample) → DecidableEq (q8 (q10.run i))) (q12 : Rep q10.stage
        (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q8 (q10.run i))) idxDec q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q8 (q10.run i))
        (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q9 q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _ (fun i => Bool) q13 (@Transfer.tr_std q10.stage Type Bool) :);
        have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q27 := (fun (q16 : Reidx q10.stage) (q17 : (i : ShelfModel.Sample) → q8 (q10.run (q16.run i)) → Bool) (q18 : Rep q16.stage q19 q17) =>
        have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q8 (q10.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q9 q10) q16) :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ (fun i => q11 (q16.run i)) q20 (Rep.reidx q12 q16) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Bool)
        (Swatch S) _ q19 _ q17 q21 q18 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q8 (q10.run (q16.run i))) q20 (Rep.reidx (Rep.reidx q9 q10) q16) :);
        have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q23 :); have q26 := (@Transfer.Prog.fits q16.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) × (ρ.1.2 → Bool)) (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.1.2 ℤ) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) × (ρ.1.2 → Bool)) => @diagonal ρ.1.1.2 ℤ ρ.1.2 _ (fun s => if ρ.2 s = true then 1 else 0)) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) (fun ρ => ρ.1.2 → Bool) (Swatch S) q25 q19) (zMat S) (fun i => ⟨⟨⟨PUnit.unit, q8 (q10.run (q16.run i))⟩, q11 (q16.run i)⟩, q17 i⟩) q22 q24 :);
        (Transfer.doneBase q16.stage _ q26 :) :); (Transfer.discharge _ _ (Swatch S) _ _ q15 q27 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType q7 _ _ _ _ (@Transfer.Prog.models_push q7 (PUnit.{1}) _ _ _ S _ q8
        (@Transfer.Prog.models_empty q7) q9)) q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 (Type 1) Type) q30 :)
      have q40 := @HMatrix.instOneElOfZero._proof_1 S ℤ qi1 instMulZeroClassOfSemiring.toZero Int.instRing.toAddGroupWithOne.toOne
      have q49 := fun (q1 : ShelfModel.Stage) => have q47 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q45 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → DecidableEq (q2 (q4.run i))) (q6 : Rep q4.stage
        (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q4.run i))) idxDec q5) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i))
        (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _ (fun i => Bool) q33 (@Transfer.tr_std q4.stage Type Bool) :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) (fixed Bool) _ (std true) _ (fun i => true) q34 (@Transfer.tr_std q4.stage Bool true) :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@iconst._proof_1 (fixed Bool) S
        (std true)) _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ q5 q33 q6 :); have q38 := (@Transfer.Prog.models_push q4.stage ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2)
        (fun ρ => ρ.1.2 → Bool) (Swatch S) q25 q19 (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) (fun i x => true) q37 q36 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q32) _ q38 :);
        have q41 := (Transfer.tr_eq _ _ (zMask q19) _ _ _ q39 (Transfer.Prog.rep_read _ _ _ _ _ q40 _ q37) :); have q43 := (fun (q42 : ShelfModel.Sample) => @q0 (q2 (q4.run q42)) (q5 q42) :); (Transfer.doneBase q4.stage _
        (Transfer.finish _ _ q41 q43) :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q45 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q47 :)
      exact Transfer.doneClose _ _ q49); rename_i qc0; clear S qc0 b ok h mask_true; intro S capture); rfl

lemma mask_add_toggle (c : Swatch S) :
    b.mask c + b.mask (toggle c) = 1 := by
  unfold mask
  rw [← h.add (h.ok_mask _) (h.ok_mask _), ← h.one]
  congr 1
  (suffices q0 : ∀ {S : Type} (capture : DecidableEq S) (c : S → Bool), HAdd.hAdd (α := Matrix S S ℤ) (diagonal fun (s : S) => if c s = true then OfNat.ofNat (nat_lit 1) else OfNat.ofNat (nat_lit 0)) (diagonal fun (s : S) => if (fun
     (s : S) => !c s) s = true then OfNat.ofNat (nat_lit 1) else OfNat.ofNat (nat_lit 0)) = OfNat.ofNat (nat_lit 1) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := GermKit.U.standard Type
      let q8 := DecEqObj S
      let q15 := Swatch S
      have q16 := @HMatrix.instAddEl._proof_1 S S ℤ Int.instAdd (zMask c) (zMask (toggle c))
      let q34 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S
      let q35 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => DecidableEq ρ.2) q8 q34 idxDec
      have q42 := fun (q17 : ShelfModel.Stage) => have q40 := (fun (q18 : ShelfModel.Sample → Type) (q19 : Rep q17 S q18) => have q38 := (fun (q20 : Reidx q17) (q21 : (i : ShelfModel.Sample) → DecidableEq (q18 (q20.run i)))
        (q22 : Rep q20.stage (I := q8) (α := fun (i : ShelfModel.Sample) => DecidableEq (q18 (q20.run i))) idxDec q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q18 (q20.run i))
        (@Transfer.Prog.models_empty q20.stage) (Rep.reidx q19 q20) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Bool) _ (fun i => Bool) q23 (@Transfer.tr_std q20.stage Type Bool) :);
        have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :); have q37 := (fun (q26 : Reidx q20.stage) (q27 : (i : ShelfModel.Sample) → q18 (q20.run (q26.run i)) → Bool) (q28 : Rep q26.stage c q27) =>
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q18 (q20.run (q26.run i))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx q19 q20) q26) :); have q30 := (Transfer.Prog.models_push _
        (fun ρ => DecidableEq ρ.2) q8 _ idxDec _ (fun i => q21 (q26.run i)) q29 (Rep.reidx q22 q26) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Bool) q15 _ c _ q27 q30 q28 :); have q32 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ S _ (fun i => q18 (q20.run (q26.run i))) q29 (Rep.reidx (Rep.reidx q19 q20) q26) :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q32 :); have q36 := (@Transfer.Prog.fits q26.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) × (ρ.1.2 → Bool)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ℤ) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) × (ρ.1.2 → Bool)) => @diagonal ρ.1.1.2 ℤ ρ.1.2 _ (fun s =>
        if ρ.2 s = true then 1 else 0)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) (fun ρ => ρ.1.2 → Bool) q15 q35 c) (zMat S) (fun i => ⟨⟨⟨PUnit.unit, q18 (q20.run (q26.run i))⟩, q21
        (q26.run i)⟩, q27 i⟩) q31 q33 :); (Transfer.doneBase q26.stage _ q36 :) :); (Transfer.discharge _ _ q15 _ _ q25 q37 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q17 _ _ _ _ (@Transfer.Prog.models_push q17
        (PUnit.{1}) _ q4 _ S _ q18 (@Transfer.Prog.models_empty q17) q19)) q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 (Type 1) Type) q40 :)
      let q48 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 q34 S
      have q74 := fun (q50 : ShelfModel.Stage) => have q72 := (fun (q51 : ShelfModel.Sample → Type) (q52 : Rep q50 S q51) => have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q51 (@Transfer.Prog.models_empty q50) q52 :);
        have q54 := (Transfer.Prog.rep_readType _ (fun ρ => DecidableEq ρ.2) _ _ q53 :); have q71 := (fun (q55 : Reidx q50) (q56 : (i : ShelfModel.Sample) → DecidableEq (q51 (q55.run i))) (q57 : Rep q55.stage (I := q8) (α := fun
        (i : ShelfModel.Sample) => DecidableEq (q51 (q55.run i))) idxDec q56) => have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q51 (q55.run i)) (@Transfer.Prog.models_empty q55.stage) (Rep.reidx q52 q55) :);
        have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Bool) _ (fun i => Bool) q58 (@Transfer.tr_std q55.stage Type Bool) :); have q60 := (@Transfer.Prog.rep_readType q55.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
        (fun ρ => ρ.1.2 → ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 q34 (fixed Bool)) (fun i => ⟨⟨PUnit.unit, q51 (q55.run i)⟩, Bool⟩) q59 :); have q70 := (fun (q61 : Reidx q55.stage)
        (q62 : (i : ShelfModel.Sample) → q51 (q55.run (q61.run i)) → Bool) (q63 : Rep q61.stage (toggle c) q62) => have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q51 (q55.run (q61.run i)))
        (@Transfer.Prog.models_empty q61.stage) (Rep.reidx (Rep.reidx q52 q55) q61) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) q8 _ idxDec _ (fun i => q56 (q61.run i)) q64 (Rep.reidx q57 q61) :);
        have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Bool) q15 _ (toggle c) _ q62 q65 q63 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q51 (q55.run (q61.run i))) q64 (Rep.reidx
        (Rep.reidx q52 q55) q61) :); have q68 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q67 :); have q69 := (@Transfer.Prog.fits q61.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) × (ρ.1.2 → Bool))
        (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ℤ) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) × (ρ.1.2 → Bool)) => @diagonal ρ.1.1.2 ℤ ρ.1.2 _ (fun s => if ρ.2 s = true then 1 else 0)) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) (fun ρ => ρ.1.2 → Bool) q15 q35 (toggle c)) (zMat S) (fun i => ⟨⟨⟨PUnit.unit, q51 (q55.run (q61.run i))⟩, q56 (q61.run i)⟩, q62 i⟩) q66 q68 :);
        (Transfer.doneBase q61.stage _ q69 :) :); (Transfer.discharge _ _ q15 _ _ q60 q70 :) :); (Transfer.discharge _ _ q8 _ _ q54 q71 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q50 (Type 1) Type) q72 :)
      have q92 := fun (q75 : ShelfModel.Stage) => have q90 := (fun (q76 : ShelfModel.Sample → Type) (q77 : Rep q75 S q76) => have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q76 (@Transfer.Prog.models_empty q75) q77 :);
        have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Bool) _ (fun i => Bool) q78 (@Transfer.tr_std q75 Type Bool) :); have q80 := (@Transfer.Prog.rep_readType q75 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
        ρ.1.2 → ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 q34 (fixed Bool)) (fun i => ⟨⟨PUnit.unit, q76 i⟩, Bool⟩) q79 :); have q89 := (fun (q81 : Reidx q75) (q82 : (i : ShelfModel.Sample) → q76
        (q81.run i) → Bool) (q83 : Rep q81.stage c q82) => have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q76 (q81.run i)) (@Transfer.Prog.models_empty q81.stage) (Rep.reidx q77 q81) :);
        have q85 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Bool) q15 _ c _ q82 q84 q83 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Bool) _ (fun i => Bool) q84 (@Transfer.tr_std q81.stage Type Bool) :);
        have q87 := (@Transfer.Prog.rep_readType q81.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 q34 (fixed Bool)) (fun i => ⟨⟨PUnit.unit, q76
        (q81.run i)⟩, Bool⟩) q86 :); have q88 := (@Transfer.Prog.fits q81.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Bool)) (fun ρ => ρ.1.2 → Bool) (fun ρ s => !ρ.2 s) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        ρ.2 → Bool) q15 q34 c) q15 (fun i => ⟨⟨PUnit.unit, q76 (q81.run i)⟩, q82 i⟩) q85 q87 :); (Transfer.doneBase q81.stage _ q88 :) :); (Transfer.discharge _ _ q15 _ _ q80 q89 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q75 (Type 1) Type) q90 :)
      have q97 := @HMatrix.instOneElOfZero._proof_1 S ℤ qi1 instMulZeroClassOfSemiring.toZero Int.instRing.toAddGroupWithOne.toOne
      have q108 := fun (q1 : ShelfModel.Stage) => have q106 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q104 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → DecidableEq (q2 (q5.run i))) (q7 : Rep q5.stage
        (I := q8) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q5.run i))) idxDec q6) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage)
        (Rep.reidx q3 q5) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Bool) _ (fun i => Bool) q9 (@Transfer.tr_std q5.stage Type Bool) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q10 :); have q103 := (fun (q12 : Reidx q5.stage) (q13 : (i : ShelfModel.Sample) → q2 (q5.run (q12.run i)) → Bool) (q14 : Rep q12.stage c q13) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _
        (fun i => q2 (q5.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q5) q12) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) q8 _ idxDec _ (fun i => q6 (q12.run i)) q43
        (Rep.reidx q7 q12) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Bool) q15 _ c _ q13 q44 q14 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q42) _ q45 :);
        have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q12.run i))) q43 (Rep.reidx (Rep.reidx q3 q5) q12) :); have q49 := (@Transfer.Prog.models_push q12.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
        (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) (HMatrix S S ℤ) q48 (zMask c) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q12.run i))⟩, q2 (q5.run (q12.run i))⟩) (fun i => diagonal fun s => if q13 i s = true then 1 else 0) q47 q46 :);
        have q93 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q92) _ (@Transfer.Prog.models_push _ _ _ q15 q34 c _ q13 q43 q14) :); have q94 := (@Transfer.Prog.models_push q12.stage
        ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) (fun ρ => ρ.1.2 → Bool) q15 q35 (toggle c) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q12.run i))⟩, q6 (q12.run i)⟩) (fun i s => !q13 i s) q44 q93 :);
        have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q74) _ q94 :); have q96 := (@Transfer.Prog.models_push q12.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 ℤ) (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.2 ℤ) (HMatrix S S ℤ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) (HMatrix S S ℤ) q48 (zMask c)) (zMask (toggle c)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q12.run i))⟩, q2
        (q5.run (q12.run i))⟩, diagonal fun s => if q13 i s = true then 1 else 0⟩) (fun i => diagonal fun s => if (!q13 i s) = true then 1 else 0) q49 q95 :); have q98 := (Transfer.tr_eq _ _ _ _ _ _
        (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q96) (Transfer.Prog.rep_read _ _ _ _ _ q97 _ q44) :); have q101 := (fun (q99 : ShelfModel.Sample) => @q0 (q2 (q5.run (q12.run q99))) (q6 (q12.run q99)) (q13 q99) :);
        (Transfer.doneBase q12.stage _ (Transfer.finish _ _ q98 q101) :) :); (Transfer.discharge _ _ q15 _ _ q11 q103 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q104 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q106 :)
      exact Transfer.doneClose _ _ q108); rename_i qc0; clear S qc0 b ok h mask_add_toggle c; intro S capture c)
  ext i j; simp only [Matrix.add_apply,diagonal_apply,one_apply]
  by_cases e : c i = true <;> simp [e]

lemma mask_idem (c : Swatch S) : b.mask c * b.mask c = b.mask c := by
  unfold mask
  rw [← h.mul (h.ok_mask _) (h.ok_mask _)]
  congr 1; (suffices q0 : ∀ {x11 : Type}, ∀ (capture : Fintype x11), ∀ (x13 : DecidableEq x11), ∀ (x14 : x11 → Bool), @Eq (Matrix x11 x11 ℤ) (@HMul.hMul (Matrix x11 x11 ℤ) (Matrix x11 x11 ℤ) (Matrix x11 x11 ℤ)
              (@instHMulOfFintypeOfMulOfAddCommMonoid x11 x11 x11 ℤ _ instDistribOfSemiring.toMul Int.instSemiring.toAddCommMonoid) (diagonal fun s => if x14 s = true then 1 else 0) (diagonal fun s => if x14 s = true then 1 else 0))
              (diagonal fun s => if x14 s = true then 1 else 0) from (by
               set_option backward.isDefEq.respectTransparency false in
               rename_i qi1
               let q4 := GermKit.U.standard Type
               have q17 := @HMatrix.mul._proof_1 S S S ℤ Int.instSemiring qi1 (zMask c) (zMask c)
               have q45 := fun (q22 : ShelfModel.Stage) => have q43 := (fun (q23 : ShelfModel.Sample → Type) (q24 : Rep q22 S q23) => have q41 := (fun (q25 : Reidx q22) (q26 : (i : ShelfModel.Sample) → DecidableEq (q23 (q25.run i)))
                 (q27 : Rep q25.stage (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q23 (q25.run i))) idxDec q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q23 (q25.run i))
                 (@Transfer.Prog.models_empty q25.stage) (Rep.reidx q24 q25) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Bool) _ (fun i => Bool) q28 (@Transfer.tr_std q25.stage Type Bool) :);
                 have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q29 :); have q40 := (fun (q31 : Reidx q25.stage) (q32 : (i : ShelfModel.Sample) → q23 (q25.run (q31.run i)) → Bool) (q33 : Rep q31.stage c q32) =>
                 have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q23 (q25.run (q31.run i))) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx q24 q25) q31) :); have q35 := (Transfer.Prog.models_push _
                 (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ (fun i => q26 (q31.run i)) q34 (Rep.reidx q27 q31) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Bool) (Swatch S) _ c _ q32 q35 q33 :);
                 have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q23 (q25.run (q31.run i))) q34 (Rep.reidx (Rep.reidx q24 q25) q31) :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ =>
                 Matrix ρ.1.2 ρ.2 ℤ) _ _ q37 :); have q39 := (@Transfer.Prog.fits q31.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) × (ρ.1.2 → Bool)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ℤ) (fun
                 (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) × (ρ.1.2 → Bool)) => @diagonal ρ.1.1.2 ℤ ρ.1.2 _ (fun s => if ρ.2 s = true then 1 else 0)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2)
                 (fun ρ => ρ.1.2 → Bool) (Swatch S) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => DecidableEq ρ.2) (DecEqObj S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) idxDec) c) (zMat S) (fun i =>
                 ⟨⟨⟨PUnit.unit, q23 (q25.run (q31.run i))⟩, q26 (q31.run i)⟩, q32 i⟩) q36 q38 :); (Transfer.doneBase q31.stage _ q39 :) :); (Transfer.discharge _ _ (Swatch S) _ _ q30 q40 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _
                 (@Transfer.Prog.rep_readType q22 _ _ _ _ (@Transfer.Prog.models_push q22 (PUnit.{1}) _ q4 _ S _ q23 (@Transfer.Prog.models_empty q22) q24)) q41 :) :);
                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 (Type 1) Type) q43 :)
               let q47 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push
                 ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) S) S) idxFin
               have q62 := fun (q1 : ShelfModel.Stage) => have q60 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q58 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Fintype (q2 (q5.run i))) (q7 : Rep q5.stage
                 (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q5.run i))) idxFin q6) => have q56 := (fun (q8 : Reidx q5.stage) (q9 : (i : ShelfModel.Sample) → DecidableEq (q2 (q5.run (q8.run i)))) (q10 : Rep q8.stage
                 (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q5.run (q8.run i)))) idxDec q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q8.run i)))
                 (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q5) q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Bool) _ (fun i => Bool) q11 (@Transfer.tr_std q8.stage Type Bool) :);
                 have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q55 := (fun (q14 : Reidx q8.stage) (q15 : (i : ShelfModel.Sample) → q2 (q5.run (q8.run (q14.run i))) → Bool) (q16 : Rep q14.stage c q15) =>
                 have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q8.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q14) :);
                 have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q8.run (q14.run i)))) q18 (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ =>
                 Type) q4 _ S _ (fun i => q2 (q5.run (q8.run (q14.run i)))) q19 (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q14) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj S) _ idxFin _ (fun i => q6
                 (q8.run (q14.run i))) q20 (Rep.reidx (Rep.reidx q7 q8) q14) :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q45) _ (@Transfer.Prog.models_push _ _ _ _ _ c _ q15
                 (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q18 (@Rep.reidx _ _ _ _ q9 q10 q14)) q16) :); have q48 := (@Transfer.Prog.models_push q14.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ =>
                 Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) (HMatrix S S ℤ) q47 (zMask c) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q8.run (q14.run i)))⟩, q2 (q5.run (q8.run (q14.run i)))⟩, q2 (q5.run (q8.run (q14.run i)))⟩, q6 (q8.run (q14.run i))⟩)
                 (fun i => diagonal fun s => if q15 i s = true then 1 else 0) q21 q46 :); have q49 := (@Transfer.Prog.models_push q14.stage
                 ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) (HMatrix S S ℤ) (Transfer.Prog.push
                 ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) (HMatrix S S ℤ) q47 (zMask c)) (zMask c) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q8.run (q14.run i)))⟩, q2
                 (q5.run (q8.run (q14.run i)))⟩, q2 (q5.run (q8.run (q14.run i)))⟩, q6 (q8.run (q14.run i))⟩, diagonal fun s => if q15 i s = true then 1 else 0⟩) (fun i => diagonal fun s => if q15 i s = true then 1 else 0) q48 q46 :);
                 have q50 := (Transfer.tr_eq _ _ (zMask c * zMask c) (zMask c) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q49) q46 :); have q53 := (fun (q51 : ShelfModel.Sample) => @q0 (q2 (q5.run (q8.run (q14.run q51)))) (q6 (q8.run
                 (q14.run q51))) (q9 (q14.run q51)) (q15 q51) :); (Transfer.doneBase q14.stage _ (Transfer.finish _ _ q50 q53) :) :); (Transfer.discharge _ _ (Swatch S) _ _ q13 q55 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _
                 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ S q2 q3 q5))) q56 :) :); (Transfer.discharge _ _ (FintObj S) _ _
                 (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q60 :)
               exact Transfer.doneClose _ _ q62); rename_i qc0; clear S qc0 b ok h mask_idem c; intro S capture capture c)
  simp


lemma mask_toggle (c : Swatch S) :
    b.mask c * b.mask (toggle c) = 0 := by
  apply add_left_cancel (a := b.mask c * b.mask c)
  rw [← mul_add, h.mask_add_toggle,mul_one,add_zero,h.mask_idem]

lemma toggle_mask (c : Swatch S) :
    b.mask (toggle c) * b.mask c = 0 := by
  simpa only [toggle_toggle] using h.mask_toggle (toggle c)

lemma slide_mask {P : zMat S} (hp : ok P)
    {c d : Swatch S} (hf : Fits P c d) :
    b.seat P * b.mask c = b.mask d * b.seat P := by
  unfold mask
  rw [← h.mul hp (h.ok_mask _), ← h.mul (h.ok_mask _) hp]
  congr 1
  (suffices q0 : ∀ {x15 : Type}, ∀ {x16 : Matrix x15 x15 ℤ}, ∀ {x17 : x15 → Bool}, ∀ {x18 : x15 → Bool}, (∀ (i : x15), ∀ (j : x15), (@Not (@Eq ℤ (x16 i j) (@OfNat.ofNat ℤ
     (nat_lit 0) Zero.toOfNat0))) → x17 j = x18 i) → ∀ (capture : Fintype x15), ∀ (x21 : DecidableEq x15), @Eq (Matrix x15 x15 ℤ) (@HMul.hMul (Matrix x15 x15 ℤ) (Matrix x15 x15 ℤ) (Matrix x15 x15 ℤ)
     (@instHMulOfFintypeOfMulOfAddCommMonoid x15 x15 x15 ℤ _ instDistribOfSemiring.toMul Int.instSemiring.toAddCommMonoid) x16 (diagonal fun s => if x17 s = true then 1 else 0)) (@HMul.hMul (Matrix x15 x15 ℤ) (Matrix x15 x15 ℤ)
     (Matrix x15 x15 ℤ) (@instHMulOfFintypeOfMulOfAddCommMonoid x15 x15 x15 ℤ _ instDistribOfSemiring.toMul Int.instSemiring.toAddCommMonoid) (diagonal fun s => if x18 s = true then 1 else 0) x16) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := GermKit.U.standard Type
      let q12 := fixed Bool
      let q18 := Swatch S
      let q37 := HMatrix S S ℤ
      let q67 := DecEqObj S
      have q68 := @HMatrix.mul._proof_1 S S S ℤ Int.instSemiring qi1 P (zMask c)
      let q92 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => DecidableEq ρ.2) q67 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) idxDec
      have q99 := fun (q75 : ShelfModel.Stage) => have q97 := (fun (q76 : ShelfModel.Sample → Type) (q77 : Rep q75 S q76) => have q95 := (fun (q78 : Reidx q75) (q79 : (i : ShelfModel.Sample) → DecidableEq (q76 (q78.run i)))
        (q80 : Rep q78.stage (I := q67) (α := fun (i : ShelfModel.Sample) => DecidableEq (q76 (q78.run i))) idxDec q79) => have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q76 (q78.run i))
        (@Transfer.Prog.models_empty q78.stage) (Rep.reidx q77 q78) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => Bool) q81 (@Transfer.tr_std q78.stage Type Bool) :);
        have q83 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q82 :); have q94 := (fun (q84 : Reidx q78.stage) (q85 : (i : ShelfModel.Sample) → q76 (q78.run (q84.run i)) → Bool) (q86 : Rep q84.stage c q85) =>
        have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q76 (q78.run (q84.run i))) (@Transfer.Prog.models_empty q84.stage) (Rep.reidx (Rep.reidx q77 q78) q84) :); have q88 := (Transfer.Prog.models_push _
        (fun ρ => DecidableEq ρ.2) q67 _ idxDec _ (fun i => q79 (q84.run i)) q87 (Rep.reidx q80 q84) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Bool) q18 _ c _ q85 q88 q86 :); have q90 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ S _ (fun i => q76 (q78.run (q84.run i))) q87 (Rep.reidx (Rep.reidx q77 q78) q84) :); have q91 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q90 :); have q93 := (@Transfer.Prog.fits q84.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) × (ρ.1.2 → Bool)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ℤ) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) × (ρ.1.2 → Bool)) => @diagonal ρ.1.1.2 ℤ ρ.1.2 _ (fun s =>
        if ρ.2 s = true then 1 else 0)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) (fun ρ => ρ.1.2 → Bool) q18 q92 c) (zMat S) (fun i => ⟨⟨⟨PUnit.unit, q76 (q78.run (q84.run i))⟩, q79
        (q84.run i)⟩, q85 i⟩) q89 q91 :); (Transfer.doneBase q84.stage _ q93 :) :); (Transfer.discharge _ _ q18 _ _ q83 q94 :) :); (Transfer.discharge _ _ q67 _ _ (@Transfer.Prog.rep_readType q75 _ _ _ _ (@Transfer.Prog.models_push q75
        (PUnit.{1}) _ q4 _ S _ q76 (@Transfer.Prog.models_empty q75) q77)) q95 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q75 (Type 1) Type) q97 :)
      let q104 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) S) S) idxFin
      have q106 := @HMatrix.mul._proof_1 S S S ℤ Int.instSemiring qi1 (zMask d) P
      have q130 := fun (q107 : ShelfModel.Stage) => have q128 := (fun (q108 : ShelfModel.Sample → Type) (q109 : Rep q107 S q108) => have q126 := (fun (q110 : Reidx q107) (q111 : (i : ShelfModel.Sample) → DecidableEq (q108 (q110.run i)))
        (q112 : Rep q110.stage (I := q67) (α := fun (i : ShelfModel.Sample) => DecidableEq (q108 (q110.run i))) idxDec q111) => have q113 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q108 (q110.run i))
        (@Transfer.Prog.models_empty q110.stage) (Rep.reidx q109 q110) :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => Bool) q113 (@Transfer.tr_std q110.stage Type Bool) :);
        have q115 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q114 :); have q125 := (fun (q116 : Reidx q110.stage) (q117 : (i : ShelfModel.Sample) → q108 (q110.run (q116.run i)) → Bool) (q118 : Rep q116.stage d q117) =>
        have q119 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q108 (q110.run (q116.run i))) (@Transfer.Prog.models_empty q116.stage) (Rep.reidx (Rep.reidx q109 q110) q116) :); have q120 := (Transfer.Prog.models_push _
        (fun ρ => DecidableEq ρ.2) q67 _ idxDec _ (fun i => q111 (q116.run i)) q119 (Rep.reidx q112 q116) :); have q121 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Bool) q18 _ d _ q117 q120 q118 :);
        have q122 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q108 (q110.run (q116.run i))) q119 (Rep.reidx (Rep.reidx q109 q110) q116) :); have q123 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.2 ρ.2 ℤ) _ _ q122 :); have q124 := (@Transfer.Prog.fits q116.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) × (ρ.1.2 → Bool)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ℤ) (fun
        (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) × (ρ.1.2 → Bool)) => @diagonal ρ.1.1.2 ℤ ρ.1.2 _ (fun s => if ρ.2 s = true then 1 else 0)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) (fun ρ =>
        ρ.1.2 → Bool) q18 q92 d) (zMat S) (fun i => ⟨⟨⟨PUnit.unit, q108 (q110.run (q116.run i))⟩, q111 (q116.run i)⟩, q117 i⟩) q121 q123 :); (Transfer.doneBase q116.stage _ q124 :) :); (Transfer.discharge _ _ q18 _ _ q115 q125 :) :);
        (Transfer.discharge _ _ q67 _ _ (@Transfer.Prog.rep_readType q107 _ _ _ _ (@Transfer.Prog.models_push q107 (PUnit.{1}) _ q4 _ S _ q108 (@Transfer.Prog.models_empty q107) q109)) q126 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q107 (Type 1) Type) q128 :)
      have q149 := fun (q1 : ShelfModel.Stage) => have q147 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 q5 q3 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q6 :); have q146 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Matrix
        (q2 (q8.run i)) (q2 (q8.run i)) ℤ) (q10 : Rep q8.stage P q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :);
        have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => Bool) q11 (@Transfer.tr_std q8.stage Type Bool) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q145 := (fun
        (q15 : Reidx q8.stage) (q16 : (i : ShelfModel.Sample) → q2 (q8.run (q15.run i)) → Bool) (q17 : Rep q15.stage c q16) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q15.run i)))
        (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q8) q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => Bool) q19 (@Transfer.tr_std q15.stage Type Bool) :);
        have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q144 := (fun (q22 : Reidx q15.stage) (q23 : (i : ShelfModel.Sample) → q2 (q8.run (q15.run (q22.run i))) → Bool) (q24 : Rep q22.stage d q23) =>
        have q55 := (fun (q25 : Obj.El S) (q26 : Reidx q22.stage) (q27 : (i : ShelfModel.Sample) → q2 (q8.run (q15.run (q22.run (q26.run i))))) (q28 : Rep q26.stage q25 q27) => have q29 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q8) q15) q22) q26 :); have q53 := (fun (q30 : Obj.El S) (q31 : Reidx q26.stage) (q32 : (i : ShelfModel.Sample) → q2 (q8.run (q15.run (q22.run (q26.run (q31.run i)))))) (q33 : Rep q31.stage q30 q32) =>
        have q34 := (Rep.reidx (@Rep.reidx _ _ _ P _ (@Rep.reidx _ _ _ P _ (@Rep.reidx _ _ _ P q9 q10 q15) q22) q26) q31 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q15.run (q22.run (q26.run
        (q31.run i)))))) (@Transfer.Prog.models_empty q31.stage) (@Rep.reidx _ q4 _ S _ q29 q31) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q15.run (q22.run (q26.run (q31.run i)))))) q35
        (Rep.reidx q29 q31) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) q37 _ P _ (fun i => q9 (q15.run (q22.run (q26.run (q31.run i))))) q36 q34 :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) S _ q25 _ (fun i => q27 (q31.run i)) q38 (@Rep.reidx _ S _ q25 q27 q28 q31) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q30 _ q32 q39 q33 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _
        (@HMatrix.entry._proof_1 S S ℤ P q25 q30) _ q40 :); have q42 := (Transfer.tr_eq _ _ (HMatrix.entry P q25 q30) _ _ _ q41 (@Transfer.tr_std q31.stage ℤ 0) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _
        (fun i => Bool) q35 (@Transfer.tr_std q31.stage Type Bool) :); have q44 := (Rep.reidx (@Rep.reidx _ q18 _ c _ (@Rep.reidx _ q18 _ c q16 q17 q22) q26) q31 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
        (Arr S q12) _ c _ (fun i => q16 (q22.run (q26.run (q31.run i)))) q43 q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q30 _ q32 q45 q33 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 S q12 c q30) _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr S q12) _ d _ (fun i => q23 (q26.run (q31.run i))) q43 (@Rep.reidx _ q18 _ d _ (@Rep.reidx _ q18 _ d q23 q24 q26) q31) :);
        have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q25 _ (fun i => q27 (q31.run i)) q48 (Rep.reidx q28 q31) :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S q12 d q25) _ q49 :);
        have q51 := (Transfer.tr_eq _ _ (ieval c q30) (ieval d q25) _ _ q47 q50 :); (Transfer.tr_arrow _ _ _ _ (Transfer.tr_not _ _ q42) q51 :) :); (Transfer.tr_all _ _ (fun j => HMatrix.entry P q25 j ≠ 0 → ieval c j = ieval d q25)
        (fun i j => ¬q9 (q15.run (q22.run (q26.run i))) (q27 i) j = 0 → q16 (q22.run (q26.run i)) j = q23 (q26.run i) (q27 i)) q29 q53 :) :); have q56 := (Transfer.tr_all _ _ (fun i =>
        ∀ (j : Obj.El S), HMatrix.entry P i j ≠ 0 → ieval c j = ieval d i) (fun i i_1 => ∀ (j : q2 (q8.run (q15.run (q22.run i)))), ¬q9 (q15.run (q22.run i)) i_1 j = 0 → q16 (q22.run i) j = q23 i i_1) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q8) q15) q22) q55 :); have q143 := (fun (q57 : Reidx q22.stage) (q58 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q8.run (q15.run (q22.run (q57.run i))))), ¬q9 (q15.run (q22.run (q57.run i))) i_1 j = 0 → q16 (q22.run
        (q57.run i)) j = q23 (q57.run i) i_1) => have q141 := (fun (q59 : Reidx q57.stage) (q60 : (i : ShelfModel.Sample) → Fintype (q2 (q8.run (q15.run (q22.run (q57.run (q59.run i))))))) (q61 : Rep q59.stage (I := FintObj S) (α := fun
        (i : ShelfModel.Sample) => Fintype (q2 (q8.run (q15.run (q22.run (q57.run (q59.run i))))))) idxFin q60) => have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q15.run (q22.run (q57.run
        (q59.run i)))))) (@Transfer.Prog.models_empty q59.stage) (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q15) q22) q57) q59) :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ =>
        DecidableEq ρ.2) _ _ q62 :); have q73 := (Rep.reidx (@Rep.reidx _ _ _ P _ (@Rep.reidx _ _ _ P _ (@Rep.reidx _ _ _ P q9 q10 q15) q22) q57) q59 :); have q140 := (fun (q64 : Reidx q59.stage) (q65 : (i : ShelfModel.Sample) → DecidableEq
        (q2 (q8.run (q15.run (q22.run (q57.run (q59.run (q64.run i)))))))) (q66 : Rep q64.stage (I := q67) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q8.run (q15.run (q22.run (q57.run (q59.run (q64.run i)))))))) idxDec q65) =>
        have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q15.run (q22.run (q57.run (q59.run (q64.run i))))))) (@Transfer.Prog.models_empty q64.stage) (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _
        (@Rep.reidx _ q4 _ S _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q15) q22) q57) q59) q64) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q15.run (q22.run (q57.run (q59.run
        (q64.run i))))))) q69 (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q15) q22) q57) q59) q64) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _
        (fun i => q2 (q8.run (q15.run (q22.run (q57.run (q59.run (q64.run i))))))) q70 (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q15) q22) q57) q59) q64) :);
        have q72 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj S) _ idxFin _ (fun i => q60 (q64.run i)) q71 (@Rep.reidx _ _ _ _ q60 q61 q64) :); have q74 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) q37 _ P _ (fun i => q9 (q15.run (q22.run (q57.run (q59.run (q64.run i)))))) q72 (Rep.reidx q73 q64) :); have q100 := (Rep.reidx (@Rep.reidx _ q18 _ c _ (@Rep.reidx _ q18 _ c _
        (@Rep.reidx _ q18 _ c q16 q17 q22) q57) q59) q64 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) q67 _ idxDec _ q65 q69 q66 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Bool) q18 _ c _
        (fun i => q16 (q22.run (q57.run (q59.run (q64.run i))))) q101 q100 :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q99) _ q102 :); have q105 := (@Transfer.Prog.models_push q64.stage
        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) q37 (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) q37 q104 P) (zMask c) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q8.run (q15.run (q22.run (q57.run (q59.run (q64.run i))))))⟩, q2
        (q8.run (q15.run (q22.run (q57.run (q59.run (q64.run i))))))⟩, q2 (q8.run (q15.run (q22.run (q57.run (q59.run (q64.run i))))))⟩, q60 (q64.run i)⟩, q9 (q15.run (q22.run (q57.run (q59.run (q64.run i)))))⟩) (fun i => diagonal fun s =>
        if q16 (q22.run (q57.run (q59.run (q64.run i)))) s = true then 1 else 0) q74 q103 :); have q131 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Bool) q18 _ d _ (fun i => q23 (q57.run (q59.run (q64.run i)))) q101
        (@Rep.reidx _ q18 _ d _ (@Rep.reidx _ q18 _ d _ (@Rep.reidx _ q18 _ d q23 q24 q57) q59) q64) :); have q132 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q130) _ q131 :);
        have q133 := (@Transfer.Prog.models_push q64.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) q37 q104 (zMask d) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q8.run (q15.run
        (q22.run (q57.run (q59.run (q64.run i))))))⟩, q2 (q8.run (q15.run (q22.run (q57.run (q59.run (q64.run i))))))⟩, q2 (q8.run (q15.run (q22.run (q57.run (q59.run (q64.run i))))))⟩, q60 (q64.run i)⟩) (fun i => diagonal fun s => if q23
        (q57.run (q59.run (q64.run i))) s = true then 1 else 0) q72 q132 :); have q134 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) q37 _ P _ (fun i => q9 (q15.run (q22.run (q57.run (q59.run (q64.run i)))))) q133
        (Rep.reidx q73 q64) :); have q135 := (Transfer.tr_eq _ _ (P * zMask c) (zMask d * P) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q68 _ q105) (Transfer.Prog.rep_read _ _ _ _ _ q106 _ q134) :); have q138 := (fun
        (q136 : ShelfModel.Sample) => q0 (q58 (q59.run (q64.run q136))) (q60 (q64.run q136)) (q65 q136) :); (Transfer.doneBase q64.stage _ (Transfer.finish _ _ q135 q138) :) :); (Transfer.discharge _ _ q67 _ _ q63 q140 :) :);
        (Transfer.discharge _ _ (FintObj S) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ S _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q8) q15) q22) q57))) q141 :) :); (Transfer.dischargeProof _ _ _ hf _ q56 q143 :) :); (Transfer.discharge _ _ q18 _ _ q21 q144 :) :); (Transfer.discharge _ _ q18 _ _ q14 q145 :) :); (Transfer.discharge _ _
        (zMat S) _ _ q7 q146 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q147 :)
      exact Transfer.doneClose _ _ q149); rename_i qc0; clear S qc0 b ok h slide_mask P hp c d hf; intro S P c d hf capture capture)
  ext i j
  rw [mul_diagonal,diagonal_mul]
  by_cases e : P i j = 0
  · rw [e,mul_zero,zero_mul]
  rw [hf i j e,mul_comm]

lemma mask_mul_of_le {c d : Swatch S} (hle : ∀ i, c i = std true → d i = std true) :
    b.mask d * b.mask c = b.mask c := by
  unfold mask; rw [← h.mul (h.ok_mask _) (h.ok_mask _)]
  congr 1
  (suffices q0 : ∀ {x13 : Type}, ∀ {x14 : x13 → Bool}, ∀ {x15 : x13 → Bool}, (∀ (i : x13), x14 i = true → x15 i = true) → ∀ (capture : Fintype x13), ∀ (x18 : DecidableEq x13), @Eq (Matrix x13 x13 ℤ) (@HMul.hMul (Matrix x13 x13 ℤ)
     (Matrix x13 x13 ℤ) (Matrix x13 x13 ℤ) (@instHMulOfFintypeOfMulOfAddCommMonoid x13 x13 x13 ℤ _ instDistribOfSemiring.toMul Int.instSemiring.toAddCommMonoid) (diagonal fun s => if x15 s = true then 1 else 0) (diagonal fun s =>
     if x14 s = true then 1 else 0)) (diagonal fun s => if x14 s = true then 1 else 0) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := GermKit.U.standard Type
      let q6 := fixed Bool
      let q12 := Swatch S
      let q46 := DecEqObj S
      have q47 := @HMatrix.mul._proof_1 S S S ℤ Int.instSemiring qi1 (zMask d) (zMask c)
      let q69 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => DecidableEq ρ.2) q46 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) idxDec
      have q76 := fun (q52 : ShelfModel.Stage) => have q74 := (fun (q53 : ShelfModel.Sample → Type) (q54 : Rep q52 S q53) => have q72 := (fun (q55 : Reidx q52) (q56 : (i : ShelfModel.Sample) → DecidableEq (q53 (q55.run i)))
        (q57 : Rep q55.stage (I := q46) (α := fun (i : ShelfModel.Sample) => DecidableEq (q53 (q55.run i))) idxDec q56) => have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q53 (q55.run i))
        (@Transfer.Prog.models_empty q55.stage) (Rep.reidx q54 q55) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => Bool) q58 (@Transfer.tr_std q55.stage Type Bool) :);
        have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q59 :); have q71 := (fun (q61 : Reidx q55.stage) (q62 : (i : ShelfModel.Sample) → q53 (q55.run (q61.run i)) → Bool) (q63 : Rep q61.stage d q62) =>
        have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q53 (q55.run (q61.run i))) (@Transfer.Prog.models_empty q61.stage) (Rep.reidx (Rep.reidx q54 q55) q61) :); have q65 := (Transfer.Prog.models_push _
        (fun ρ => DecidableEq ρ.2) q46 _ idxDec _ (fun i => q56 (q61.run i)) q64 (Rep.reidx q57 q61) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Bool) q12 _ d _ q62 q65 q63 :); have q67 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ S _ (fun i => q53 (q55.run (q61.run i))) q64 (Rep.reidx (Rep.reidx q54 q55) q61) :); have q68 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q67 :); have q70 := (@Transfer.Prog.fits q61.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) × (ρ.1.2 → Bool)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ℤ) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) × (ρ.1.2 → Bool)) => @diagonal ρ.1.1.2 ℤ ρ.1.2 _ (fun s =>
        if ρ.2 s = true then 1 else 0)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) (fun ρ => ρ.1.2 → Bool) q12 q69 d) (zMat S) (fun i => ⟨⟨⟨PUnit.unit, q53 (q55.run (q61.run i))⟩, q56
        (q61.run i)⟩, q62 i⟩) q66 q68 :); (Transfer.doneBase q61.stage _ q70 :) :); (Transfer.discharge _ _ q12 _ _ q60 q71 :) :); (Transfer.discharge _ _ q46 _ _ (@Transfer.Prog.rep_readType q52 _ _ _ _ (@Transfer.Prog.models_push q52
        (PUnit.{1}) _ q4 _ S _ q53 (@Transfer.Prog.models_empty q52) q54)) q72 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q52 (Type 1) Type) q74 :)
      let q81 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) S) S) idxFin
      have q106 := fun (q83 : ShelfModel.Stage) => have q104 := (fun (q84 : ShelfModel.Sample → Type) (q85 : Rep q83 S q84) => have q102 := (fun (q86 : Reidx q83) (q87 : (i : ShelfModel.Sample) → DecidableEq (q84 (q86.run i)))
        (q88 : Rep q86.stage (I := q46) (α := fun (i : ShelfModel.Sample) => DecidableEq (q84 (q86.run i))) idxDec q87) => have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q84 (q86.run i))
        (@Transfer.Prog.models_empty q86.stage) (Rep.reidx q85 q86) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => Bool) q89 (@Transfer.tr_std q86.stage Type Bool) :);
        have q91 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q90 :); have q101 := (fun (q92 : Reidx q86.stage) (q93 : (i : ShelfModel.Sample) → q84 (q86.run (q92.run i)) → Bool) (q94 : Rep q92.stage c q93) =>
        have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q84 (q86.run (q92.run i))) (@Transfer.Prog.models_empty q92.stage) (Rep.reidx (Rep.reidx q85 q86) q92) :); have q96 := (Transfer.Prog.models_push _
        (fun ρ => DecidableEq ρ.2) q46 _ idxDec _ (fun i => q87 (q92.run i)) q95 (Rep.reidx q88 q92) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Bool) q12 _ c _ q93 q96 q94 :); have q98 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ S _ (fun i => q84 (q86.run (q92.run i))) q95 (Rep.reidx (Rep.reidx q85 q86) q92) :); have q99 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q98 :);
        have q100 := (@Transfer.Prog.fits q92.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) × (ρ.1.2 → Bool)) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ℤ) (fun
        (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) × (ρ.1.2 → Bool)) => @diagonal ρ.1.1.2 ℤ ρ.1.2 _ (fun s => if ρ.2 s = true then 1 else 0)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) (fun ρ =>
        ρ.1.2 → Bool) q12 q69 c) (zMat S) (fun i => ⟨⟨⟨PUnit.unit, q84 (q86.run (q92.run i))⟩, q87 (q92.run i)⟩, q93 i⟩) q97 q99 :); (Transfer.doneBase q92.stage _ q100 :) :); (Transfer.discharge _ _ q12 _ _ q91 q101 :) :);
        (Transfer.discharge _ _ q46 _ _ (@Transfer.Prog.rep_readType q83 _ _ _ _ (@Transfer.Prog.models_push q83 (PUnit.{1}) _ q4 _ S _ q84 (@Transfer.Prog.models_empty q83) q85)) q102 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q83 (Type 1) Type) q104 :)
      have q123 := fun (q1 : ShelfModel.Stage) => have q121 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => Bool) q5 (@Transfer.tr_std q1 Type Bool) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q120 := (fun (q9 : Reidx q1)
        (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → Bool) (q11 : Rep q9.stage c q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage)
        (Rep.reidx q3 q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => Bool) q13 (@Transfer.tr_std q9.stage Type Bool) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :);
        have q119 := (fun (q16 : Reidx q9.stage) (q17 : (i : ShelfModel.Sample) → q2 (q9.run (q16.run i)) → Bool) (q18 : Rep q16.stage d q17) => have q33 := (fun (q19 : Obj.El S) (q20 : Reidx q16.stage) (q21 : (i : ShelfModel.Sample) → q2
        (q9.run (q16.run (q20.run i)))) (q22 : Rep q20.stage q19 q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q9.run (q16.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q9) q16) q20) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => Bool) q23 (@Transfer.tr_std q20.stage Type Bool) :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ρ.2) (Arr S q6) _ c _ (fun i => q10 (q16.run (q20.run i))) q24 (Rep.reidx (Rep.reidx q11 q16) q20) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q19 _ q21 q25 q22 :);
        have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S q6 c q19) _ q26 :); have q28 := (Transfer.tr_eq _ _ (ieval c q19) _ _ _ q27 (@Transfer.tr_std q20.stage Bool true) :); have q29 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2 → ρ.2) (Arr S q6) _ d _ (fun i => q17 (q20.run i)) q24 (Rep.reidx q18 q20) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q19 _ q21 q29 q22 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 S q6 d q19) _ q30 :); have q32 := (Transfer.tr_eq _ _ (ieval d q19) _ _ _ q31 (@Transfer.tr_std q20.stage Bool true) :); (Transfer.tr_arrow _ _ _ _ q28 q32 :) :); have q34 := (Transfer.tr_all _ _ (fun i =>
        ieval c i = std true → ieval d i = std true) (fun i i_1 => q10 (q16.run i) i_1 = true → q17 i i_1 = true) (Rep.reidx (Rep.reidx q3 q9) q16) q33 :); have q118 := (fun (q35 : Reidx q16.stage) (q36 : ∀ (i : ShelfModel.Sample) (i_1 : q2
        (q9.run (q16.run (q35.run i)))), q10 (q16.run (q35.run i)) i_1 = true → q17 (q35.run i) i_1 = true) => have q116 := (fun (q37 : Reidx q35.stage) (q38 : (i : ShelfModel.Sample) → Fintype (q2 (q9.run (q16.run (q35.run (q37.run i))))))
        (q39 : Rep q37.stage (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q9.run (q16.run (q35.run (q37.run i)))))) idxFin q38) => have q40 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q16) q35) q37 :);
        have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q9.run (q16.run (q35.run (q37.run i))))) (@Transfer.Prog.models_empty q37.stage) q40 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ =>
        DecidableEq ρ.2) _ _ q41 :); have q115 := (fun (q43 : Reidx q37.stage) (q44 : (i : ShelfModel.Sample) → DecidableEq (q2 (q9.run (q16.run (q35.run (q37.run (q43.run i))))))) (q45 : Rep q43.stage (I := q46) (α := fun
        (i : ShelfModel.Sample) => DecidableEq (q2 (q9.run (q16.run (q35.run (q37.run (q43.run i))))))) idxDec q44) => have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q9.run (q16.run (q35.run (q37.run
        (q43.run i)))))) (@Transfer.Prog.models_empty q43.stage) (@Rep.reidx _ q4 _ S _ q40 q43) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q9.run (q16.run (q35.run (q37.run (q43.run i)))))) q48
        (Rep.reidx q40 q43) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q9.run (q16.run (q35.run (q37.run (q43.run i)))))) q49 (Rep.reidx q40 q43) :); have q51 := (Transfer.Prog.models_push _
        (fun ρ => Fintype ρ.1.2) (FintObj S) _ idxFin _ (fun i => q38 (q43.run i)) q50 (@Rep.reidx _ _ _ _ q38 q39 q43) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) q46 _ idxDec _ q44 q48 q45 :);
        have q78 := (Rep.reidx (@Rep.reidx _ q12 _ d _ (@Rep.reidx _ q12 _ d q17 q18 q35) q37) q43 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Bool) q12 _ d _ (fun i => q17 (q35.run (q37.run (q43.run i)))) q77 q78 :);
        have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q76) _ q79 :); have q82 := (@Transfer.Prog.models_push q43.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ =>
        Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) (HMatrix S S ℤ) q81 (zMask d) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q9.run (q16.run (q35.run (q37.run (q43.run i)))))⟩, q2 (q9.run (q16.run (q35.run (q37.run (q43.run i)))))⟩, q2 (q9.run (q16.run (q35.run
        (q37.run (q43.run i)))))⟩, q38 (q43.run i)⟩) (fun i => diagonal fun s => if q17 (q35.run (q37.run (q43.run i))) s = true then 1 else 0) q51 q80 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Bool) q12 _ c _
        (fun i => q10 (q16.run (q35.run (q37.run (q43.run i))))) q77 (@Rep.reidx _ q12 _ c _ (@Rep.reidx _ q12 _ c _ (@Rep.reidx _ q12 _ c _ (Rep.reidx q11 q16) q35) q37) q43) :); have q108 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q106) _ q107 :); have q109 := (@Transfer.Prog.models_push q43.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) (fun ρ =>
        Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) (HMatrix S S ℤ) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) (HMatrix S S ℤ) q81 (zMask d)) (zMask c) (fun i =>
        ⟨⟨⟨⟨⟨PUnit.unit, q2 (q9.run (q16.run (q35.run (q37.run (q43.run i)))))⟩, q2 (q9.run (q16.run (q35.run (q37.run (q43.run i)))))⟩, q2 (q9.run (q16.run (q35.run (q37.run (q43.run i)))))⟩, q38 (q43.run i)⟩, diagonal fun s => if q17
        (q35.run (q37.run (q43.run i))) s = true then 1 else 0⟩) (fun i => diagonal fun s => if q10 (q16.run (q35.run (q37.run (q43.run i)))) s = true then 1 else 0) q82 q108 :); have q110 := (Transfer.tr_eq _ _ (zMask d * zMask c)
        (zMask c) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q47 _ q109) q108 :); have q113 := (fun (q111 : ShelfModel.Sample) => q0 (q36 (q37.run (q43.run q111))) (q38 (q43.run q111)) (q44 q111) :); (Transfer.doneBase q43.stage _
        (Transfer.finish _ _ q110 q113) :) :); (Transfer.discharge _ _ q46 _ _ q42 q115 :) :); (Transfer.discharge _ _ (FintObj S) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ S _ (Rep.reidx (Rep.reidx q3 q9) q16) q35))) q116 :) :); (Transfer.dischargeProof _ _ _ hle _ q34 q118 :) :); (Transfer.discharge _ _ q12 _ _ q15 q119 :) :);
        (Transfer.discharge _ _ q12 _ _ q8 q120 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q121 :)
      exact Transfer.doneClose _ _ q123); rename_i qc0; clear S qc0 b ok h mask_mul_of_le c d hle; intro S c d hle capture capture)
  rw [diagonal_mul_diagonal]
  congr 1; funext i
  by_cases e : c i = true
  · simp [e,hle i e]
  · simp [e]

end Covers


/-- Focus the operator board on a port. -/
def focus (b : Board S X) (x : HP S A) : Board A X where
  seat P := b.seat (hpInf x P)
  mount P Q := b.mount (hpInf x P) (hpInf x Q)
  seat_legal := by exact fun I => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (legal_seat J) (legal_auto S J)) (legal_auto X J)) (legal_auto b J)) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) × Matrix ρ.1.2 ρ.1.2 ℤ) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2 ℤ) (fun ρ => Port.infM ρ.1.2 ρ.2) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℤ) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) (HP S A) (Transfer.Prog.push
    ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) A) x) J) a))
  mount_legal := by exact fun I => plot_fun fun J r x_1 a => plot_fun fun J_1 r x_2 a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_mount J_1) (legal_auto S J_1)) (legal_auto X J_1)) (legal_auto b J_1))
                      (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) × Matrix ρ.1.2 ρ.1.2 ℤ) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2 ℤ) (fun ρ => Port.infM ρ.1.2 ρ.2) (Transfer.Prog.plot_push
                      ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℤ) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) (HP S A) (Transfer.Prog.push
                      ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) A) x) J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app
                      (legal_ieval_const r J_1) (plot_id J_1)))))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) × Matrix ρ.1.2 ρ.1.2 ℤ) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2 ℤ) (fun ρ =>
    Port.infM ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℤ) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2)
    (HP S A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) A) x) J_1) a_1))

set_option maxRecDepth 100000 in
theorem legal_focus : Legal (@focus G _ C) := by unfold focus; (set_option backward.isDefEq.respectTransparency false in
                                                                         let q6 := internalSpace Dyn
                                                                         let q7 := C.zoneSpace
                                                                         let q12 := GermKit.U.standard Type
                                                                         let q21 := internalSpace Dyn
                                                                         let q22 := Space.hom q21 q7
                                                                         let q23 := Space.prod q22 (Space.hom q21 q22)
                                                                         let q52 := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => Port ρ.1.2 ρ.2
                                                                         let q54 := fun (ρ : Sigma q52) => Matrix ρ.1.2 ρ.1.2 ℤ
                                                                         have q174 := fun {q154 : HX.Obj C} {q155 : Obj} {q156 : Obj} (q157 : Board q155 q154) (q158 : Obj.El (HP q155 q156)) (q159 : Probe) => have q172 := (fun (q160 : Probe)
                                                                           (q161 : Obj.El (Arr q160.obj q159.obj)) (q162 : Obj.El q160.obj → Obj.El (zMat q156)) (q163 : Plot q162) => have q164 := (Plot.app (@legal_seat G κC C q160)
                                                                           (@legal_auto _ _ _ (instAllLegalEl q12) q155 q160) :); have q165 := (@legal_auto _ _ _ (@HX.Obj.instAllLegal G κC C) q154 q160 :); have q166 := (@legal_auto _ _ _
                                                                           (@instAllLegalBoard G κC C q155 q154) q157 q160 :); have q168 := (fun (q167 : Obj.El q160.obj) => @hpInf._proof_1 q155 q156 q158 (q162 q167) :);
                                                                           have q169 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option (Sigma q52)))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) q52 (HP q155 q156)
                                                                           (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q12 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q12 Transfer.Prog.empty q155) q156) q158) q160 :);
                                                                           have q170 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q168 (Transfer.Prog.plot_push _ q54 q169 q163) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app q164 q165) q166)
                                                                           (fun i => hpInf q158 (q162 i)) q170 :) :); (@plot_fun q159 (fun i => Obj.El (zMat q156)) (fun i x => HX.Obj.End q154) q21 q7 (fun i => instLawElInternalSpaceDyn
                                                                                                                         (zMat q156)) (fun i x => HX.Hom.instLawZoneSpace) (fun i P => q157.seat (hpInf q158 P)) q172 :)
                                                                         have q207 := fun {q175 : HX.Obj C} {q176 : Obj} {q177 : Obj} (q178 : Board q176 q175) (q179 : Obj.El (HP q176 q177)) (q180 : Probe) => have q205 := (fun (q181 : Probe)
                                                                           (q182 : Obj.El (Arr q181.obj q180.obj)) (q183 : Obj.El q181.obj → Obj.El (zMat q177)) (q184 : Plot q183) => have q203 := (fun (q185 : Probe) (q186 : Obj.El
                                                                           (Arr q185.obj q181.obj)) (q187 : Obj.El q185.obj → Obj.El (zMat q177)) (q188 : Plot q187) => have q189 := (Plot.app (@legal_mount G κC C q185) (@legal_auto _ _ _
                                                                           (instAllLegalEl q12) q176 q185) :); have q190 := (@legal_auto _ _ _ (@HX.Obj.instAllLegal G κC C) q175 q185 :); have q191 := (@legal_auto _ _ _
                                                                           (@instAllLegalBoard G κC C q176 q175) q178 q185 :); have q194 := (fun (q192 : Obj.El q185.obj) => @hpInf._proof_1 q176 q177 q179 (q183 (ieval q186 q192)) :);
                                                                           have q195 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option (Sigma q52)))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) q52 (HP q176 q177)
                                                                           (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q12 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q12 Transfer.Prog.empty q176) q177) q179) q185 :);
                                                                           have q196 := (Plot.app (@legal_ieval_const q185.obj q181.obj q186 q185) (plot_id q185) :); have q197 := (Transfer.Prog.plot_push _ q54 q195 (Plot.app
                                                                           (Plot.asLegal q184 q185) q196) :); have q198 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app q189 q190) q191) (fun i => hpInf q179 (q183 (ieval q186 i)))
                                                                           (@Transfer.Prog.plot_read _ _ _ _ _ _ q194 q197) :); have q200 := (fun (q199 : Obj.El q185.obj) => @hpInf._proof_1 q176 q177 q179 (q187 q199) :);
                                                                           have q201 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q200 (@Transfer.Prog.plot_push q185 _ q54 _ _ q187 q195 q188) :); (@Plot.app _ _ _ _ _ _ _ _ q198 (fun i =>
                                                                           hpInf q179 (q187 i)) q201 :) :); (@plot_fun q181 (fun i => Obj.El (zMat q177)) (fun i x => HX.Obj.Aut q175) q21 q7 (fun i => instLawElInternalSpaceDyn (zMat q177))
                                                                           (fun i x => HX.Obj.Iso.instLawZoneSpace) (fun i Q => q178.mount (hpInf q179 (q183 i)) (hpInf q179 Q)) q203 :) :);
                                                                           (@plot_fun q180 (fun i => Obj.El (zMat q177)) (fun i x => Obj.El (zMat q177) → HX.Obj.Aut q175) q21 q22 (fun i => instLawElInternalSpaceDyn (zMat q177)) (fun i x =>
                                                                              instLawForallHom) (fun i P Q => q178.mount (hpInf q179 P) (hpInf q179 Q)) q205 :)
                                                                         let q210 := Space.hom q21 q23
                                                                         let q213 := Space.hom q23 q210
                                                                         let q216 := Space.hom q6 q213
                                                                         exact fun (q1 : Probe) => have q218 := (fun (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj)) (q4 : Obj.El q2.obj → HX.Obj C) (q5 : Plot q4) => have q215 := (fun
                                                                           (q8 : Probe) (q9 : Obj.El (Arr q8.obj q2.obj)) (q10 : Obj.El.{3} (Probe.obj q8) → Obj.{0}) (q11 : Plot q10) => have q212 := (fun (q13 : Probe) (q14 : Obj.El
                                                                           (Arr q13.obj q8.obj)) (q15 : Obj.El.{3} (Probe.obj q13) → Obj.{0}) (q16 : Plot q15) => have q209 := (fun (q17 : Probe) (q18 : Obj.El (Arr q17.obj q13.obj))
                                                                           (q19 : (j : Obj.El q17.obj) → Board (q10 (ieval q14 (ieval q18 j))) (q4 (ieval q9 (ieval q14 (ieval q18 j))))) (q20 : Plot q19) => have q153 := (fun (q24 : Probe)
                                                                           (q25 : Obj.El (Arr q24.obj q17.obj)) (q26 : (j : Obj.El q24.obj) → Obj.El (HP (q10 (ieval q14 (ieval q18 (ieval q25 j)))) (q15 (ieval q18 (ieval q25 j)))))
                                                                           (q27 : Plot q26) => have q28 := (Plot.app (@legal_ieval_const q24.obj q17.obj q25 q24) (plot_id q24) :); have q29 := (Plot.app
                                                                           (@legal_ieval_const q17.obj q13.obj q18 q24) q28 :); have q30 := (Plot.app (@legal_mk G κC C q24) (Plot.app (Plot.asLegal q16 q24) q29) :); have q31 := (Plot.app
                                                                           (@legal_ieval_const q13.obj q8.obj q14 q24) q29 :); have q32 := (Plot.app (@legal_ieval_const q8.obj q2.obj q9 q24) q31 :); have q33 := (Plot.app q30 (Plot.app
                                                                           (Plot.asLegal q5 q24) q32) :); have q57 := (fun (q34 : Probe) (q35 : Obj.El (Arr q34.obj q24.obj)) (q36 : (j : Obj.El q34.obj) → Obj.El (zMat (q15 (ieval q18
                                                                           (ieval q25 (ieval q35 j)))))) (q37 : Plot q36) => have q38 := (Plot.app (@legal_ieval_const q34.obj q24.obj q35 q34) (plot_id q34) :); have q39 := (Plot.app
                                                                           (@legal_ieval_const q24.obj q17.obj q25 q34) q38 :); have q40 := (Plot.app (@legal_ieval_const q17.obj q13.obj q18 q34) q39 :); have q41 := (Plot.app
                                                                           (@legal_ieval_const q13.obj q8.obj q14 q34) q40 :); have q42 := (Plot.app (@legal_seat G κC C q34) (Plot.app (Plot.asLegal q11 q34) q41) :); have q43 := (Plot.app
                                                                           (@legal_ieval_const q8.obj q2.obj q9 q34) q41 :); have q44 := (Plot.app q42 (Plot.app (Plot.asLegal q5 q34) q43) :); have q45 := (Plot.app q44 (Plot.app
                                                                           (Plot.asLegal q20 q34) q39) :); have q48 := (fun (q46 : Obj.El q34.obj) => @hpInf._proof_1 (q10 (ieval q14 (ieval q18 (ieval q25 (ieval q35 q46))))) (q15 (ieval q18
                                                                           (ieval q25 (ieval q35 q46)))) (q26 (ieval q35 q46)) (q36 q46) :); have q49 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q34 :);
                                                                           have q50 := (Transfer.Prog.plot_push _ (fun ρ => Type) q49 (Plot.app (Plot.asLegal q11 q34) q41) :); have q51 := (Transfer.Prog.plot_push _ (fun ρ => Type) q50
                                                                           (Plot.app (Plot.asLegal q16 q34) q40) :); have q53 := (Transfer.Prog.plot_push _ q52 q51 (Plot.app (Plot.asLegal q27 q34) q38) :);
                                                                           have q55 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q48 (Transfer.Prog.plot_push _ q54 q53 q37) :); (@Plot.app _ _ _ _ _ _ _ _ q45 (fun i => hpInf (q26 (ieval q35 i))
                                                                           (q36 i)) q55 :) :); have q58 := (@plot_fun q24 (fun i => Obj.El (zMat (q15 (ieval q18 (ieval q25 i))))) (fun i x => HX.Obj.End (q4 (ieval q9 (ieval q14 (ieval q18
                                                                           (ieval q25 i)))))) q21 q7 (fun i => instLawElInternalSpaceDyn (zMat (q15 (ieval q18 (ieval q25 i))))) (fun i x => HX.Hom.instLawZoneSpace) (fun i P => (q19
                                                                           (ieval q25 i)).seat (hpInf (q26 i) P)) q57 :); have q92 := (fun (q59 : Probe) (q60 : Obj.El (Arr q59.obj q24.obj)) (q61 : (j : Obj.El q59.obj) → Obj.El (zMat (q15
                                                                           (ieval q18 (ieval q25 (ieval q60 j)))))) (q62 : Plot q61) => have q90 := (fun (q63 : Probe) (q64 : Obj.El (Arr q63.obj q59.obj)) (q65 : (j : Obj.El q63.obj) → Obj.El
                                                                           (zMat (q15 (ieval q18 (ieval q25 (ieval q60 (ieval q64 j))))))) (q66 : Plot q65) => have q67 := (Plot.app (@legal_ieval_const q63.obj q59.obj q64 q63)
                                                                           (plot_id q63) :); have q68 := (Plot.app (@legal_ieval_const q59.obj q24.obj q60 q63) q67 :); have q69 := (Plot.app
                                                                           (@legal_ieval_const q24.obj q17.obj q25 q63) q68 :); have q70 := (Plot.app (@legal_ieval_const q17.obj q13.obj q18 q63) q69 :); have q71 := (Plot.app
                                                                           (@legal_ieval_const q13.obj q8.obj q14 q63) q70 :); have q72 := (Plot.app (@legal_mount G κC C q63) (Plot.app (Plot.asLegal q11 q63) q71) :); have q73 := (Plot.app
                                                                           (@legal_ieval_const q8.obj q2.obj q9 q63) q71 :); have q74 := (Plot.app q72 (Plot.app (Plot.asLegal q5 q63) q73) :); have q75 := (Plot.app q74 (Plot.app
                                                                           (Plot.asLegal q20 q63) q69) :); have q78 := (fun (q76 : Obj.El q63.obj) => @hpInf._proof_1 (q10 (ieval q14 (ieval q18 (ieval q25 (ieval q60 (ieval q64 q76)))))) (q15
                                                                           (ieval q18 (ieval q25 (ieval q60 (ieval q64 q76))))) (q26 (ieval q60 (ieval q64 q76))) (q61 (ieval q64 q76)) :); have q79 := (@legal_auto _ _ _ (instAllLegalEl
                                                                           (fixed (Option Unit))) Transfer.Prog.empty q63 :); have q80 := (Transfer.Prog.plot_push _ (fun ρ => Type) q79 (Plot.app (Plot.asLegal q11 q63) q71) :);
                                                                           have q81 := (Transfer.Prog.plot_push _ (fun ρ => Type) q80 (Plot.app (Plot.asLegal q16 q63) q70) :); have q82 := (Transfer.Prog.plot_push _ q52 q81 (Plot.app
                                                                           (Plot.asLegal q27 q63) q68) :); have q83 := (Transfer.Prog.plot_push _ q54 q82 (Plot.app (Plot.asLegal q62 q63) q67) :); have q84 := (@Plot.app _ _ _ _ _ _ _ _ q75
                                                                           (fun i => hpInf (q26 (ieval q60 (ieval q64 i))) (q61 (ieval q64 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q78 q83) :); have q87 := (fun (q85 : Obj.El q63.obj) =>
                                                                           @hpInf._proof_1 (q10 (ieval q14 (ieval q18 (ieval q25 (ieval q60 (ieval q64 q85)))))) (q15 (ieval q18 (ieval q25 (ieval q60 (ieval q64 q85))))) (q26 (ieval q60
                                                                           (ieval q64 q85))) (q65 q85) :); have q88 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q87 (@Transfer.Prog.plot_push q63 _ q54 _ _ q65 q82 q66) :);
                                                                           (@Plot.app _ _ _ _ _ _ _ _ q84 (fun i => hpInf (q26 (ieval q60 (ieval q64 i))) (q65 i)) q88 :) :); (@plot_fun q59 (fun i => Obj.El (zMat (q15 (ieval q18 (ieval q25
                                                                           (ieval q60 i)))))) (fun i x => HX.Obj.Aut (q4 (ieval q9 (ieval q14 (ieval q18 (ieval q25 (ieval q60 i))))))) q21 q7 (fun i => instLawElInternalSpaceDyn (zMat (q15
                                                                           (ieval q18 (ieval q25 (ieval q60 i)))))) (fun i x => HX.Obj.Iso.instLawZoneSpace) (fun i Q => (q19 (ieval q25 (ieval q60 i))).mount (hpInf (q26 (ieval q60 i))
                                                                           (q61 i)) (hpInf (q26 (ieval q60 i)) Q)) q90 :) :); have q93 := (@plot_fun q24 (fun i => Obj.El (zMat (q15 (ieval q18 (ieval q25 i))))) (fun i x => Obj.El (zMat (q15
                                                                           (ieval q18 (ieval q25 i)))) → HX.Obj.Aut (q4 (ieval q9 (ieval q14 (ieval q18 (ieval q25 i)))))) q21 q22 (fun i => instLawElInternalSpaceDyn (zMat (q15 (ieval q18
                                                                           (ieval q25 i))))) (fun i x => instLawForallHom) (fun i P Q => (q19 (ieval q25 i)).mount (hpInf (q26 i) P) (hpInf (q26 i) Q)) q92 :);
                                                                           have q115 : (∀ (q94 : Obj.El q24.obj) (q95 : Probe), Plot fun (i : Obj.El q95.obj) (P : Obj.El (zMat (q15 (ieval q18 (ieval q25 q94))))) => (q19
                                                                             (ieval q25 q94)).seat (hpInf (q26 q94) P)) := (fun (q94 : Obj.El q24.obj) => let q99 := (q15 (ieval q18 (ieval q25 q94)) :); let q100 := (zMat q99 :);
                                                                           let q102 := (ieval q14 (ieval q18 (ieval q25 q94)) :); let q103 := (q10 q102 :); (fun (q95 : Probe) => have q112 := (fun (q96 : Probe) (q97 : Obj.El
                                                                           (Arr q96.obj q95.obj)) (q98 : Obj.El q96.obj → Obj.El q100) (q101 : Plot q98) => have q104 := (Plot.app (@legal_seat G κC C q96) (@legal_auto _ _ _
                                                                           (instAllLegalEl q12) q103 q96) :); have q105 := (@legal_auto _ _ _ (@HX.Obj.instAllLegal G κC C) (q4 (ieval q9 q102)) q96 :); have q106 := (@legal_auto _ _ _
                                                                           (@instAllLegalBoard G κC C q103 _) (q19 (ieval q25 q94)) q96 :); have q108 := (fun (q107 : Obj.El q96.obj) => @hpInf._proof_1 q103 q99 (q26 q94) (q98 q107) :);
                                                                           have q109 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option (Sigma q52)))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) q52 (HP q103 q99)
                                                                           (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q12 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q12 Transfer.Prog.empty q103) q99) (q26 q94)) q96 :);
                                                                           have q110 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q108 (Transfer.Prog.plot_push _ q54 q109 q101) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app q104 q105) q106)
                                                                           (fun i => hpInf (q26 q94) (q98 i)) q110 :) :); (@plot_fun q95 (fun i => Obj.El q100) (fun i x => HX.Obj.End (q4 (ieval q9 q102))) q21 q7 (fun i =>
                                                                           instLawElInternalSpaceDyn q100) (fun i x => HX.Hom.instLawZoneSpace) (fun i P => (q19 (ieval q25 q94)).seat (hpInf (q26 q94) P)) q112 :) :) :);
                                                                           have q116 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app q33 q58) q93) q115 (@plot_proof q24 _ q115) :);
                                                                           have q151 : (∀ (q117 : Obj.El q24.obj) (q118 : Probe), Plot fun (i : Obj.El q118.obj) (P Q : Obj.El (zMat (q15 (ieval q18 (ieval q25 q117))))) => (q19
                                                                             (ieval q25 q117)).mount (hpInf (q26 q117) P) (hpInf (q26 q117) Q)) := (fun (q117 : Obj.El q24.obj) => let q122 := (ieval q25 q117 :); let q123 := (q15
                                                                           (ieval q18 q122) :); let q124 := (zMat q123 :); let q130 := (q10 (ieval q14 (ieval q18 q122)) :); let q132 := (q4 (ieval q9 (ieval q14 (ieval q18 q122))) :); (fun
                                                                           (q118 : Probe) => have q148 := (fun (q119 : Probe) (q120 : Obj.El (Arr q119.obj q118.obj)) (q121 : Obj.El q119.obj → Obj.El q124) (q125 : Plot q121) =>
                                                                           have q146 := (fun (q126 : Probe) (q127 : Obj.El (Arr q126.obj q119.obj)) (q128 : Obj.El q126.obj → Obj.El q124) (q129 : Plot q128) => have q131 := (Plot.app
                                                                           (@legal_mount G κC C q126) (@legal_auto _ _ _ (instAllLegalEl q12) q130 q126) :); have q133 := (@legal_auto _ _ _ (@HX.Obj.instAllLegal G κC C) q132 q126 :);
                                                                           have q134 := (@legal_auto _ _ _ (@instAllLegalBoard G κC C q130 q132) (q19 q122) q126 :); have q137 := (fun (q135 : Obj.El q126.obj) => @hpInf._proof_1 q130 q123
                                                                           (q26 q117) (q121 (ieval q127 q135)) :); have q138 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option (Sigma q52)))) (Transfer.Prog.push
                                                                           ((_ : (_ : PUnit.{1}) × Type) × Type) q52 (HP q130 q123) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q12 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                           Type) q12 Transfer.Prog.empty q130) q123) (q26 q117)) q126 :); have q139 := (Plot.app (@legal_ieval_const q126.obj q119.obj q127 q126) (plot_id q126) :);
                                                                           have q140 := (Transfer.Prog.plot_push _ q54 q138 (Plot.app (Plot.asLegal q125 q126) q139) :); have q141 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
                                                                           (Plot.app q131 q133) q134) (fun i => hpInf (q26 q117) (q121 (ieval q127 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q137 q140) :); have q143 := (fun
                                                                           (q142 : Obj.El q126.obj) => @hpInf._proof_1 q130 q123 (q26 q117) (q128 q142) :); have q144 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q143
                                                                           (@Transfer.Prog.plot_push q126 _ q54 _ _ q128 q138 q129) :); (@Plot.app _ _ _ _ _ _ _ _ q141 (fun i => hpInf (q26 q117) (q128 i)) q144 :) :); (@plot_fun q119
                                                                           (fun i => Obj.El q124) (fun i x => HX.Obj.Aut q132) q21 q7 (fun i => instLawElInternalSpaceDyn q124) (fun i x => HX.Obj.Iso.instLawZoneSpace) (fun i Q =>
                                                                           (q19 q122).mount (hpInf (q26 q117) (q121 i)) (hpInf (q26 q117) Q)) q146 :) :); (@plot_fun q118 (fun i => Obj.El q124) (fun i x =>
                                                                           Obj.El q124 → HX.Obj.Aut q132) q21 q22 (fun i => instLawElInternalSpaceDyn q124) (fun i x => instLawForallHom) (fun i P Q => (q19 q122).mount (hpInf (q26 q117) P)
                                                                           (hpInf (q26 q117) Q)) q148 :) :) :); (@Plot.app _ _ _ _ _ _ _ _ q116 q151 (@plot_proof q24 _ q151) :) :); (@plot_fun q17 (fun i => Obj.El (HP (q10 (ieval q14
                                                                           (ieval q18 i))) (q15 (ieval q18 i)))) (fun i x => Board (q15 (ieval q18 i)) (q4 (ieval q9 (ieval q14 (ieval q18 i))))) q21 q23 (fun i => instLawElInternalSpaceDyn
                                                                           (HP (q10 (ieval q14 (ieval q18 i))) (q15 (ieval q18 i)))) (fun i x => instLawBoardProdHomInternalSpaceDynZoneSpace) (fun i x =>
                                                                           { seat := fun P => (q19 i).seat (hpInf x P), mount := fun P Q => (q19 i).mount (hpInf x P) (hpInf x Q), seat_legal := q174 (q19 i) x, mount_legal := q207
                                                                               (q19 i) x }) q153 :) :); (@plot_fun q13 (fun i => Board (q10 (ieval q14 i)) (q4 (ieval q9 (ieval q14 i)))) (fun i x => Obj.El (HP (q10 (ieval q14 i))
                                                                           (q15 i)) → Board (q15 i) (q4 (ieval q9 (ieval q14 i)))) q23 q210 (fun i => instLawBoardProdHomInternalSpaceDynZoneSpace) (fun i x => instLawForallHom) (fun i b x =>
                                                                           { seat := fun P => b.seat (hpInf x P), mount := fun P Q => b.mount (hpInf x P) (hpInf x Q), seat_legal := q174 b x, mount_legal := q207 b x }) q209 :) :);
                                                                           (@plot_fun q8 (fun i => Obj) (fun i x => Board (q10 i) (q4 (ieval q9 i)) → Obj.El (HP (q10 i) x) → Board x (q4 (ieval q9 i))) q6 q213 (fun i =>
                                                                           instLawElInternalSpaceDyn q12) (fun i x => instLawForallHom) (fun i {A} b x =>
                                                                           { seat := fun P => b.seat (hpInf x P), mount := fun P Q => b.mount (hpInf x P) (hpInf x Q), seat_legal := q174 b x, mount_legal := q207 b x }) q212 :) :);
                                                                           (@plot_fun q2 (fun i => Obj) (fun i x => {A : Obj} → Board x (q4 i) → Obj.El (HP x A) → Board A (q4 i)) q6 q216 (fun i => instLawElInternalSpaceDyn q12) (fun i x =>
                                                                           instLawForallHom) (fun i {S A} b x => { seat := fun P => b.seat (hpInf x P), mount := fun P Q => b.mount (hpInf x P)
                                                                                                                     (hpInf x Q), seat_legal := q174 b x, mount_legal := q207 b x }) q215 :) :);
                                                                           (@plot_fun q1 (fun i => HX.Obj C) (fun i x => {S A : Obj} → Board S x → Obj.El (HP S A) → Board A x) (Space.prod q6 (Space.prod q7 q7)) (Space.hom q6 q216) (fun i =>
                                                                              HX.Obj.instLawProdInternalSpaceDynZoneSpace) (fun i x => instLawForallHom) (fun i {X} {S A} b x =>
                                                                              { seat := fun P => b.seat (hpInf x P), mount := fun P Q => b.mount (hpInf x P) (hpInf x Q), seat_legal := q174 b x, mount_legal := q207 b x }) q218 :))

omit [HIdx S] in
lemma focus_seat (b : Board S X) (x : HP S A) (P : zMat A) :
    (b.focus x).seat P = b.seat (hpInf x P) := rfl

lemma focus_mask [HIdx A] (b : Board S X) (x : HP S A) (c : Swatch A) :
    (b.focus x).mask c = b.mask (icomp c (hpGet x)) :=
  congrArg _ (zMask_inf x c)

lemma Covers.focus [HIdx A] {b : Board S X} {ok} (h : b.Covers ok)
    (x : HP S A) : (b.focus x).Covers (fun P => ok (hpInf x P)) := by
  have add (P Q : zMat A) : hpInf x (P+Q) = hpInf x P + hpInf x Q := by
    (suffices q0 : ∀ {S A : Type} (x : Port S A) (P Q : Matrix A A ℤ), Port.infM x (P + Q) = Port.infM x P + Port.infM x Q from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := GermKit.U.standard Type
        have q28 := @HMatrix.instAddEl._proof_1 A A ℤ Int.instAdd P Q
        have q35 := @HMatrix.instAddEl._proof_1 S S ℤ Int.instAdd (hpInf x P) (hpInf x Q)
        let q38 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) S
        have q54 := fun (q1 : ShelfModel.Stage) => have q52 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q50 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 A q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q8 :);
          have q49 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → Port (q2 (q10.run i)) (q5 (q10.run i))) (q12 : Rep q10.stage x q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run i))
          (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q6 q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run i)) q13 (Rep.reidx q6 q10) :); have q15 := (Transfer.Prog.rep_readType _
          (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q14 :); have q48 := (fun (q16 : Reidx q10.stage) (q17 : (i : ShelfModel.Sample) → Matrix (q5 (q10.run (q16.run i))) (q5 (q10.run (q16.run i))) ℤ) (q18 : Rep q16.stage P q17) =>
          have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q6 q10) q16) :); have q20 := (Transfer.Prog.models_push _
          (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run (q16.run i))) q19 (Rep.reidx (Rep.reidx q6 q10) q16) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q20 :); have q47 := (fun (q22 : Reidx q16.stage)
          (q23 : (i : ShelfModel.Sample) → Matrix (q5 (q10.run (q16.run (q22.run i)))) (q5 (q10.run (q16.run (q22.run i)))) ℤ) (q24 : Rep q22.stage Q q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2
          (q10.run (q16.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q16) q22) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run (q16.run
          (q22.run i)))) q25 (Rep.reidx (Rep.reidx (Rep.reidx q6 q10) q16) q22) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP S A) _ x _ (fun i => q11 (q16.run (q22.run i))) q26 (@Rep.reidx _ _ _ x _
          (@Rep.reidx _ _ _ x q11 q12 q16) q22) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run (q16.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx
          (Rep.reidx q6 q10) q16) q22) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run (q16.run (q22.run i)))) q29 (Rep.reidx (Rep.reidx (Rep.reidx q6 q10) q16) q22) :);
          have q31 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) (HMatrix A A ℤ) _ P _ (fun i => q17 (q22.run i)) q30 (Rep.reidx q18 q22) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ℤ)
          (HMatrix A A ℤ) _ Q _ q23 q31 q24 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 ℤ) (zMat A) _ (P + Q) _ (fun i => q17 (q22.run i) + q23 i) q27 (Transfer.Prog.rep_read _ _ _ _ _ q28 _ q32) :);
          have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpInf._proof_1 S A x (P + Q)) _ q33 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpInf._proof_1 S A x P) _ (@Transfer.Prog.models_push _ _ _ _ _ P _ _ q27
          (Rep.reidx q18 q22)) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q10.run (q16.run (q22.run i)))) q25 (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q16) q22) :);
          have q39 := (@Transfer.Prog.models_push q22.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) (HMatrix S S ℤ) q38 (hpInf x P) (fun i => ⟨⟨PUnit.unit, q2 (q10.run (q16.run (q22.run i)))⟩, q2 (q10.run
          (q16.run (q22.run i)))⟩) (fun i => Port.infM (q11 (q16.run (q22.run i))) (q17 (q22.run i))) q37 q36 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpInf._proof_1 S A x Q) _
          (@Transfer.Prog.models_push _ _ _ _ _ Q _ q23 q27 q24) :); have q41 := (@Transfer.Prog.models_push q22.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 ℤ) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ℤ) (HMatrix S S ℤ)
          (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) (HMatrix S S ℤ) q38 (hpInf x P)) (hpInf x Q) (fun i => ⟨⟨⟨PUnit.unit, q2 (q10.run (q16.run (q22.run i)))⟩, q2 (q10.run (q16.run
          (q22.run i)))⟩, Port.infM (q11 (q16.run (q22.run i))) (q17 (q22.run i))⟩) (fun i => Port.infM (q11 (q16.run (q22.run i))) (q23 i)) q39 q40 :); have q42 := (Transfer.tr_eq _ _ (hpInf x (P + Q)) _ _ _ q34
          (Transfer.Prog.rep_read _ _ _ _ _ q35 _ q41) :); have q45 := (fun (q43 : ShelfModel.Sample) => @q0 (q2 (q10.run (q16.run (q22.run q43)))) (q5 (q10.run (q16.run (q22.run q43)))) (q11 (q16.run (q22.run q43))) (q17 (q22.run q43))
          (q23 q43) :); (Transfer.doneBase q22.stage _ (Transfer.finish _ _ q42 q45) :) :); (Transfer.discharge _ _ (zMat A) _ _ q21 q47 :) :); (Transfer.discharge _ _ (zMat A) _ _ q15 q48 :) :); (Transfer.discharge _ _
          (HP S A) _ _ q9 q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q52 :)
        exact Transfer.doneClose _ _ q54); rename_i qc1 qc0; clear S A qc1 focus qc0 b ok h x P Q; intro S A x P Q); exact x.vary_add _ _
  have mul (P Q : zMat A) : hpInf x (P*Q) = hpInf x P * hpInf x Q := by
    (suffices q0 : ∀ {x16 : Type}, ∀ {x17 : Type}, ∀ (x18 : Port x16 x17), ∀ (capture : Fintype x17), ∀ (x20 : Matrix x17 x17 ℤ), ∀ (x21 : Matrix x17 x17 ℤ), ∀ (x22 : Fintype x16), @Eq (Matrix x16 x16 ℤ) (@Port.infM x16 x17 ℤ x18 _
       (@HMul.hMul (Matrix x17 x17 ℤ) (Matrix x17 x17 ℤ) (Matrix x17 x17 ℤ) (@instHMulOfFintypeOfMulOfAddCommMonoid x17 x17 x17 ℤ _ instDistribOfSemiring.toMul Int.instSemiring.toAddCommMonoid) x20 x21)) (@HMul.hMul (Matrix x16 x16 ℤ)
       (Matrix x16 x16 ℤ) (Matrix x16 x16 ℤ) (@instHMulOfFintypeOfMulOfAddCommMonoid x16 x16 x16 ℤ _ instDistribOfSemiring.toMul Int.instSemiring.toAddCommMonoid) (Port.infM x18 x20) (Port.infM x18 x21)) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2
        let q4 := GermKit.U.standard Type
        have q39 := @HMatrix.mul._proof_1 A A A ℤ Int.instSemiring qi2 P Q
        have q49 := @HMatrix.mul._proof_1 S S S ℤ Int.instSemiring qi1 (hpInf x P) (hpInf x Q)
        let q54 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) S) S) idxFin
        have q75 := fun (q1 : ShelfModel.Stage) => have q73 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q71 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 A q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q8 :);
          have q70 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → Port (q2 (q10.run i)) (q5 (q10.run i))) (q12 : Rep q10.stage x q11) => have q68 := (fun (q13 : Reidx q10.stage) (q14 : (i : ShelfModel.Sample) → Fintype (q5
          (q10.run (q13.run i)))) (q15 : Rep q13.stage (I := FintObj A) (α := fun (i : ShelfModel.Sample) => Fintype (q5 (q10.run (q13.run i)))) idxFin q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5
          (q10.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q6 q10) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run (q13.run i))) q16 (Rep.reidx
          (Rep.reidx q6 q10) q13) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q17 :); have q67 := (fun (q19 : Reidx q13.stage) (q20 : (i : ShelfModel.Sample) → Matrix (q5 (q10.run (q13.run (q19.run i))))
          (q5 (q10.run (q13.run (q19.run i)))) ℤ) (q21 : Rep q19.stage P q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run (q13.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage)
          (Rep.reidx (Rep.reidx (Rep.reidx q6 q10) q13) q19) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run (q13.run (q19.run i)))) q22 (Rep.reidx (Rep.reidx (Rep.reidx q6 q10) q13) q19) :);
          have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) _ _ q23 :); have q66 := (fun (q25 : Reidx q19.stage) (q26 : (i : ShelfModel.Sample) → Matrix (q5 (q10.run (q13.run (q19.run (q25.run i))))) (q5 (q10.run
          (q13.run (q19.run (q25.run i))))) ℤ) (q27 : Rep q25.stage Q q26) => have q28 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q13) q19) q25 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2
          (q10.run (q13.run (q19.run (q25.run i))))) (@Transfer.Prog.models_empty q25.stage) q28 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Fintype ρ.2) _ _ q29 :); have q36 := (Rep.reidx (Rep.reidx (Rep.reidx
          (Rep.reidx q6 q10) q13) q19) q25 :); have q65 := (fun (q31 : Reidx q25.stage) (q32 : (i : ShelfModel.Sample) → Fintype (q2 (q10.run (q13.run (q19.run (q25.run (q31.run i))))))) (q33 : Rep q31.stage (I := FintObj S) (α := fun
          (i : ShelfModel.Sample) => Fintype (q2 (q10.run (q13.run (q19.run (q25.run (q31.run i))))))) idxFin q32) => have q34 := (Rep.reidx (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q11 q12 q13) q19) q25) q31 :);
          have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q10.run (q13.run (q19.run (q25.run (q31.run i)))))) (@Transfer.Prog.models_empty q31.stage) (@Rep.reidx _ q4 _ S _ q28 q31) :);
          have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run (q13.run (q19.run (q25.run (q31.run i)))))) q35 (Rep.reidx q36 q31) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2)
          (HP S A) _ x _ (fun i => q11 (q13.run (q19.run (q25.run (q31.run i))))) q37 q34 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run (q13.run (q19.run (q25.run (q31.run i))))))
          (@Transfer.Prog.models_empty q31.stage) (Rep.reidx q36 q31) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run (q13.run (q19.run (q25.run (q31.run i)))))) q40 (Rep.reidx q36 q31) :);
          have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run (q13.run (q19.run (q25.run (q31.run i)))))) q41 (Rep.reidx q36 q31) :); have q43 := (Rep.reidx (@Rep.reidx _ _ _ _ _
          (@Rep.reidx _ _ _ _ q14 q15 q19) q25) q31 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj A) _ idxFin _ (fun i => q14 (q19.run (q25.run (q31.run i)))) q42 q43 :);
          have q45 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) (HMatrix A A ℤ) _ P _ (fun i => q20 (q25.run (q31.run i))) q44 (@Rep.reidx _ _ _ P _ (@Rep.reidx _ _ _ P q20 q21 q25) q31) :);
          have q46 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) (HMatrix A A ℤ) _ Q _ (fun i => q26 (q31.run i)) q45 (@Rep.reidx _ _ _ Q q26 q27 q31) :); have q47 := (@Transfer.Prog.models_push q31.stage
          ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℤ) (zMat A) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) (HP S A) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) A) x) (P * Q) (fun i => ⟨⟨⟨PUnit.unit, q2 (q10.run (q13.run (q19.run (q25.run (q31.run i)))))⟩, q5 (q10.run
          (q13.run (q19.run (q25.run (q31.run i)))))⟩, q11 (q13.run (q19.run (q25.run (q31.run i))))⟩) (fun i => q20 (q25.run (q31.run i)) * q26 (q31.run i)) q38 (Transfer.Prog.rep_read _ _ _ _ _ q39 _ q46) :);
          have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpInf._proof_1 S A x (P * Q)) _ q47 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q10.run (q13.run (q19.run (q25.run (q31.run i)))))) q35
          (@Rep.reidx _ q4 _ S _ q28 q31) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q10.run (q13.run (q19.run (q25.run (q31.run i)))))) q50 (Rep.reidx q28 q31) :);
          have q52 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj S) _ idxFin _ q32 q51 q33 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpInf._proof_1 S A x P) _ (@Transfer.Prog.models_push _ _ _ _ _ P _ _ q38
          (@Rep.reidx _ _ _ P _ (@Rep.reidx _ _ _ P q20 q21 q25) q31)) :); have q55 := (@Transfer.Prog.models_push q31.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ)
          (HMatrix S S ℤ) q54 (hpInf x P) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q10.run (q13.run (q19.run (q25.run (q31.run i)))))⟩, q2 (q10.run (q13.run (q19.run (q25.run (q31.run i)))))⟩, q2 (q10.run (q13.run (q19.run (q25.run
          (q31.run i)))))⟩, q32 i⟩) (fun i => Port.infM (q11 (q13.run (q19.run (q25.run (q31.run i))))) (q20 (q25.run (q31.run i)))) q52 q53 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpInf._proof_1 S A x Q) _
          (@Transfer.Prog.models_push _ _ _ _ _ Q _ _ q38 (@Rep.reidx _ _ _ Q q26 q27 q31)) :); have q57 := (@Transfer.Prog.models_push q31.stage
          ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) (HMatrix S S ℤ) (Transfer.Prog.push
          ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℤ) (HMatrix S S ℤ) q54 (hpInf x P)) (hpInf x Q) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q10.run (q13.run (q19.run (q25.run
          (q31.run i)))))⟩, q2 (q10.run (q13.run (q19.run (q25.run (q31.run i)))))⟩, q2 (q10.run (q13.run (q19.run (q25.run (q31.run i)))))⟩, q32 i⟩, Port.infM (q11 (q13.run (q19.run (q25.run (q31.run i))))) (q20 (q25.run (q31.run i)))⟩)
          (fun i => Port.infM (q11 (q13.run (q19.run (q25.run (q31.run i))))) (q26 (q31.run i))) q55 q56 :); have q58 := (Transfer.tr_eq _ _ (hpInf x (P * Q)) (hpInf x P * hpInf x Q) _ _ q48 (Transfer.Prog.rep_read _ _ _ _ _ q49 _ q57) :);
          have q63 : (∀ (q59 : ShelfModel.Sample), Port.infM (q11 (q13.run (q19.run (q25.run (q31.run q59))))) (q20 (q25.run (q31.run q59)) * q26 (q31.run q59)) = Port.infM (q11 (q13.run (q19.run (q25.run (q31.run q59))))) (q20 (q25.run
            (q31.run q59))) * Port.infM (q11 (q13.run (q19.run (q25.run (q31.run q59))))) (q26 (q31.run q59))) := (fun (q59 : ShelfModel.Sample) => let q60 := (q19.run (q25.run (q31.run q59)) :); let q61 := (q10.run (q13.run q60) :); (@q0
          (q2 q61) (q5 q61) (q11 (q13.run q60)) (q14 q60) (q20 (q25.run (q31.run q59))) (q26 (q31.run q59)) (q32 q59) :) :); (Transfer.doneBase q31.stage _ (Transfer.finish _ _ q58 q63) :) :); (Transfer.discharge _ _
          (FintObj S) _ _ q30 q65 :) :); (Transfer.discharge _ _ (zMat A) _ _ q24 q66 :) :); (Transfer.discharge _ _ (zMat A) _ _ q18 q67 :) :); (Transfer.discharge _ _ (FintObj A) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ A _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ A q5 q6 q10))) q68 :) :); (Transfer.discharge _ _ (HP S A) _ _ q9 q70 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q1 (Type 1) Type) q71 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q73 :)
        exact Transfer.doneClose _ _ q75); rename_i qc1 qc0; clear S A qc1 focus qc0 b ok h x add P Q; intro S A x capture P Q capture); exact x.infM_mul P Q
  have one : hpInf x 1 = 1 := by (suffices q0 : ∀ {x15 : Type}, ∀ {x16 : Type}, ∀ (x17 : Port x15 x16), ∀ (capture : DecidableEq x16), ∀ (x19 : DecidableEq x15), @Eq (Matrix x15 x15 ℤ) (Port.infM x17 1) 1 from (by
                                     set_option backward.isDefEq.respectTransparency false in
                                     rename_i qi1 qi2
                                     have q23 := @HMatrix.instOneElOfZero._proof_1 A ℤ qi2 instMulZeroClassOfSemiring.toZero Int.instRing.toAddGroupWithOne.toOne
                                     have q27 := @HMatrix.instOneElOfZero._proof_1 S ℤ qi1 instMulZeroClassOfSemiring.toZero Int.instRing.toAddGroupWithOne.toOne
                                     have q42 := fun (q1 : ShelfModel.Stage) => have q40 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                       (GermKit.U.standard Type) _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q38 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 A q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                       (GermKit.U.standard Type) _ A _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q7 :); have q37 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Port (q2
                                       (q9.run i)) (q4 (q9.run i))) (q11 : Rep q9.stage x q10) => have q35 := (fun (q12 : Reidx q9.stage) (q13 : (i : ShelfModel.Sample) → DecidableEq (q4 (q9.run (q12.run i)))) (q14 : Rep q12.stage
                                       (I := DecEqObj A) (α := fun (i : ShelfModel.Sample) => DecidableEq (q4 (q9.run (q12.run i)))) idxDec q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _
                                       (fun i => q2 (q9.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q9) q12) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => DecidableEq ρ.2) _ _ q15 :);
                                       have q34 := (fun (q17 : Reidx q12.stage) (q18 : (i : ShelfModel.Sample) → DecidableEq (q2 (q9.run (q12.run (q17.run i))))) (q19 : Rep q17.stage (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) =>
                                       DecidableEq (q2 (q9.run (q12.run (q17.run i))))) idxDec q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q9.run (q12.run (q17.run i))))
                                       (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q12) q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q4
                                       (q9.run (q12.run (q17.run i)))) q20 (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q12) q17) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP S A) _ x _ (fun i => q10 (q12.run
                                       (q17.run i))) q21 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q10 q11 q12) q17) :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ q23 _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
                                       (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ A _ _ (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q12) q17)) (@Rep.reidx _ _ _ _ q13 q14 q17)) :);
                                       have q25 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 ℤ) (zMat A) _ 1 _ (fun i => 1) q22 q24 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpInf._proof_1 S A x 1) _ q25 :);
                                       have q28 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ q18 q20 q19 :); have q29 := (Transfer.tr_eq _ _ (hpInf x 1) _ _ _ q26
                                       (Transfer.Prog.rep_read _ _ _ _ _ q27 _ q28) :); have q32 := (fun (q30 : ShelfModel.Sample) => @q0 (q2 (q9.run (q12.run (q17.run q30)))) (q4 (q9.run (q12.run (q17.run q30)))) (q10 (q12.run
                                       (q17.run q30))) (q13 (q17.run q30)) (q18 q30) :); (Transfer.doneBase q17.stage _ (Transfer.finish _ _ q29 q32) :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ q16 q34 :) :); (Transfer.discharge _ _
                                       (DecEqObj A) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ A _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ A q4 q5 q9))) q35 :) :);
                                       (Transfer.discharge _ _ (HP S A) _ _ q8 q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q38 :) :);
                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q40 :)
                                     exact Transfer.doneClose _ _ q42); rename_i qc1 qc0; clear S A qc1 focus qc0 b ok h x add mul; intro S A x capture capture); exact x.vary_one
  constructor
  · intro P hp; apply h.cheap
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 := zHt (hpInf x P)
     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
     let q7 := Tropic.Step.one q6
     have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
     let q11 := Tropic.Op.sub q6 q3 (zHt P)
     let q12 : (Tropic.Basis q6) := { base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => zHt P) fun h => q11) }
     have q13 := @zHt_inf _ _ (@instHFiniteOfHIdx S qi1) (@instHFiniteOfHIdx A qi2) x P
     have q14 := @Iff.mp _ (Tropic.Good q6 true true q11) (Tropic.Op.leSub q6 q3 (zHt P)) q13
     have q15 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro q6 q12 3 q11 7 rfl rfl) q14
     let q21 := Tropic.Step.two q6
     have q29 := Tropic.checked q6 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
     have q31 := fun (q1 : ¬Grow 2 q3 1) => have q22 := (fun (q19 : Tropic.Good q6 true true q3) => have q20 := (Tropic.Step.sign_zero q6 q3 (@zHt_nonneg S (hpInf x P)) q19 :); (Tropic.Step.cmp_z q6 q21 q3 q7 q1 q20 :) :); have q24 := (fun
       (q10 : ¬Tropic.Promo q6 true q3 (zHt P)) => have q16 := (Tropic.Lin.ofNotPromo q6 q12 q3 true (zHt P) (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.spot_intro q6 q12 2 (zHt P) 7 rfl rfl) q10 :); have q17 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q16 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) q15 :); have q18 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ q3 _ (@Tropic.Lin.radd q6 _ _ _
       (@Tropic.spot_intro q6 _ 3 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 2 _ 7 rfl rfl) q3 _ (@Tropic.spot_intro q6 _ 1 q3 7 rfl rfl) (@Tropic.Op.subRow q6 q3 _))) _ q17 :); (Tropic.Lin.finish q6 q12 true q3 true (Tropic.Pack.spot
       (Nat.pow 7 1)) (@Tropic.spot_intro q6 _ 1 q3 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q18 0 (@Tropic.checked q6 q12 _ 7 rfl rfl) q22 :) :); have q25 := (Tropic.Step.promo_cmp _ _ _ _
       (Classical.byContradiction q24) :); have q26 := (Tropic.Step.cmp_link _ q21 _ _ q25 (Tropic.Step.cmp_z q6 q21 q3 q7 q1) :); have q27 := (Tropic.Mag.weak _ _ _ q21 _ _ (Tropic.spot_intro q6 q12 2 (zHt P) 7 rfl rfl) _ _
       (Tropic.spot_intro q6 q12 0 q7 7 rfl rfl) hp q26 (Tropic.Mag.rootMark q6 q21) :); have q28 := (Tropic.Mag.weak _ _ _ q21 _ _ (Tropic.spot_intro q6 q12 1 q3 7 rfl rfl) _ _ (Tropic.spot_intro q6 q12 2 (zHt P) 7 rfl rfl) q25
       (Tropic.Step.cmp_z q6 q21 q3 q7 q1) (Tropic.Mag.rootMark q6 q21) :); have q30 := (Tropic.Mag.forceOut _ _ _ q21 _ _ (Tropic.spot_intro q6 q12 0 q7 7 rfl rfl) _ _ (Tropic.spot_intro q6 q12 1 q3 7 rfl rfl) q1 q9 _
       (Tropic.Mag.plus _ _ _ _ q27 _ q28) q29 :); (Tropic.Mag.finish _ _ q30 :)
     exact Classical.byContradiction q31)
  · intro P Q hp hq; simp only [focus_seat, add]; exact h.add hp hq
  · intro P Q hp hq; simp only [focus_seat, mul]; exact h.mul hp hq
  · rw [focus_seat,one,h.one]
  · intro P Q hp hq pq qp
    exact Covers.mount h hp hq (by rw [← mul,pq,one]) (by rw [← mul,qp,one])

lemma Fueled.focus [HIdx A] {b : Board S X} (h : b.Fueled)
    (x : HP S A) : (b.focus x).Fueled :=
  ⟨(h.toCovers.focus x).weaken LoadsMat.of_limited (fun hp => hp.inf x)⟩

end Board
end OAI.NumberTheory.RankCircuits.Pas
