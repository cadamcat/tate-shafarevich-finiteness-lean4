-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Pack.Residue
public import OAI.NumberTheory.RankCircuits.Pas.Board.Mask

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA HX

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X : C.Obj} {s : Obs G}
variable {S A : Obj.{0}}

lemma hrotate_symm (σ : HPerm S) (f : S ⟶ᵢ A) :
    hrotate σ⁻¹ (hrotate σ f) = f := by (suffices q0 : ∀ {S A : Type} (f : S → A) (σ : S ≃ S), (fun a => (fun a => f (DFunLike.coe σ a)) (DFunLike.coe (Equiv.symm σ) a)) = f from (by
                                            set_option backward.isDefEq.respectTransparency false in
                                            have q38 := fun (q1 : ShelfModel.Stage) => have q36 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                              (GermKit.U.standard Type) _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q34 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 A q4) => have q7 := (Transfer.Prog.models_push _
                                              (fun ρ => Type) (GermKit.U.standard Type) _ A _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q33 := (fun (q9 : Reidx q1)
                                              (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → q4 (q9.run i)) (q11 : Rep q9.stage f q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i =>
                                              q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q9.run i)) q12
                                              (Rep.reidx q3 q9) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q13 :); have q32 := (fun (q15 : Reidx q9.stage) (q16 : (i : ShelfModel.Sample) → q2 (q9.run
                                              (q15.run i)) ≃ q2 (q9.run (q15.run i))) (q17 : Rep q15.stage σ q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q9.run (q15.run i)))
                                              (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q9) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q4 (q9.run
                                              (q15.run i))) q18 (Rep.reidx (Rep.reidx q5 q9) q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr S A) _ f _ (fun i => q10 (q15.run i)) q19 (Rep.reidx q11 q15) :);
                                              have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ≃ ρ.1.1.2) (HPerm S) _ σ _ q16 q20 q17 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@hrotate._proof_1 S A σ f) _ q21 :);
                                              have q23 := (@Transfer.Prog.models_push q15.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr S A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                                              (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) A) (hrotate σ f) (fun i => ⟨⟨PUnit.unit, q2 (q9.run (q15.run i))⟩, q4
                                              (q9.run (q15.run i))⟩) (fun i a => q10 (q15.run i) (DFunLike.coe (q16 i) a)) q19 q22 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@hsymm._proof_1 S S σ) _
                                              (@Transfer.Prog.models_push _ _ _ _ _ σ _ q16 (@Transfer.Prog.models_push _ _ _ _ _ S _ _ q18 (Rep.reidx (Rep.reidx q3 q9) q15)) q17) :); have q25 := (@Transfer.Prog.models_push q15.stage
                                              ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2 ≃ ρ.1.1.2) (HPerm S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr S A)
                                              (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) A)
                                              (hrotate σ f)) (σ⁻¹) (fun i => ⟨⟨⟨PUnit.unit, q2 (q9.run (q15.run i))⟩, q4 (q9.run (q15.run i))⟩, fun a => q10 (q15.run i) (DFunLike.coe (q16 i) a)⟩) (fun i => Equiv.symm (q16 i)) q23 q24 :);
                                              have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@hrotate._proof_1 S A (σ⁻¹) (hrotate σ f)) _ q25 :); have q27 := (Transfer.tr_eq _ _ (hrotate σ⁻¹ (hrotate σ f)) _ _ _ q26 (Rep.reidx q11 q15) :);
                                              have q30 := (fun (q28 : ShelfModel.Sample) => @q0 (q2 (q9.run (q15.run q28))) (q4 (q9.run (q15.run q28))) (q10 (q15.run q28)) (q16 q28) :); (Transfer.doneBase q15.stage _
                                              (Transfer.finish _ _ q27 q30) :) :); (Transfer.discharge _ _ (HPerm S) _ _ q14 q32 :) :); (Transfer.discharge _ _ (Arr S A) _ _ q8 q33 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                              (@Transfer.tr_std q1 (Type 1) Type) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q36 :)
                                            exact Transfer.doneClose _ _ q38); clear S A hrotate_symm σ f; intro S A f σ); ext; simp

lemma hsplice_twice (c : Swatch S) (f g : S ⟶ᵢ A) :
    hsplice c (hsplice c f g) (hsplice c g f) = f := by
  (suffices q0 : ∀ {S A : Type} (c : S → Bool) (f g : S → A), splice c (splice c f g) (splice c g f) = f from (by
      set_option backward.isDefEq.respectTransparency false in
      have q24 := @hsplice._proof_1 S A c (hsplice c f g) (hsplice c g f)
      have q44 := fun (q1 : ShelfModel.Stage) => have q42 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _ (fun i => Bool) q6 (@Transfer.tr_std q1 Type Bool) :);
        have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q40 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 A q4) => have q39 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2
        (q9.run i) → Bool) (q11 : Rep q9.stage c q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :);
        have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q4 (q9.run i)) q12 (Rep.reidx q5 q9) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :);
        have q38 := (fun (q15 : Reidx q9.stage) (q16 : (i : ShelfModel.Sample) → q2 (q9.run (q15.run i)) → q4 (q9.run (q15.run i))) (q17 : Rep q15.stage f q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ S _ (fun i => q2 (q9.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q9) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ A _ (fun i => q4 (q9.run (q15.run i))) q18 (Rep.reidx (Rep.reidx q5 q9) q15) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q37 := (fun (q21 : Reidx q15.stage)
        (q22 : (i : ShelfModel.Sample) → q2 (q9.run (q15.run (q21.run i))) → q4 (q9.run (q15.run (q21.run i)))) (q23 : Rep q21.stage g q22) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _
        (fun i => q2 (q9.run (q15.run (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q15) q21) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _
        (fun i => q4 (q9.run (q15.run (q21.run i)))) q25 (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q15) q21) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Bool) (Arr S (fixed Bool)) _ c _ (fun i => q10 (q15.run
        (q21.run i))) q26 (Rep.reidx (Rep.reidx q11 q15) q21) :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@hsplice._proof_1 S A c f g) _ (@Transfer.Prog.models_push _ _ _ _ _ g _ q22 (@Transfer.Prog.models_push _ _ _ _ _ f _ _ q27
        (@Rep.reidx _ _ _ f q16 q17 q21)) q23) :); have q29 := (@Transfer.Prog.models_push q21.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Bool)) (fun ρ => ρ.1.1.2 → ρ.1.2) (Arr S A) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → Bool) (Arr S (fixed Bool)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty S) A) c) (hsplice c f g) (fun i => ⟨⟨⟨PUnit.unit, q2 (q9.run (q15.run (q21.run i)))⟩, q4 (q9.run (q15.run (q21.run i)))⟩, q10 (q15.run (q21.run i))⟩) (fun i => splice (q10 (q15.run
        (q21.run i))) (q16 (q21.run i)) (q22 i)) q27 q28 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@hsplice._proof_1 S A c g f) _ (@Transfer.Prog.models_push _ _ _ _ _ f _ _ (@Transfer.Prog.models_push _ _ _ _ _ g _ q22 q27 q23)
        (@Rep.reidx _ _ _ f q16 q17 q21)) :); have q31 := (@Transfer.Prog.models_push q21.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Bool)) × (ρ.1.1.2 → ρ.1.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr S A)
        (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → Bool)) (fun ρ => ρ.1.1.2 → ρ.1.2) (Arr S A) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → Bool) (Arr S (fixed Bool))
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) A) c) (hsplice c f g)) (hsplice c g f) (fun i =>
        ⟨⟨⟨⟨PUnit.unit, q2 (q9.run (q15.run (q21.run i)))⟩, q4 (q9.run (q15.run (q21.run i)))⟩, q10 (q15.run (q21.run i))⟩, splice (q10 (q15.run (q21.run i))) (q16 (q21.run i)) (q22 i)⟩) (fun i => splice (q10 (q15.run (q21.run i))) (q22 i)
        (q16 (q21.run i))) q29 q30 :); have q32 := (Transfer.tr_eq _ _ (hsplice c (hsplice c f g) (hsplice c g f)) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q24 _ q31) (@Rep.reidx _ _ _ f q16 q17 q21) :); have q35 := (fun
        (q33 : ShelfModel.Sample) => @q0 (q2 (q9.run (q15.run (q21.run q33)))) (q4 (q9.run (q15.run (q21.run q33)))) (q10 (q15.run (q21.run q33))) (q16 (q21.run q33)) (q22 q33) :); (Transfer.doneBase q21.stage _
        (Transfer.finish _ _ q32 q35) :) :); (Transfer.discharge _ _ (Arr S A) _ _ q20 q37 :) :); (Transfer.discharge _ _ (Arr S A) _ _ q14 q38 :) :); (Transfer.discharge _ _ (Swatch S) _ _ q8 q39 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 (Type 1) Type) q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q42 :)
      exact Transfer.doneClose _ _ q44); clear S A hsplice_twice c f g; intro S A c f g); funext i; cases h : c i <;> simp [splice,h]

variable [HIdx S]

lemma fits_hrotate (σ : HPerm S) (f : S ⟶ᵢ A) :
    Fits (zRot σ) f (hrotate σ f) := by
  (suffices q0 : ∀ {x6 : Type}, ∀ (x7 : x6 ≃ x6), ∀ (capture : DecidableEq x6), ∀ {x9 : Type}, ∀ (x10 : x6 → x9), ∀ (i : x6), ∀ (j : x6), (@Not (@Eq ℤ (DFunLike.coe Matrix.of (fun s t => if DFunLike.coe x7 s = t then 1 else 0) i j)
     (@OfNat.ofNat ℤ (nat_lit 0) Zero.toOfNat0))) → x10 j = (fun a => x10 (DFunLike.coe x7 a)) i from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q68 := fun (q1 : ShelfModel.Stage) => have q66 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q5 :); have q65 := (fun
        (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) ≃ q2 (q7.run i)) (q9 : Rep q7.stage σ q8) => have q63 := (fun (q10 : Reidx q7.stage) (q11 : (i : ShelfModel.Sample) → DecidableEq (q2 (q7.run (q10.run i))))
        (q12 : Rep q10.stage (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q7.run (q10.run i)))) idxDec q11) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2
        (q7.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q7) q10) :); have q61 := (fun (q13 : ShelfModel.Sample → Type) (q14 : Rep q10.stage A q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ A _ q13 q15 q14 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :); have q60 := (fun (q18 : Reidx q10.stage) (q19 : (i : ShelfModel.Sample) → q2 (q7.run (q10.run
        (q18.run i))) → q13 (q18.run i)) (q20 : Rep q18.stage f q19) => have q54 := (fun (q21 : NSA.Obj.El S) (q22 : Reidx q18.stage) (q23 : (i : ShelfModel.Sample) → q2 (q7.run (q10.run (q18.run (q22.run i)))))
        (q24 : Rep q22.stage q21 q23) => have q25 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q10) q18) q22 :); have q52 := (fun (q26 : NSA.Obj.El S) (q27 : Reidx q22.stage) (q28 : (i : ShelfModel.Sample) → q2 (q7.run (q10.run
        (q18.run (q22.run (q27.run i)))))) (q29 : Rep q27.stage q26 q28) => have q30 := (Rep.reidx (@Rep.reidx _ _ _ σ _ (@Rep.reidx _ _ _ σ _ (@Rep.reidx _ _ _ σ q8 q9 q10) q18) q22) q27 :); have q31 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q10.run (q18.run (q22.run (q27.run i)))))) (@Transfer.Prog.models_empty q27.stage) (@Rep.reidx _ _ _ S _ q25 q27) :); have q32 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2 ≃ ρ.2) (HPerm S) _ σ _ (fun i => q8 (q10.run (q18.run (q22.run (q27.run i))))) q31 q30 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj S) _ idxDec _ (fun i => q11 (q18.run (q22.run
        (q27.run i)))) q32 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q11 q12 q18) q22) q27) :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@zRot._proof_1 S qi1 σ) _ q33 :); have q35 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q10.run (q18.run (q22.run (q27.run i)))))) q31 (@Rep.reidx _ _ _ S _ q25 q27) :); have q36 := (@Transfer.Prog.models_push q27.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ℤ) (HMatrix S S ℤ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty S) S) (zRot σ) (fun i => ⟨⟨PUnit.unit, q2 (q7.run (q10.run (q18.run (q22.run (q27.run i)))))⟩, q2 (q7.run (q10.run (q18.run (q22.run (q27.run i)))))⟩) (fun i => DFunLike.coe Matrix.of
        fun s t => if DFunLike.coe (q8 (q10.run (q18.run (q22.run (q27.run i))))) s = t then 1 else 0) q35 q34 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q21 _ (fun i => q23 (q27.run i)) q36
        (@Rep.reidx _ S _ q21 q23 q24 q27) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q26 _ q28 q37 q29 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMatrix.entry._proof_1 S S ℤ (zRot σ) q21 q26) _ q38 :);
        have q40 := (Transfer.tr_eq _ _ (HMatrix.entry (zRot σ) q21 q26) _ _ _ q39 (@Transfer.tr_std q27.stage ℤ 0) :); have q41 := (Rep.reidx (Rep.reidx (Rep.reidx q14 q18) q22) q27 :); have q42 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ A _ (fun i => q13 (q18.run (q22.run (q27.run i)))) q31 q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr S A) _ f _ (fun i => q19 (q22.run (q27.run i))) q42
        (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q19 q20 q22) q27) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q26 _ q28 q43 q29 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 S A f q26) _ q44 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@hrotate._proof_1 S A σ f) _ (@Transfer.Prog.models_push _ _ _ _ _ σ _ _ q43 q30) :); have q47 := (@Transfer.Prog.models_push q27.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr S A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty S) A) (hrotate σ f) (fun i => ⟨⟨PUnit.unit, q2 (q7.run (q10.run (q18.run (q22.run (q27.run i)))))⟩, q13 (q18.run (q22.run (q27.run i)))⟩) (fun i a => q19 (q22.run (q27.run i))
        (DFunLike.coe (q8 (q10.run (q18.run (q22.run (q27.run i))))) a)) q42 q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q21 _ (fun i => q23 (q27.run i)) q47 (@Rep.reidx _ S _ q21 q23 q24 q27) :);
        have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S A (hrotate σ f) q21) _ q48 :); have q50 := (Transfer.tr_eq _ _ (ieval f q26) (ieval (hrotate σ f) q21) _ _ q45 q49 :); (Transfer.tr_arrow _ _ _ _
        (Transfer.tr_not _ _ q40) q50 :) :); (Transfer.tr_all _ _ (fun j => HMatrix.entry (zRot σ) q21 j ≠ 0 → ieval f j = ieval (hrotate σ f) q21) (fun (i : ShelfModel.Sample) (j : q2 (q7.run (q10.run (q18.run (q22.run i))))) =>
        ¬DFunLike.coe (F := (q2 (q7.run (q10.run (q18.run (q22.run i)))) → q2 (q7.run (q10.run (q18.run (q22.run i)))) → ℤ) ≃ Matrix (q2 (q7.run (q10.run (q18.run (q22.run i))))) (q2 (q7.run (q10.run (q18.run (q22.run i))))) ℤ) (β := fun
        (x : q2 (q7.run (q10.run (q18.run (q22.run i)))) → q2 (q7.run (q10.run (q18.run (q22.run i)))) → ℤ) => Matrix (q2 (q7.run (q10.run (q18.run (q22.run i))))) (q2 (q7.run (q10.run (q18.run (q22.run i))))) ℤ) Matrix.of (fun (s t : q2
        (q7.run (q10.run (q18.run (q22.run i))))) => if DFunLike.coe (F := q2 (q7.run (q10.run (q18.run (q22.run i)))) ≃ q2 (q7.run (q10.run (q18.run (q22.run i))))) (β := fun (x : q2 (q7.run (q10.run (q18.run (q22.run i))))) => q2 (q7.run
        (q10.run (q18.run (q22.run i))))) (q8 (q10.run (q18.run (q22.run i)))) s = t then OfNat.ofNat (nat_lit 1) else OfNat.ofNat (nat_lit 0)) (q23 i) j = OfNat.ofNat (nat_lit 0) → q19 (q22.run i) j = q19 (q22.run i) (DFunLike.coe (F := q2
        (q7.run (q10.run (q18.run (q22.run i)))) ≃ q2 (q7.run (q10.run (q18.run (q22.run i))))) (β := fun (x : q2 (q7.run (q10.run (q18.run (q22.run i))))) => q2 (q7.run (q10.run (q18.run (q22.run i))))) (q8 (q10.run (q18.run (q22.run i))))
        (q23 i))) q25 q52 :) :); have q55 := (Transfer.tr_all _ _ (fun i => ∀ (j : NSA.Obj.El S), HMatrix.entry (zRot σ) i j ≠ 0 → ieval f j = ieval (hrotate σ f) i) (fun (i : ShelfModel.Sample) (i_1 : q2 (q7.run (q10.run (q18.run i)))) =>
        ∀ (j : q2 (q7.run (q10.run (q18.run i)))), ¬DFunLike.coe (F := (q2 (q7.run (q10.run (q18.run i))) → q2 (q7.run (q10.run (q18.run i))) → ℤ) ≃ Matrix (q2 (q7.run (q10.run (q18.run i)))) (q2 (q7.run (q10.run (q18.run i)))) ℤ) (β := fun
        (x : q2 (q7.run (q10.run (q18.run i))) → q2 (q7.run (q10.run (q18.run i))) → ℤ) => Matrix (q2 (q7.run (q10.run (q18.run i)))) (q2 (q7.run (q10.run (q18.run i)))) ℤ) Matrix.of (fun (s t : q2 (q7.run (q10.run (q18.run i)))) =>
        if DFunLike.coe (F := q2 (q7.run (q10.run (q18.run i))) ≃ q2 (q7.run (q10.run (q18.run i)))) (β := fun (x : q2 (q7.run (q10.run (q18.run i)))) => q2 (q7.run (q10.run (q18.run i)))) (q8 (q10.run (q18.run i))) s = t then OfNat.ofNat
        (nat_lit 1) else OfNat.ofNat (nat_lit 0)) i_1 j = OfNat.ofNat (nat_lit 0) → q19 i j = q19 i (DFunLike.coe (F := q2 (q7.run (q10.run (q18.run i))) ≃ q2 (q7.run (q10.run (q18.run i)))) (β := fun (x : q2 (q7.run (q10.run
        (q18.run i)))) => q2 (q7.run (q10.run (q18.run i)))) (q8 (q10.run (q18.run i))) i_1)) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q10) q18) q54 :); have q58 := (fun (q56 : ShelfModel.Sample) => @q0 (q2 (q7.run (q10.run (q18.run q56))))
        (q8 (q10.run (q18.run q56))) (q11 (q18.run q56)) (q13 (q18.run q56)) (q19 q56) :); have q59 := (Transfer.finish (Fits (zRot σ) f (hrotate σ f)) _ q55 q58 :); (Transfer.doneBase q18.stage _ q59 :) :); (Transfer.discharge _ _
        (Arr S A) _ _ q17 q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage (Type 1) Type) q61 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ S q2 q3 q7))) q63 :) :); (Transfer.discharge _ _ (HPerm S) _ _ q6 q65 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q66 :)
      exact Transfer.doneClose _ _ q68); rename_i qc0; clear S A qc0 fits_hrotate σ f; intro S σ capture A f)
  intro i j h; simp only [Matrix.of_apply] at h
  split at h
  · subst j; rfl
  · contradiction

lemma fits_splice (c : Swatch S) (f g : S ⟶ᵢ A) :
    Fits (zMask c) g (hsplice c f g) := by
  apply fits_mask; intro i h; rw [hsplice_apply, if_pos h]

lemma fits_toggle (c : Swatch S) (f g : S ⟶ᵢ A) :
    Fits (zMask (toggle c)) f (hsplice c f g) := by
  apply fits_mask; intro i h; rw [hsplice_apply, if_neg]
  (suffices q0 : ∀ {S : Type} (c : S → Bool) (i : S), (fun s => !c s) i = true → ¬c i = true from (by
      set_option backward.isDefEq.respectTransparency false in
      have q37 := fun (q1 : ShelfModel.Stage) => have q35 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _ (fun i => Bool) q4 (@Transfer.tr_std q1 Type Bool) :);
        have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q34 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → Bool) (q9 : Rep q7.stage c q8) => have q32 := (fun (q10 : Reidx q7.stage)
        (q11 : (i : ShelfModel.Sample) → q2 (q7.run (q10.run i))) (q12 : Rep q10.stage i q11) => have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@toggle._proof_1 S c) _ (@Transfer.Prog.models_push _ _ _ _ _ c _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ S _ (Rep.reidx q3 q7) q10)) (@Rep.reidx _ _ _ c q8 q9 q10)) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q7) q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
        (fixed Bool) _ (fun i => Bool) q14 (@Transfer.tr_std q10.stage Type Bool) :); have q16 := (@Transfer.Prog.models_push q10.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr S (fixed Bool)) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) (fixed Bool)) (toggle c) (fun i => ⟨⟨PUnit.unit, q2 (q7.run
        (q10.run i))⟩, Bool⟩) (fun i s => !q8 (q10.run i) s) q15 q13 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ i _ q11 q16 q12 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S (fixed Bool)
        (toggle c) i) _ q17 :); have q19 := (Transfer.tr_eq _ _ (ieval (toggle c) i) _ _ _ q18 (@Transfer.tr_std q10.stage Bool true) :); have q31 := (fun (q20 : Reidx q10.stage) (q21 : ∀ (i : ShelfModel.Sample), (!q8 (q10.run (q20.run i))
        (q11 (q20.run i))) = true) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q10.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q7) q10) q20) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _ (fun i => Bool) q22 (@Transfer.tr_std q20.stage Type Bool) :);
        have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr S (fixed Bool)) _ c _ (fun i => q8 (q10.run (q20.run i))) q23 (Rep.reidx (Rep.reidx q9 q10) q20) :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) S _ i _ (fun i => q11 (q20.run i)) q24 (Rep.reidx q12 q20) :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S (fixed Bool) c i) _ q25 :); have q27 := (Transfer.tr_eq _ _ (ieval c i) _ _ _ q26
        (@Transfer.tr_std q20.stage Bool true) :); have q29 := (fun (q28 : ShelfModel.Sample) => q0 _ _ (q21 q28) :); have q30 := (Transfer.finish _ _ (Transfer.tr_not _ _ q27) q29 :); (Transfer.doneBase q20.stage _ q30 :) :);
        (Transfer.dischargeProof _ _ _ h _ q19 q31 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q7) q32 :) :); (Transfer.discharge _ _ (Swatch S) _ _ q6 q34 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q35 :)
      exact Transfer.doneClose _ _ q37); rename_i qc0; clear S qc0 fits_toggle c f g i h; intro S c i h); simpa using h


namespace Board

def switch (b : Board S X) (c : Swatch S) : (X ×ₕ X).End :=
  ((b.mask (toggle c)).copair (b.mask c)).pair
    ((b.mask c).copair (b.mask (toggle c)))

lemma switch_apply (b : Board S X) (c : Swatch S) (v : (X ×ₕ X).El s) :
    b.switch c v =
      (b.mask (toggle c) v.fst + b.mask c v.snd).pair
        (b.mask c v.fst + b.mask (toggle c) v.snd) := by simp [switch]

namespace Covers
variable {b : Board S X} {ok} (h : b.Covers ok)
include h

lemma switch_comp (c : Swatch S) :
    (b.switch c).comp (b.switch c) = Hom.id _ := by
  have e (x : X.El ⊤) : b.mask c x + b.mask (toggle c) x = x := by
    rw [← Hom.add_apply,h.mask_add_toggle,Hom.one_apply]
  apply Hom.ext
  intro v
  rw [Hom.comp_apply, switch_apply,switch_apply,Hom.id_apply]
  simp only [Obj.El.fst_pair,Obj.El.snd_pair,Hom.apply_add, ← Hom.mul_apply,
    h.toggle_mask,h.mask_toggle,h.mask_idem,Hom.zero_apply,
    add_zero,zero_add]
  rw [add_comm _ (b.mask c v.fst), e,e,Obj.El.eta]


lemma switch_twice (c : Swatch S) (v : (X ×ₕ X).El s) :
    b.switch c (b.switch c v) = v := by
  rw [← Hom.comp_apply,h.switch_comp,Hom.id_apply]

def switchIso (c : Swatch S) : (X ×ₕ X).Aut :=
  ⟨b.switch c, Hom.bijective_of_inverse _ (h.switch_twice c) (h.switch_twice c)⟩

lemma rot_inv (σ : HPerm S) :
    b.rot σ⁻¹ = (b.rot σ)⁻¹ := by
  symm; rw [inv_eq_iff_mul_eq_one]
  apply Obj.Iso.hom_injective
  rw [Obj.Iso.hom_mul,Obj.Iso.hom_one,h.rot_hom,h.rot_hom,
    ← h.mul (h.ok_rot _) (h.ok_rot _), zRot_mul_inv,h.one]


-- Exact packing at the subspace level.
theorem pack_sub [Testable S] [Nonempty S] (hl : G.Mod (hlog (hcard S)))
    {U : (S ⟶ᵢ A) → X.Sub} (hu : Legal U)
    (hc : ∀ ⦃P f g⦄, zHt P = 0 → Fits P f g → (b.seat P).image (U f) ≤ U g)
    (f : S ⟶ᵢ A) :
    (U f).dim = rexpect (HDist.unif S) (fun s => (U (iconst S (f s))).dim) := by
  refine pack_exact (F := fun g => (U g).dim) hl (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Obj.Sub.legal_dim J) (legal_auto X J)) (Plot.app (hu J) ‹Plot x›)) ?_ ?_ f
  · have hp (σ : HPerm S) (g : S ⟶ᵢ A) :
        (U g).dim ≤ (U (hrotate σ g)).dim := by
      rw [← (b.rot σ).dim_image (U g), h.rot_hom]
      exact Obj.Sub.dim_mono (hc (zHt_rot _) (fits_hrotate σ g))
    intro σ g
    exact le_antisymm ((hp σ⁻¹ _).trans_eq (by rw [hrotate_symm])) (hp σ g)
  · intro c
    have hp (g k : S ⟶ᵢ A) :
        (U g).dim + (U k).dim ≤
          (U (hsplice c g k)).dim + (U (hsplice c k g)).dim := by
      rw [← Obj.Sub.dim_prod, ← Obj.Sub.dim_prod,
        ← (h.switchIso c).dim_image ((U g).prod (U k))]
      apply Obj.Sub.dim_mono
      rw [Hom.image_le_iff]
      intro v hv
      change Obj.Sub.contains _ (b.switch c v)
      rw [switch_apply, Obj.Sub.mem_prod,Obj.El.fst_pair,Obj.El.snd_pair]
      rw [Obj.Sub.mem_prod] at hv

      exact ⟨Obj.Sub.add_mem _
        (Hom.image_le_iff.mp (hc (zHt_mask _) (fits_toggle c g k)) hv.1)
        (Hom.image_le_iff.mp (hc (zHt_mask _) (fits_splice c g k)) hv.2),
        Obj.Sub.add_mem _
        (Hom.image_le_iff.mp (hc (zHt_mask _) (fits_splice c k g)) hv.1)
        (Hom.image_le_iff.mp (hc (zHt_mask _) (fits_toggle c k g)) hv.2)⟩
    intro g k
    exact le_antisymm ((hp _ _).trans_eq (by rw [hsplice_twice,hsplice_twice])) (hp g k)

end Covers
end Board
end OAI.NumberTheory.RankCircuits.Pas
