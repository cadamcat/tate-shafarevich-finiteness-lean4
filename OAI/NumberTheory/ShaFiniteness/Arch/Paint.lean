-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.FS.Branch
public import OAI.NumberTheory.ShaFiniteness.Op.Power
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Paint

Archimedean spectator data: an internal matrix at each complex place.
We measure growth in units n, as for Op.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits NSA Growth NumberField

namespace OAI.NumberTheory.ShaFiniteness.Arch

abbrev Paint (D : Script) := InfinitePlace D.K → HMatrix D.S D.S ℂ

/-- Archimedean matrix of a pure operator. -/
def wet (D : Script) (f : D.R) : Paint D := fun v =>
  @Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × Matrix (delta% ρ.2) (delta% ρ.2) (MonoidAlgebra D.K Gate)) (fun ρ => Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) ℂ) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Matrix
    (delta% ρ.2) (delta% ρ.2) (MonoidAlgebra D.K Gate)) => @Matrix.map (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) D.K ℂ (@Matrix.map (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) (MonoidAlgebra D.K Gate) D.K (delta% ρ.2) (fun
    (a : MonoidAlgebra D.K Gate) => @DFunLike.coe (Gate →₀ D.K) Gate (fun x => D.K) _ a.coeff (@OfNat.ofNat Gate (nat_lit 1) (@One.toOfNat1 Gate DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne)))) (DFunLike.coe
    (InfinitePlace.embedding v))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix (delta% ρ.2) (delta% ρ.2) (MonoidAlgebra D.K Gate)) (opObj D.S D.K Gate) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty (delta% D.5)) f) (HMatrix D.S D.S ℂ) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 D.S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
         (MonoidAlgebra D.K Gate)) _ _ q5 :); have q16 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) (MonoidAlgebra D.K Gate)) (q9 : Rep q7.stage f q8) =>
         have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ =>
         Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q7.run i)) q10 (Rep.reidx q3 q7) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate))
         (opObj D.S D.K Gate) _ f _ q8 q13 q9 :); have q15 := (@Transfer.Prog.fits q7.stage ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℂ) (fun ρ => Matrix.map (Matrix.map ρ.2
         fun a => DFunLike.coe a.coeff 1) (DFunLike.coe (InfinitePlace.embedding v))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) (opObj D.S D.K Gate)
         (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty D.S) f) (HMatrix D.S D.S ℂ) (fun i => ⟨⟨PUnit.unit, q2 (q7.run i)⟩, q8 i⟩) q14 q12 :); (Transfer.doneBase q7.stage _ q15 :) :);
         (Transfer.discharge _ _ (opObj D.S D.K Gate) _ _ q6 q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q18 :)
       exact Transfer.doneClose _ _ q20))

variable {D : Script}

namespace Paint

variable {S : Obj.{0}}

/-- Entry bound -/
def Lip (m : HMatrix S S ℂ) (x : ℝˢ) : Prop :=
  Transfer.Prog.readProp ((_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix (delta% ρ.2) (delta% ρ.2) ℂ) × ℝ) (fun ρ => ∀ (i j : (delta% (delta% (delta% ρ.1).1).2)), ‖(delta% (delta% ρ.1).2) i j‖ ≤ Real.exp (delta% ρ.2)) (Transfer.Prog.push
    ((ρ : (_ : PUnit.{1}) × Type) × Matrix (delta% ρ.2) (delta% ρ.2) ℂ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix (delta% ρ.2) (delta% ρ.2) ℂ) (HMatrix S S ℂ)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) m) x)

namespace Lip

variable {m m' : HMatrix S S ℂ} {x y : ℝˢ}

lemma mono (h : Lip m x) (le : x ≤ y) : Lip m y := by
  (suffices q0 : ∀ {S : Type} {m : Matrix S S ℂ} {x : ℝ}, (∀ (i j : S), ‖m i j‖ ≤ Real.exp x) → ∀ {y : ℝ}, x ≤ y → ∀ (i j : S), ‖m i j‖ ≤ Real.exp y from (by
      set_option backward.isDefEq.respectTransparency false in
      have q42 := fun (q1 : ShelfModel.Stage) => have q40 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q5 :);
        have q38 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) ℂ) (q9 : Rep q7.stage m q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _
        (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ℂ) (HMatrix S S ℂ) _ m _ q8 q12 q9 :); have q36 := (fun
        (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q7.stage x q10) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q10 q13 q11 :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ∀ (i j : ρ.1.1.2), ‖ρ.1.2 i j‖ ≤ Real.exp ρ.2) _ _ q14 :); have q35 := (fun (q16 : Reidx q7.stage) (q17 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q7.run (q16.run i))), ‖q8 (q16.run i) i_1 j‖ ≤ Real.exp (q10 (q16.run i))) =>
        have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ (fun i => q10 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q11 q16) :); have q33 := (fun (q18 : ShelfModel.Sample → ℝ)
        (q19 : Rep q16.stage y q18) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ q18 q20 q19 :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q21 :); have q32 := (fun
        (q23 : Reidx q16.stage) (q24 : ∀ (i : ShelfModel.Sample), q10 (q16.run (q23.run i)) ≤ q18 (q23.run i)) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q16.run
        (q23.run i)))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q16) q23) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ℂ) (HMatrix S S ℂ) _ m _ (fun i => q8 (q16.run
        (q23.run i))) q25 (@Rep.reidx _ _ _ m _ (@Rep.reidx _ _ _ m q8 q9 q16) q23) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ (fun i => q18 (q23.run i)) q26 (Rep.reidx q19 q23) :);
        have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.1.2), ‖ρ.1.2 i j‖ ≤ Real.exp ρ.2) _ _ q27 :); have q30 := (fun (q29 : ShelfModel.Sample) => q0 (q17 (q23.run q29)) (q24 q29) :); (Transfer.doneBase q23.stage _
        (Transfer.finish (Lip m y) _ q28 q30) :) :); (Transfer.dischargeProof _ _ _ le _ q22 q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16.stage Type ℝ) q33 :) :); (Transfer.dischargeProof _ _ _ h _ q15 q35 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type ℝ) q36 :) :); (Transfer.discharge _ _ (HMatrix S S ℂ) _ _ q6 q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q40 :)
      exact Transfer.doneClose _ _ q42); clear S m x y mono h le; intro S m x h y le)
  exact fun i j => (h i j).trans (Real.exp_le_exp.mpr le)

lemma zero : Lip (0 : HMatrix S S ℂ) x := by
  (suffices q0 : ∀ {S : Type} {x : Real} (i j : S), @LE.le Real Real.instLE (@norm Complex Complex.instNorm (@OfNat.ofNat (Matrix S S Complex) (nat_lit 0) (@Zero.toOfNat0 (Matrix S S Complex)
     (@Matrix.zero S S Complex Complex.instZero)) i j)) (Real.exp x) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q7 := @HMatrix.instZeroEl._proof_1 S S ℂ Complex.instZero
      have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ q7 _ (@Transfer.Prog.models_push q1 _ _ _ _ S _ q2 q6 q3) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ℂ)
        (HMatrix S S ℂ) _ 0 _ (fun i => 0) q6 q8 :); have q15 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 x q4) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q4 q9 q5 :);
        have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.1.2), ‖ρ.1.2 i j‖ ≤ Real.exp ρ.2) _ _ q10 :); have q13 := (fun (q12 : ShelfModel.Sample) => @q0 (q2 q12) (q4 q12) :); (Transfer.doneBase q1 _ (Transfer.finish
        (@Lip S 0 x) _ q11 q13) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q17 :)
      exact Transfer.doneClose _ _ q19); clear S x zero; intro S x); intro i j
  simp [Real.exp_nonneg]

lemma neg (h : Lip m x) : Lip (-m) x := by
  (suffices q0 : ∀ {S : Type} {m : Matrix S S ℂ} {x : ℝ}, (∀ (i j : S), ‖m i j‖ ≤ Real.exp x) → ∀ (i j : S), ‖(-m) i j‖ ≤ Real.exp x from (by
      set_option backward.isDefEq.respectTransparency false in
      have q19 := @HMatrix.instNegEl._proof_1 S S ℂ Complex.instNeg m
      have q33 := fun (q1 : ShelfModel.Stage) => have q31 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q5 :);
        have q29 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) ℂ) (q9 : Rep q7.stage m q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _
        (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ℂ) (HMatrix S S ℂ) _ m _ q8 q12 q9 :); have q27 := (fun
        (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q7.stage x q10) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q10 q13 q11 :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ∀ (i j : ρ.1.1.2), ‖ρ.1.2 i j‖ ≤ Real.exp ρ.2) _ _ q14 :); have q26 := (fun (q16 : Reidx q7.stage) (q17 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q7.run (q16.run i))), ‖q8 (q16.run i) i_1 j‖ ≤ Real.exp (q10 (q16.run i))) =>
        have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q3 q7) q16) :);
        have q20 := (Transfer.Prog.rep_read _ _ _ _ _ q19 _ (@Transfer.Prog.models_push _ _ _ _ _ m _ _ (@Transfer.Prog.models_push _ _ _ _ _ S _ _ q18 (Rep.reidx (Rep.reidx q3 q7) q16)) (@Rep.reidx _ _ _ m q8 q9 q16)) :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ℂ) (HMatrix S S ℂ) _ (-m) _ (fun i => -q8 (q16.run i)) q18 q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ (fun i => q10
        (q16.run i)) q21 (Rep.reidx q11 q16) :); have q23 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.1.2), ‖ρ.1.2 i j‖ ≤ Real.exp ρ.2) _ _ q22 :); have q25 := (Transfer.finish (Lip (-m) x) _ q23 (fun (q24 : ShelfModel.Sample) =>
        q0 (q17 q24)) :); (Transfer.doneBase q16.stage _ q25 :) :); (Transfer.dischargeProof _ _ _ h _ q15 q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type ℝ) q27 :) :); (Transfer.discharge _ _
        (HMatrix S S ℂ) _ _ q6 q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q31 :)
      exact Transfer.doneClose _ _ q33); clear S m x neg h; intro S m x h)
  simpa

lemma add (h : Lip m x) (k : Lip m' x) : Lip (m + m') (x+1) := by
  (suffices q0 : ∀ {S : Type} {m : Matrix S S ℂ} {x : ℝ}, (∀ (i j : S), ‖m i j‖ ≤ Real.exp x) → ∀ {m' : Matrix S S ℂ}, (∀ (i j : S), ‖m' i j‖ ≤ Real.exp x) → ∀ (i j : S), ‖(m + m') i j‖ ≤ Real.exp (x + 1) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q11 := HMatrix S S ℂ
      have q32 := @HMatrix.instAddEl._proof_1 S S ℂ Complex.instAdd m m'
      have q54 := fun (q1 : ShelfModel.Stage) => have q52 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 q5 q3 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q6 :); have q51 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Matrix
        (q2 (q8.run i)) (q2 (q8.run i)) ℂ) (q10 : Rep q8.stage m q9) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :);
        have q15 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ℂ) q11 _ m _ q9 q14 q10 :); have q49 := (fun (q12 : ShelfModel.Sample → ℝ) (q13 : Rep q8.stage x q12) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ x _ q12 q15 q13 :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.1.2), ‖ρ.1.2 i j‖ ≤ Real.exp ρ.2) _ _ q16 :); have q48 := (fun (q18 : Reidx q8.stage) (q19 : ∀ (i : ShelfModel.Sample) (i_1 j : q2
        (q8.run (q18.run i))), ‖q9 (q18.run i) i_1 j‖ ≤ Real.exp (q12 (q18.run i))) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx
        (Rep.reidx q3 q8) q18) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q18.run i))) q20 (Rep.reidx (Rep.reidx q3 q8) q18) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.2 ρ.2 ℂ) _ _ q21 :); have q47 := (fun (q23 : Reidx q18.stage) (q24 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run (q18.run (q23.run i)))) (q2 (q8.run (q18.run (q23.run i)))) ℂ) (q25 : Rep q23.stage m' q24) =>
        have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q18.run (q23.run i)))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q18) q23) :);
        have q27 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ℂ) q11 _ m' _ q24 q26 q25 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ (fun i => q12 (q18.run (q23.run i))) q27 (Rep.reidx
        (Rep.reidx q13 q18) q23) :); have q29 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.1.2), ‖ρ.1.2 i j‖ ≤ Real.exp ρ.2) _ _ q28 :); have q46 := (fun (q30 : Reidx q23.stage) (q31 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q8.run
        (q18.run (q23.run (q30.run i))))), ‖q24 (q30.run i) i_1 j‖ ≤ Real.exp (q12 (q18.run (q23.run (q30.run i))))) => have q33 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q18) q23) q30 :);
        have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q18.run (q23.run (q30.run i))))) (@Transfer.Prog.models_empty q30.stage) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ S _ (fun i => q2 (q8.run (q18.run (q23.run (q30.run i))))) q34 q33 :); have q36 := (Rep.reidx (@Rep.reidx _ q11 _ m _ (@Rep.reidx _ q11 _ m q9 q10 q18) q23) q30 :); have q37 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.2 ρ.2 ℂ) q11 _ m _ (fun i => q9 (q18.run (q23.run (q30.run i)))) q35 q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ℂ) q11 _ m' _ (fun i => q24 (q30.run i)) q37
        (@Rep.reidx _ q11 _ m' q24 q25 q30) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ℂ) q11 _ (m + m') _ (fun i => q9 (q18.run (q23.run (q30.run i))) + q24 (q30.run i)) q34
        (Transfer.Prog.rep_read _ _ _ _ _ q32 _ q38) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd x 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ x _ _ (@Transfer.Prog.models_empty q30.stage) (@Rep.reidx _ _ _ x _ (Rep.reidx (Rep.reidx q13 q18) q23) q30)) (@Transfer.tr_std _ ℝ _)) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
        (x + 1) _ (fun i => q12 (q18.run (q23.run (q30.run i))) + 1) q39 q40 :); have q42 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.1.2), ‖ρ.1.2 i j‖ ≤ Real.exp ρ.2) _ _ q41 :); have q44 := (fun (q43 : ShelfModel.Sample) => q0
        (q19 (q23.run (q30.run q43))) (q31 q43) :); (Transfer.doneBase q30.stage _ (Transfer.finish (Lip (m + m') (x + 1)) _ q42 q44) :) :); (Transfer.dischargeProof _ _ _ k _ q29 q46 :) :); (Transfer.discharge _ _ q11 _ _ q22 q47 :) :);
        (Transfer.dischargeProof _ _ _ h _ q17 q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage Type ℝ) q49 :) :); (Transfer.discharge _ _ q11 _ _ q7 q51 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q52 :)
      exact Transfer.doneClose _ _ q54); clear S m m' x add h k; intro S m x h m' k)
  intro i j

  refine (norm_add_le ..).trans ((add_le_add (h i j) (k i j)).trans ?_)
  rw [Real.exp_add, ← mul_two]
  gcongr
  linarith [Real.add_one_le_exp 1]

lemma mul [HIdx S] [ne : Nonempty S] (h : Lip m x) (k : Lip m' y) :
    Lip (m * m') (x + y + hlog (hcard S)) := by
  (suffices q0 : ∀ {x10 : Type}, ∀ {x11 : Matrix x10 x10 ℂ}, ∀ {x12 : ℝ}, (∀ (i j : x10), ‖x11 i j‖ ≤ Real.exp x12) → ∀ {x14 : Matrix x10 x10 ℂ}, ∀ {x15 : ℝ}, (∀ (i j : x10), ‖x14 i j‖ ≤ Real.exp x15) → ∀ [x17 : Nonempty x10], ∀ (capture : Fintype x10), ∀ (i : x10), ∀ (j : x10), @LE.le ℝ _
     (@norm ℂ _ (@HMul.hMul (Matrix x10 x10 ℂ) (Matrix x10 x10 ℂ) (Matrix x10 x10 ℂ) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x10 x10 x10 ℂ _ instDistribOfSemiring.toMul Complex.instSemiring.toAddCommMonoid) x11 x14 i j)) (Real.exp
     (x12 + x15 + Real.log (Nat.cast (Nat.card x10)))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := GermKit.U.standard Type
      let q11 := HMatrix S S ℂ
      let q14 := fixed ℝ
      have q43 := @HMatrix.mul._proof_1 S S S ℂ Complex.instSemiring qi1 m m'
      let q51 := hlog (hnatCast (hcard S))
      have q84 := fun (q1 : ShelfModel.Stage) => have q82 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 q5 q3 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q6 :); have q81 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Matrix
        (q2 (q8.run i)) (q2 (q8.run i)) ℂ) (q10 : Rep q8.stage m q9) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :);
        have q16 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ℂ) q11 _ m _ q9 q15 q10 :); have q79 := (fun (q12 : ShelfModel.Sample → ℝ) (q13 : Rep q8.stage x q12) => have q17 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q14 _ x _ q12 q16 q13 :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.1.2), ‖ρ.1.2 i j‖ ≤ Real.exp ρ.2) _ _ q17 :); have q78 := (fun (q19 : Reidx q8.stage) (q20 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q8.run
        (q19.run i))), ‖q9 (q19.run i) i_1 j‖ ≤ Real.exp (q12 (q19.run i))) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx
        (Rep.reidx q3 q8) q19) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q19.run i))) q21 (Rep.reidx (Rep.reidx q3 q8) q19) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.2 ρ.2 ℂ) _ _ q22 :); have q77 := (fun (q24 : Reidx q19.stage) (q25 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run (q19.run (q24.run i)))) (q2 (q8.run (q19.run (q24.run i)))) ℂ) (q26 : Rep q24.stage m' q25) =>
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q19.run (q24.run i)))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q19) q24) :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ℂ) q11 _ m' _ q25 q29 q26 :); have q75 := (fun (q27 : ShelfModel.Sample → ℝ) (q28 : Rep q24.stage y q27) => have q31 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q14 _ y _ q27 q30 q28 :); have q32 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.1.2), ‖ρ.1.2 i j‖ ≤ Real.exp ρ.2) _ _ q31 :); have q74 := (fun (q33 : Reidx q24.stage) (q34 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q8.run
        (q19.run (q24.run (q33.run i))))), ‖q25 (q33.run i) i_1 j‖ ≤ Real.exp (q27 (q33.run i))) => have q52 := (Rep.reidx (Rep.reidx (Rep.reidx q13 q19) q24) q33 :); have q72 := (fun (q35 : Reidx q33.stage)
        (q36 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q8.run (q19.run (q24.run (q33.run (q35.run i))))))) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q19.run (q24.run (q33.run
        (q35.run i)))))) (@Transfer.Prog.models_empty q35.stage) (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q19) q24) q33) q35) :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fintype ρ.2) _ _ q37 :); have q47 := (Rep.reidx (@Rep.reidx _ q11 _ m _ (@Rep.reidx _ q11 _ m _ (@Rep.reidx _ q11 _ m q9 q10 q19) q24) q33) q35 :); have q71 := (fun (q39 : Reidx q35.stage) (q40 : (i : ShelfModel.Sample) → Fintype
        (q2 (q8.run (q19.run (q24.run (q33.run (q35.run (q39.run i)))))))) (q41 : Rep q39.stage (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q8.run (q19.run (q24.run (q33.run (q35.run (q39.run i)))))))) idxFin q40) =>
        have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q19.run (q24.run (q33.run (q35.run (q39.run i))))))) (@Transfer.Prog.models_empty q39.stage) (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _
        (@Rep.reidx _ q4 _ S _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q19) q24) q33) q35) q39) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q19.run (q24.run (q33.run (q35.run
        (q39.run i))))))) q42 (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q19) q24) q33) q35) q39) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _
        (fun i => q2 (q8.run (q19.run (q24.run (q33.run (q35.run (q39.run i))))))) q44 (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q19) q24) q33) q35) q39) :);
        have q46 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj S) _ idxFin _ q40 q45 q41 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℂ) q11 _ m _ (fun i => q9 (q19.run (q24.run
        (q33.run (q35.run (q39.run i)))))) q46 (Rep.reidx q47 q39) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℂ) q11 _ m' _ (fun i => q25 (q33.run (q35.run (q39.run i)))) q48 (@Rep.reidx _ q11 _ m' _
        (@Rep.reidx _ q11 _ m' _ (@Rep.reidx _ q11 _ m' q25 q26 q33) q35) q39) :); have q50 := (@Transfer.Prog.models_push q39.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 ℂ) q11 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty S) (m * m') (fun i => ⟨PUnit.unit, q2 (q8.run (q19.run (q24.run (q33.run (q35.run (q39.run i))))))⟩) (fun i => q9 (q19.run (q24.run (q33.run (q35.run (q39.run i))))) * q25 (q33.run (q35.run
        (q39.run i)))) q42 (Transfer.Prog.rep_read _ _ _ _ _ q43 _ q49) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ x _ (fun i => q12 (q19.run (q24.run (q33.run (q35.run (q39.run i))))))
        (@Transfer.Prog.models_empty q39.stage) (Rep.reidx (Rep.reidx q52 q35) q39) :); have q54 := (Rep.reidx (Rep.reidx (Rep.reidx q28 q33) q35) q39 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ y _ (fun i => q27
        (q33.run (q35.run (q39.run i)))) q53 q54 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd x y) _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ (x + y) _ (fun i => q12
        (q19.run (q24.run (q33.run (q35.run (q39.run i))))) + q27 (q33.run (q35.run (q39.run i)))) (@Transfer.Prog.models_empty q39.stage) q56 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 S) _ q42 :);
        have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard S) _ (fun i => Nat.card (q2 (q8.run (q19.run (q24.run (q33.run (q35.run (q39.run i)))))))) (@Transfer.Prog.models_empty q39.stage) q58 :);
        have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard S)) _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ (hnatCast (hcard S)) _ (fun i => Nat.cast (Nat.card (q2 (q8.run
        (q19.run (q24.run (q33.run (q35.run (q39.run i))))))))) (@Transfer.Prog.models_empty q39.stage) q60 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (hnatCast (hcard S))) _ q61 :);
        have q63 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ q51 _ (fun i => Real.log (Nat.cast (Nat.card (q2 (q8.run (q19.run (q24.run (q33.run (q35.run (q39.run i)))))))))) q57 q62 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instAddHy._proof_1 ℝ Real.instAdd (x + y) q51) _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ (x + y + q51) _ (fun i => q12 (q19.run (q24.run (q33.run (q35.run (q39.run i))))) + q27 (q33.run (q35.run
        (q39.run i))) + Real.log (Nat.cast (Nat.card (q2 (q8.run (q19.run (q24.run (q33.run (q35.run (q39.run i)))))))))) q50 q64 :); have q66 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ∀ (i j : ρ.1.1.2), ‖ρ.1.2 i j‖ ≤ Real.exp ρ.2) _ _ q65 :); have q69 := (fun (q67 : ShelfModel.Sample) => @q0 _ _ _ (q20 (q24.run (q33.run (q35.run (q39.run q67))))) _ _ (q34 (q35.run (q39.run q67))) (q36 (q39.run q67)) (q40 q67) :);
        have q70 := (Transfer.finish (Lip (m * m') (x + y + q51)) _ q66 q69 :); (Transfer.doneBase q39.stage _ q70 :) :); (Transfer.discharge _ _ (FintObj S) _ _ q38 q71 :) :); (Transfer.dischargeProof _ _ _ ne _
        (@Transfer.tr_nonempty _ S _ (@Rep.reidx _ q4 _ S _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q19) q24) q33)) q72 :) :); (Transfer.dischargeProof _ _ _ k _ q32 q74 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q24.stage Type ℝ) q75 :) :); (Transfer.discharge _ _ q11 _ _ q23 q77 :) :); (Transfer.dischargeProof _ _ _ h _ q18 q78 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage Type ℝ) q79 :) :);
        (Transfer.discharge _ _ q11 _ _ q7 q81 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q82 :)
      exact Transfer.doneClose _ _ q84); rename_i qc0; clear S m m' x y mul qc0 ne h k; intro S m x h m' y k ne capture)
  intro i j
  rw [Matrix.mul_apply, Real.exp_add, Real.exp_add, Real.exp_log (by exact_mod_cast Nat.card_pos)]
  refine (norm_sum_le ..).trans ?_
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  simp_rw [norm_mul]
  gcongr
  · exact h ..
  · exact k ..

end Lip

/-- Upper growth at all places. -/
def Rate (M : Paint D) (c : ℝ) : Prop :=
  ∀ v, ∃ x, Lip (M v) x ∧ HasSt (x/D.n) c

lemma st_std (D : Script) (c : ℝ) : HasSt ((D.n * std c)/D.n) c := by
  rw [mul_comm, mul_div_cancel_right₀ _ (Op.cast_pos (Fits.large D.S)).ne']
  exact .of_std c

namespace Rate

variable {c d : ℝ} {M N : Paint D}

lemma zero : Rate (0 : Paint D) c := fun _ => ⟨_,Lip.zero,st_std D c⟩

lemma neg (h : Rate M c) : Rate (-M) c := by
  intro v; obtain ⟨x,hx,e⟩ := h v; exact ⟨x,hx.neg,e⟩


lemma mono (h : Rate M c) (le : c ≤ d) : Rate M d := by
  intro v
  obtain ⟨x,hx,e⟩ := h v
  refine ⟨_, hx.mono (le_max_left _ (D.n * std d)), ?_⟩
  rw [← max_div_div_right (Op.cast_nonneg _)]
  simpa [le] using e.max (st_std D d)

lemma add (h : Rate M c) (k : Rate N c) : Rate (M+N) c := by
  intro v
  obtain ⟨x,hx,e⟩ := h v
  obtain ⟨y,hy,e'⟩ := k v
  refine ⟨_, (hx.mono (le_max_left x y)).add (hy.mono (le_max_right ..)), ?_⟩
  rw [add_div, ← max_div_div_right (Op.cast_nonneg _)]
  simpa using (e.max e').add (Op.st_div_of_small (Fits.large D.S) (Fits.large D.S))

lemma sub (h : Rate M c) (k : Rate N c) : Rate (M-N) c := by
  rw [sub_eq_add_neg]; exact h.add k.neg

lemma mul (h : Rate M c) (k : Rate N d) : Rate (M*N) (c+d) := by
  intro v
  obtain ⟨x,hx,e⟩ := h v
  obtain ⟨y,hy,e'⟩ := k v
  refine ⟨_, hx.mul hy, ?_⟩
  rw [add_div, add_div]
  simpa using (e.add e').add (Op.st_div_of_small (Fits.large D.S) Fits.small)

lemma sum {ι : Type*} {f : ι → Paint D} {s : Finset ι} (h : ∀ i ∈ s, Rate (f i) c) :
    Rate (∑ i ∈ s, f i) c := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact h.1.add (ih h.2)

lemma uniform (h : Rate M c) : ∃ x, (∀ v, Lip (M v) x) ∧ HasSt (x/D.n) c := by
  choose x hx e using h
  obtain ⟨v,hv⟩ := Finite.exists_max x
  exact ⟨_, fun w => (hx w).mono (hv w),e v⟩

end Rate

end Paint

open Paint

variable (D) (f g : D.R)

@[simp] lemma wet_add : wet D (f+g) = wet D f + wet D g := by
  funext v; rw [Pi.add_apply]; unfold wet; (suffices q0 : ∀ (capture : Type) (f g : Matrix capture capture (MonoidAlgebra D.K Gate)), Matrix.map (Matrix.map (f + g) fun a => DFunLike.coe a.coeff 1) (DFunLike.coe
                                              (InfinitePlace.embedding v)) = Matrix.map (Matrix.map f fun a => DFunLike.coe a.coeff 1) (DFunLike.coe (InfinitePlace.embedding v)) + Matrix.map (Matrix.map g fun a => DFunLike.coe a.coeff 1)
                                              (DFunLike.coe (InfinitePlace.embedding v)) from (by
                                               set_option backward.isDefEq.respectTransparency false in
                                               let q4 := GermKit.U.standard Type
                                               let q11 := opObj D.S D.K Gate
                                               let q32 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty D.S
                                               let q33 := HMatrix D.S D.S ℂ
                                               have q38 := fun (q18 : ShelfModel.Stage) => have q36 := (fun (q19 : ShelfModel.Sample → Type) (q20 : Rep q18 D.S q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ q19
                                                 (@Transfer.Prog.models_empty q18) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ q19 q21 q20 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                 Matrix ρ.1.2 ρ.2 (MonoidAlgebra D.K Gate)) _ _ q22 :); have q35 := (fun (q24 : Reidx q18) (q25 : (i : ShelfModel.Sample) → Matrix (q19 (q24.run i)) (q19 (q24.run i)) (MonoidAlgebra D.K Gate))
                                                 (q26 : Rep q24.stage (f + g) q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q19 (q24.run i)) (@Transfer.Prog.models_empty q24.stage)
                                                 (Rep.reidx q20 q24) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q19 (q24.run i)) q27 (Rep.reidx q20 q24) :); have q29 := (Transfer.Prog.rep_readType _
                                                 (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q19 (q24.run i)) (@Transfer.Prog.models_empty q24.stage)
                                                 (Rep.reidx q20 q24) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) q11 _ (f + g) _ q25 q30 q26 :); have q34 := (@Transfer.Prog.fits q24.stage
                                                 ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℂ) (fun ρ => Matrix.map (Matrix.map ρ.2 fun a => DFunLike.coe a.coeff 1) (DFunLike.coe
                                                 (InfinitePlace.embedding v))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) q11 q32 (f + g)) q33 (fun i => ⟨⟨PUnit.unit, q19
                                                 (q24.run i)⟩, q25 i⟩) q31 q29 :); (Transfer.doneBase q24.stage _ q34 :) :); (Transfer.discharge _ _ q11 _ _ q23 q35 :) :);
                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 (Type 1) Type) q36 :)
                                               have q40 := @HMatrix.instAddEl._proof_1 D.S D.S (MonoidAlgebra D.K Gate) MonoidAlgebra.ring.toAddCommSemigroup.toAddCommMagma.toAdd f g
                                               let q43 := HMatrix D.S D.S (MonoidAlgebra D.K Gate)
                                               let q48 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) q11 q32 f
                                               have q67 := fun (q49 : ShelfModel.Stage) => have q65 := (fun (q50 : ShelfModel.Sample → Type) (q51 : Rep q49 D.S q50) => have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ q50
                                                 (@Transfer.Prog.models_empty q49) q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ q50 q52 q51 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                 Matrix ρ.1.2 ρ.2 (MonoidAlgebra D.K Gate)) _ _ q53 :); have q64 := (fun (q55 : Reidx q49) (q56 : (i : ShelfModel.Sample) → Matrix (q50 (q55.run i)) (q50 (q55.run i)) (MonoidAlgebra D.K Gate))
                                                 (q57 : Rep q55.stage f q56) => have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q50 (q55.run i)) (@Transfer.Prog.models_empty q55.stage) (Rep.reidx q51 q55) :);
                                                 have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q50 (q55.run i)) q58 (Rep.reidx q51 q55) :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                 Matrix ρ.1.2 ρ.2 ℂ) _ _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q50 (q55.run i)) (@Transfer.Prog.models_empty q55.stage) (Rep.reidx q51 q55) :);
                                                 have q62 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) q11 _ f _ q56 q61 q57 :); have q63 := (@Transfer.Prog.fits q55.stage
                                                 ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℂ) (fun ρ => Matrix.map (Matrix.map ρ.2 fun a => DFunLike.coe a.coeff 1) (DFunLike.coe
                                                 (InfinitePlace.embedding v))) q48 q33 (fun i => ⟨⟨PUnit.unit, q50 (q55.run i)⟩, q56 i⟩) q62 q60 :); (Transfer.doneBase q55.stage _ q63 :) :); (Transfer.discharge _ _ q11 _ _ q54 q64 :) :);
                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q49 (Type 1) Type) q65 :)
                                               have q68 := Transfer.doneClose _ _ q67
                                               let q69 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℂ) (fun ρ => Matrix.map (Matrix.map ρ.2 fun a =>
                                                 DFunLike.coe a.coeff 1) (DFunLike.coe (InfinitePlace.embedding v))) q48 q33 q68
                                               let q70 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) q11 q32 g
                                               have q89 := fun (q71 : ShelfModel.Stage) => have q87 := (fun (q72 : ShelfModel.Sample → Type) (q73 : Rep q71 D.S q72) => have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ q72
                                                 (@Transfer.Prog.models_empty q71) q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ q72 q74 q73 :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                 Matrix ρ.1.2 ρ.2 (MonoidAlgebra D.K Gate)) _ _ q75 :); have q86 := (fun (q77 : Reidx q71) (q78 : (i : ShelfModel.Sample) → Matrix (q72 (q77.run i)) (q72 (q77.run i)) (MonoidAlgebra D.K Gate))
                                                 (q79 : Rep q77.stage g q78) => have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q72 (q77.run i)) (@Transfer.Prog.models_empty q77.stage) (Rep.reidx q73 q77) :);
                                                 have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q72 (q77.run i)) q80 (Rep.reidx q73 q77) :); have q82 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                 Matrix ρ.1.2 ρ.2 ℂ) _ _ q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q72 (q77.run i)) (@Transfer.Prog.models_empty q77.stage) (Rep.reidx q73 q77) :);
                                                 have q84 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) q11 _ g _ q78 q83 q79 :); have q85 := (@Transfer.Prog.fits q77.stage
                                                 ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℂ) (fun ρ => Matrix.map (Matrix.map ρ.2 fun a => DFunLike.coe a.coeff 1) (DFunLike.coe
                                                 (InfinitePlace.embedding v))) q70 q33 (fun i => ⟨⟨PUnit.unit, q72 (q77.run i)⟩, q78 i⟩) q84 q82 :); (Transfer.doneBase q77.stage _ q85 :) :); (Transfer.discharge _ _ q11 _ _ q76 q86 :) :);
                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q71 (Type 1) Type) q87 :)
                                               have q90 := Transfer.doneClose _ _ q89
                                               let q91 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℂ) (fun ρ => Matrix.map (Matrix.map ρ.2 fun a =>
                                                 DFunLike.coe a.coeff 1) (DFunLike.coe (InfinitePlace.embedding v))) q70 q33 q90
                                               have q92 := @HMatrix.instAddEl._proof_1 D.S D.S ℂ Complex.instAdd q69 q91
                                               let q94 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty D.S) D.S
                                               have q107 := fun (q1 : ShelfModel.Stage) => have q105 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 D.S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ q2
                                                 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ q2 q5 q3 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
                                                 (MonoidAlgebra D.K Gate)) _ _ q6 :); have q104 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run i)) (q2 (q8.run i)) (MonoidAlgebra D.K Gate))
                                                 (q10 : Rep q8.stage f q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :);
                                                 have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q2 (q8.run i)) q12 (Rep.reidx q3 q8) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
                                                 (MonoidAlgebra D.K Gate)) _ _ q13 :); have q103 := (fun (q15 : Reidx q8.stage) (q16 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run (q15.run i))) (q2 (q8.run (q15.run i)))
                                                 (MonoidAlgebra D.K Gate)) (q17 : Rep q15.stage g q16) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q2 (q8.run (q15.run i)))
                                                 (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q8) q15) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q2 (q8.run (q15.run i)))
                                                 (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q8) q15) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q2 (q8.run (q15.run i))) q41
                                                 (Rep.reidx (Rep.reidx q3 q8) q15) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra D.K Gate)) q43 _ f _ (fun i => q9 (q15.run i)) q42
                                                 (Rep.reidx q10 q15) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 (MonoidAlgebra D.K Gate)) q43 _ g _ q16 q44 q17 :); have q46 := (Transfer.Prog.models_push _
                                                 (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) q11 _ (f + g) _ (fun i => q9 (q15.run i) + q16 i) q39 (Transfer.Prog.rep_read _ _ _ _ _ q40 _ q45) :);
                                                 have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ q46 :); have q93 := (Transfer.Prog.rep_read _ _ _ _ _ q68 _ (@Transfer.Prog.models_push _ _ _ q11 q32 f _ _ q39
                                                 (Rep.reidx q10 q15)) :); have q95 := (@Transfer.Prog.models_push q15.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) q33 q94 q69 (fun i => ⟨⟨PUnit.unit, q2 (q8.run
                                                 (q15.run i))⟩, q2 (q8.run (q15.run i))⟩) (fun i => Matrix.map (Matrix.map (q9 (q15.run i)) fun a => DFunLike.coe a.coeff 1) (DFunLike.coe (InfinitePlace.embedding v))) q42 q93 :);
                                                 have q96 := (Transfer.Prog.rep_read _ _ _ _ _ q90 _ (@Transfer.Prog.models_push _ _ _ q11 q32 g _ q16 q39 q17) :); have q97 := (@Transfer.Prog.models_push q15.stage
                                                 ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 ℂ) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ℂ) q33 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                                                 Matrix ρ.1.2 ρ.2 ℂ) q33 q94 q69) q91 (fun i => ⟨⟨⟨PUnit.unit, q2 (q8.run (q15.run i))⟩, q2 (q8.run (q15.run i))⟩, Matrix.map (Matrix.map (q9 (q15.run i)) fun a => DFunLike.coe a.coeff 1)
                                                 (DFunLike.coe (InfinitePlace.embedding v))⟩) (fun i => Matrix.map (Matrix.map (q16 i) fun a => DFunLike.coe a.coeff 1) (DFunLike.coe (InfinitePlace.embedding v))) q95 q96 :);
                                                 have q98 := (Transfer.tr_eq _ _ _ _ _ _ q47 (Transfer.Prog.rep_read _ _ _ _ _ q92 _ q97) :); have q101 := (fun (q99 : ShelfModel.Sample) => q0 (q2 (q8.run (q15.run q99))) (q9 (q15.run q99))
                                                 (q16 q99) :); (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q98 q101) :) :); (Transfer.discharge _ _ q11 _ _ q14 q103 :) :); (Transfer.discharge _ _ q11 _ _ q7 q104 :) :);
                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q105 :)
                                               exact Transfer.doneClose _ _ q107); clear f g wet_add; intro capture f g); ext; simp

@[simp] lemma wet_neg : wet D (-f) = -wet D f := by
  funext v; rw [Pi.neg_apply]; unfold wet; (suffices q0 : ∀ (capture : Type) (f : Matrix capture capture (MonoidAlgebra D.K Gate)), Matrix.map (Matrix.map (-f) fun a => DFunLike.coe a.coeff 1) (DFunLike.coe
                                              (InfinitePlace.embedding v)) = -Matrix.map (Matrix.map f fun a => DFunLike.coe a.coeff 1) (DFunLike.coe (InfinitePlace.embedding v)) from (by
                                               set_option backward.isDefEq.respectTransparency false in
                                               let q4 := GermKit.U.standard Type
                                               let q11 := opObj D.S D.K Gate
                                               let q26 := HMatrix D.S D.S ℂ
                                               have q31 := fun (q12 : ShelfModel.Stage) => have q29 := (fun (q13 : ShelfModel.Sample → Type) (q14 : Rep q12 D.S q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ q13
                                                 (@Transfer.Prog.models_empty q12) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ q13 q15 q14 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                 Matrix ρ.1.2 ρ.2 (MonoidAlgebra D.K Gate)) _ _ q16 :); have q28 := (fun (q18 : Reidx q12) (q19 : (i : ShelfModel.Sample) → Matrix (q13 (q18.run i)) (q13 (q18.run i)) (MonoidAlgebra D.K Gate))
                                                 (q20 : Rep q18.stage (-f) q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q13 (q18.run i)) (@Transfer.Prog.models_empty q18.stage)
                                                 (Rep.reidx q14 q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q13 (q18.run i)) q21 (Rep.reidx q14 q18) :); have q23 := (Transfer.Prog.rep_readType _
                                                 (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q13 (q18.run i)) (@Transfer.Prog.models_empty q18.stage)
                                                 (Rep.reidx q14 q18) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) q11 _ (-f) _ q19 q24 q20 :); have q27 := (@Transfer.Prog.fits q18.stage
                                                 ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℂ) (fun ρ => Matrix.map (Matrix.map ρ.2 fun a => DFunLike.coe a.coeff 1) (DFunLike.coe
                                                 (InfinitePlace.embedding v))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) q11 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                 Type) q4 Transfer.Prog.empty D.S) (-f)) q26 (fun i => ⟨⟨PUnit.unit, q13 (q18.run i)⟩, q19 i⟩) q25 q23 :); (Transfer.doneBase q18.stage _ q27 :) :);
                                                 (Transfer.discharge _ _ q11 _ _ q17 q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 (Type 1) Type) q29 :)
                                               have q33 := @HMatrix.instNegEl._proof_1 D.S D.S (MonoidAlgebra D.K Gate) SubtractionMonoid.toSubNegZeroMonoid.toNegZeroClass.toNeg f
                                               let q37 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty D.S) f
                                               have q56 := fun (q38 : ShelfModel.Stage) => have q54 := (fun (q39 : ShelfModel.Sample → Type) (q40 : Rep q38 D.S q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ q39
                                                 (@Transfer.Prog.models_empty q38) q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ q39 q41 q40 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                 Matrix ρ.1.2 ρ.2 (MonoidAlgebra D.K Gate)) _ _ q42 :); have q53 := (fun (q44 : Reidx q38) (q45 : (i : ShelfModel.Sample) → Matrix (q39 (q44.run i)) (q39 (q44.run i)) (MonoidAlgebra D.K Gate))
                                                 (q46 : Rep q44.stage f q45) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q39 (q44.run i)) (@Transfer.Prog.models_empty q44.stage) (Rep.reidx q40 q44) :);
                                                 have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q39 (q44.run i)) q47 (Rep.reidx q40 q44) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                 Matrix ρ.1.2 ρ.2 ℂ) _ _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q39 (q44.run i)) (@Transfer.Prog.models_empty q44.stage) (Rep.reidx q40 q44) :);
                                                 have q51 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) q11 _ f _ q45 q50 q46 :); have q52 := (@Transfer.Prog.fits q44.stage
                                                 ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℂ) (fun ρ => Matrix.map (Matrix.map ρ.2 fun a => DFunLike.coe a.coeff 1) (DFunLike.coe
                                                 (InfinitePlace.embedding v))) q37 q26 (fun i => ⟨⟨PUnit.unit, q39 (q44.run i)⟩, q45 i⟩) q51 q49 :); (Transfer.doneBase q44.stage _ q52 :) :); (Transfer.discharge _ _ q11 _ _ q43 q53 :) :);
                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q38 (Type 1) Type) q54 :)
                                               have q57 := Transfer.doneClose _ _ q56
                                               have q58 := @HMatrix.instNegEl._proof_1 D.S D.S ℂ Complex.instNeg (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℂ)
                                                 (fun ρ => Matrix.map (Matrix.map ρ.2 fun a => DFunLike.coe a.coeff 1) (DFunLike.coe (InfinitePlace.embedding v))) q37 q26 q57)
                                               have q66 := fun (q1 : ShelfModel.Stage) => have q64 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 D.S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ q2
                                                 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ q2 q5 q3 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
                                                 (MonoidAlgebra D.K Gate)) _ _ q6 :); have q63 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run i)) (q2 (q8.run i)) (MonoidAlgebra D.K Gate))
                                                 (q10 : Rep q8.stage f q9) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :);
                                                 have q34 := (Transfer.Prog.rep_read _ _ _ _ _ q33 _ (@Transfer.Prog.models_push _ _ _ _ _ f _ q9 (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _
                                                 (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8)) (Rep.reidx q3 q8)) q10) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2
                                                 (MonoidAlgebra D.K Gate)) q11 _ (-f) _ (fun i => -q9 i) q32 q34 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q31) _ q35 :);
                                                 have q59 := (Transfer.Prog.rep_read _ _ _ _ _ q58 _ (@Transfer.Prog.models_push _ _ _ q26 _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _
                                                 (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8)) (Rep.reidx q3 q8)) (@Transfer.Prog.rep_read _ _ _ _ q37 q26 q57 _
                                                 (@Transfer.Prog.models_push _ _ _ q11 _ f _ q9 q32 q10))) :); have q61 := (fun (q60 : ShelfModel.Sample) => q0 (q2 (q8.run q60)) (q9 q60) :); have q62 := (Transfer.finish _ _
                                                 (Transfer.tr_eq _ _ _ _ _ _ q36 q59) q61 :); (Transfer.doneBase q8.stage _ q62 :) :); (Transfer.discharge _ _ q11 _ _ q7 q63 :) :);
                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q64 :)
                                               exact Transfer.doneClose _ _ q66); clear f wet_neg; intro capture f); ext; simp

@[simp] lemma wet_sub : wet D (f-g) = wet D f - wet D g := by simp [sub_eq_add_neg]

@[simp] lemma wet_zero : wet D 0 = 0 := by simpa using wet_sub D 1 1

@[simp] lemma wet_one : wet D 1 = 1 := by
  funext v; rw [Pi.one_apply]; unfold wet; (suffices q0 : ∀ (capture : Type) (capture_1 : DecidableEq capture), @Eq (Matrix capture capture Complex) (@Matrix.map capture capture D.K Complex (@Matrix.map capture capture
                                              (@MonoidAlgebra D.K Gate (@DivisionSemiring.toSemiring D.K (@Semifield.toDivisionSemiring D.K (@Field.toSemifield D.K D.field)))) D.K (@OfNat.ofNat (Matrix capture capture
                                              (@MonoidAlgebra D.K Gate (@DivisionSemiring.toSemiring D.K (@Semifield.toDivisionSemiring D.K (@Field.toSemifield D.K D.field))))) (nat_lit 1) (@One.toOfNat1 (Matrix capture capture
                                              (@MonoidAlgebra D.K Gate (@DivisionSemiring.toSemiring D.K (@Semifield.toDivisionSemiring D.K (@Field.toSemifield D.K D.field))))) (@Matrix.one capture (@MonoidAlgebra D.K Gate
                                              (@DivisionSemiring.toSemiring D.K (@Semifield.toDivisionSemiring D.K (@Field.toSemifield D.K D.field)))) capture_1 (@MulZeroClass.toZero (@MonoidAlgebra D.K Gate
                                              (@DivisionSemiring.toSemiring D.K (@Semifield.toDivisionSemiring D.K (@Field.toSemifield D.K D.field)))) (@instMulZeroClassOfSemiring (@MonoidAlgebra D.K Gate (@DivisionSemiring.toSemiring D.K
                                              (@Semifield.toDivisionSemiring D.K (@Field.toSemifield D.K D.field)))) (@Ring.toSemiring (@MonoidAlgebra D.K Gate (@DivisionSemiring.toSemiring D.K (@Semifield.toDivisionSemiring D.K
                                              (@Field.toSemifield D.K D.field)))) (@MonoidAlgebra.ring D.K Gate (@DivisionRing.toRing D.K (@Field.toDivisionRing D.K D.field)) (@DivInvMonoid.toMonoid Gate
                                              (@Group.toDivInvMonoid Gate Gate.instGroup)))))) (@AddMonoidWithOne.toOne (@MonoidAlgebra D.K Gate (@DivisionSemiring.toSemiring D.K (@Semifield.toDivisionSemiring D.K
                                              (@Field.toSemifield D.K D.field)))) (@AddCommMonoidWithOne.toAddMonoidWithOne (@MonoidAlgebra D.K Gate (@DivisionSemiring.toSemiring D.K (@Semifield.toDivisionSemiring D.K
                                              (@Field.toSemifield D.K D.field)))) (@NonAssocSemiring.toAddCommMonoidWithOne (@MonoidAlgebra D.K Gate (@DivisionSemiring.toSemiring D.K (@Semifield.toDivisionSemiring D.K
                                              (@Field.toSemifield D.K D.field)))) (@Semiring.toNonAssocSemiring (@MonoidAlgebra D.K Gate (@DivisionSemiring.toSemiring D.K (@Semifield.toDivisionSemiring D.K
                                              (@Field.toSemifield D.K D.field)))) (@Ring.toSemiring (@MonoidAlgebra D.K Gate (@DivisionSemiring.toSemiring D.K (@Semifield.toDivisionSemiring D.K (@Field.toSemifield D.K D.field))))
                                              (@MonoidAlgebra.ring D.K Gate (@DivisionRing.toRing D.K (@Field.toDivisionRing D.K D.field)) (@DivInvMonoid.toMonoid Gate (@Group.toDivInvMonoid Gate Gate.instGroup))))))))))) fun
                                              (a : @MonoidAlgebra D.K Gate (@DivisionSemiring.toSemiring D.K (@Semifield.toDivisionSemiring D.K (@Field.toSemifield D.K D.field)))) => @DFunLike.coe (@Finsupp Gate D.K
                                              (@MulZeroClass.toZero D.K (@instMulZeroClassOfSemiring D.K (@DivisionSemiring.toSemiring D.K (@Semifield.toDivisionSemiring D.K (@Field.toSemifield D.K D.field)))))) Gate (fun (x : Gate) => D.K)
                                              (@Finsupp.instFunLike Gate D.K (@MulZeroClass.toZero D.K (@instMulZeroClassOfSemiring D.K (@DivisionSemiring.toSemiring D.K (@Semifield.toDivisionSemiring D.K
                                              (@Field.toSemifield D.K D.field)))))) (@MonoidAlgebra.coeff D.K Gate (@DivisionSemiring.toSemiring D.K (@Semifield.toDivisionSemiring D.K (@Field.toSemifield D.K D.field))) a) (@OfNat.ofNat Gate
                                              (nat_lit 1) (@One.toOfNat1 Gate (@InvOneClass.toOne Gate (@DivInvOneMonoid.toInvOneClass Gate (@DivisionMonoid.toDivInvOneMonoid Gate (@Group.toDivisionMonoid Gate Gate.instGroup)))))))
                                              (@DFunLike.coe (@RingHom D.K Complex (@Semiring.toNonAssocSemiring D.K (@DivisionSemiring.toSemiring D.K (@Semifield.toDivisionSemiring D.K (@Field.toSemifield D.K D.field))))
                                              (@Semiring.toNonAssocSemiring Complex Complex.instSemiring)) D.K (fun (x : D.K) => Complex) (@RingHom.instFunLike D.K Complex (@Semiring.toNonAssocSemiring D.K (@DivisionSemiring.toSemiring D.K
                                              (@Semifield.toDivisionSemiring D.K (@Field.toSemifield D.K D.field)))) (@Semiring.toNonAssocSemiring Complex Complex.instSemiring)) (@InfinitePlace.embedding D.K D.field v))) (@OfNat.ofNat
                                              (Matrix capture capture Complex) (nat_lit 1) (@One.toOfNat1 (Matrix capture capture Complex) (@Matrix.one capture Complex capture_1 Complex.instZero Complex.instOne))) from (by
                                               set_option backward.isDefEq.respectTransparency false in
                                               let q4 := GermKit.U.standard Type
                                               let q17 := opObj D.S D.K Gate
                                               have q27 := fun (q8 : ShelfModel.Stage) => have q25 := (fun (q9 : ShelfModel.Sample → Type) (q10 : Rep q8 D.S q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ q9
                                                 (@Transfer.Prog.models_empty q8) q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ q9 q11 q10 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                 Matrix ρ.1.2 ρ.2 (MonoidAlgebra D.K Gate)) _ _ q12 :); have q24 := (fun (q14 : Reidx q8) (q15 : (i : ShelfModel.Sample) → Matrix (q9 (q14.run i)) (q9 (q14.run i)) (MonoidAlgebra D.K Gate))
                                                 (q16 : @Rep q14.stage q17 (fun i => Matrix (q9 (q14.run i)) (q9 (q14.run i)) (MonoidAlgebra D.K Gate)) 1 q15) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i =>
                                                 q9 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q10 q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q9 (q14.run i)) q18
                                                 (Rep.reidx q10 q14) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q9
                                                 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q10 q14) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2
                                                 (MonoidAlgebra D.K Gate)) q17 _ 1 _ q15 q21 q16 :); have q23 := (@Transfer.Prog.fits q14.stage ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) (fun ρ =>
                                                 Matrix ρ.1.2 ρ.1.2 ℂ) (fun ρ => Matrix.map (Matrix.map ρ.2 fun a => DFunLike.coe a.coeff 1) (DFunLike.coe (InfinitePlace.embedding v))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
                                                 Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty D.S) 1) (HMatrix D.S D.S ℂ) (fun i => ⟨⟨PUnit.unit, q9
                                                 (q14.run i)⟩, q15 i⟩) q22 q20 :); (Transfer.doneBase q14.stage _ q23 :) :); (Transfer.discharge _ _ q17 _ _ q13 q24 :) :);
                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 (Type 1) Type) q25 :)
                                               have q29 := @HMatrix.instOneElOfZero._proof_1 D.S (MonoidAlgebra D.K Gate) D.idx instMulZeroClassOfSemiring.toZero MonoidAlgebra.ring.toNonAssocSemiring.toAddCommMonoidWithOne.toOne
                                               have q34 := @HMatrix.instOneElOfZero._proof_1 D.S ℂ D.idx Complex.instZero Complex.instOne
                                               have q43 := fun (q1 : ShelfModel.Stage) => have q41 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 D.S q2) => have q39 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → DecidableEq
                                                 (q2 (q5.run i))) (q7 : Rep q5.stage (I := DecEqObj D.S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q5.run i))) idxDec q6) => have q28 := (Transfer.Prog.models_push _ (fun ρ =>
                                                 Type) q4 _ D.S _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q2
                                                 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj D.S) _ idxDec _ q6 q30 q7 :);
                                                 have q32 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) q17 _ 1 _ (fun i => 1) q28 (Transfer.Prog.rep_read _ _ _ _ _ q29 _ q31) :);
                                                 have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q27) _ q32 :); have q35 := (Transfer.tr_eq _ _ _ _ _ _ q33 (Transfer.Prog.rep_read _ _ _ _ _ q34 _ q31) :);
                                                 have q37 := (fun (q36 : ShelfModel.Sample) => q0 (q2 (q5.run q36)) (q6 q36) :); (Transfer.doneBase q5.stage _ (Transfer.finish _ _ q35 q37) :) :); (Transfer.discharge _ _ (DecEqObj D.S) _ _
                                                 (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q39 :) :);
                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q41 :)
                                               exact Transfer.doneClose _ _ q43); intro capture capture); ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply,h]

variable {f g} {c : ℝ} {x : ℝˢ}

lemma wet_mul (h : f.Pure) (k : g.Pure) : wet D (f*g) = wet D f * wet D g := by
  funext v; rw [Pi.mul_apply]; unfold wet
  have e := h.matrix_mul k
  (suffices q0 : ∀ (capture : Type) (capture_1 : Fintype capture) {f g : Matrix capture capture (MonoidAlgebra D.K Gate)}, ((Matrix.map (f * g) fun a => DFunLike.coe a.coeff 1) = (Matrix.map f fun a => DFunLike.coe a.coeff 1) * Matrix.map g
     fun a => DFunLike.coe a.coeff 1) → Matrix.map (Matrix.map (f * g) fun a => DFunLike.coe a.coeff 1) (DFunLike.coe (InfinitePlace.embedding v)) = Matrix.map (Matrix.map f fun a => DFunLike.coe a.coeff 1) (DFunLike.coe
     (InfinitePlace.embedding v)) * Matrix.map (Matrix.map g fun a => DFunLike.coe a.coeff 1) (DFunLike.coe (InfinitePlace.embedding v)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q14 := opObj D.S D.K Gate
      have q21 := @Op.matrix._proof_1 D.S D.K Gate D.field Gate.instGroup (f * g)
      have q23 := @HMatrix.mul._proof_1 D.S D.S D.S (MonoidAlgebra D.K Gate) MonoidAlgebra.ring.toSemiring D.idx f g
      let q27 := HMatrix D.S D.S (MonoidAlgebra D.K Gate)
      let q30 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty D.S
      have q32 := @HMatrix.mul._proof_1 D.S D.S D.S D.K Field.toSemifield.toDivisionSemiring.toSemiring D.idx (Op.matrix f) (Op.matrix g)
      have q33 := @Op.matrix._proof_1 D.S D.K Gate D.field Gate.instGroup f
      let q35 := HMatrix D.S D.S D.K
      let q36 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj D.S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 q30 D.S) D.S) idxFin
      have q38 := @Op.matrix._proof_1 D.S D.K Gate D.field Gate.instGroup g
      let q58 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty D.S
      let q59 := HMatrix D.S D.S ℂ
      have q64 := fun (q44 : ShelfModel.Stage) => have q62 := (fun (q45 : ShelfModel.Sample → Type) (q46 : Rep q44 D.S q45) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ q45 (@Transfer.Prog.models_empty q44) q46 :);
        have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ q45 q47 q46 :); have q49 := (@Transfer.Prog.rep_readType q44 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra D.K Gate))
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 q30 D.S) (fun i => ⟨⟨PUnit.unit, q45 i⟩, q45 i⟩) q48 :); have q61 := (fun (q50 : Reidx q44) (q51 : (i : ShelfModel.Sample) → Matrix (q45 (q50.run i)) (q45 (q50.run i))
        (MonoidAlgebra D.K Gate)) (q52 : Rep q50.stage (f * g) q51) => have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q45 (q50.run i)) (@Transfer.Prog.models_empty q50.stage) (Rep.reidx q46 q50) :);
        have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q45 (q50.run i)) q53 (Rep.reidx q46 q50) :); have q55 := (@Transfer.Prog.rep_readType q50.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
        Matrix ρ.1.2 ρ.2 ℂ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 q30 D.S) (fun i => ⟨⟨PUnit.unit, q45 (q50.run i)⟩, q45 (q50.run i)⟩) q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _
        (fun i => q45 (q50.run i)) (@Transfer.Prog.models_empty q50.stage) (Rep.reidx q46 q50) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) q14 _ (f * g) _ q51 q56 q52 :);
        have q60 := (@Transfer.Prog.fits q50.stage ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℂ) (fun ρ => Matrix.map (Matrix.map ρ.2 fun a => DFunLike.coe a.coeff 1) (DFunLike.coe
        (InfinitePlace.embedding v))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) q14 q58 (f * g)) q59 (fun i => ⟨⟨PUnit.unit, q45 (q50.run i)⟩, q51 i⟩) q57 q55 :);
        (Transfer.doneBase q50.stage _ q60 :) :); (Transfer.discharge _ _ q14 _ _ q49 q61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q44 (Type 1) Type) q62 :)
      let q75 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) q14 q58 f
      have q94 := fun (q76 : ShelfModel.Stage) => have q92 := (fun (q77 : ShelfModel.Sample → Type) (q78 : Rep q76 D.S q77) => have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ q77 (@Transfer.Prog.models_empty q76) q78 :);
        have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ q77 q79 q78 :); have q81 := (@Transfer.Prog.rep_readType q76 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra D.K Gate))
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 q30 D.S) (fun i => ⟨⟨PUnit.unit, q77 i⟩, q77 i⟩) q80 :); have q91 := (fun (q82 : Reidx q76) (q83 : (i : ShelfModel.Sample) → Matrix (q77 (q82.run i)) (q77 (q82.run i))
        (MonoidAlgebra D.K Gate)) (q84 : Rep q82.stage f q83) => have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q77 (q82.run i)) (@Transfer.Prog.models_empty q82.stage) (Rep.reidx q78 q82) :);
        have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q77 (q82.run i)) q85 (Rep.reidx q78 q82) :); have q87 := (@Transfer.Prog.rep_readType q82.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
        Matrix ρ.1.2 ρ.2 ℂ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 q30 D.S) (fun i => ⟨⟨PUnit.unit, q77 (q82.run i)⟩, q77 (q82.run i)⟩) q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _
        (fun i => q77 (q82.run i)) (@Transfer.Prog.models_empty q82.stage) (Rep.reidx q78 q82) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) q14 _ f _ q83 q88 q84 :);
        have q90 := (@Transfer.Prog.fits q82.stage ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℂ) (fun ρ => Matrix.map (Matrix.map ρ.2 fun a => DFunLike.coe a.coeff 1) (DFunLike.coe
        (InfinitePlace.embedding v))) q75 q59 (fun i => ⟨⟨PUnit.unit, q77 (q82.run i)⟩, q83 i⟩) q89 q87 :); (Transfer.doneBase q82.stage _ q90 :) :); (Transfer.discharge _ _ q14 _ _ q81 q91 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q76 (Type 1) Type) q92 :)
      have q95 := Transfer.doneClose _ _ q94
      let q96 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℂ) (fun ρ => Matrix.map (Matrix.map ρ.2 fun a => DFunLike.coe a.coeff 1) (DFunLike.coe
        (InfinitePlace.embedding v))) q75 q59 q95
      let q97 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) q14 q58 g
      have q116 := fun (q98 : ShelfModel.Stage) => have q114 := (fun (q99 : ShelfModel.Sample → Type) (q100 : Rep q98 D.S q99) => have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ q99
        (@Transfer.Prog.models_empty q98) q100 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ q99 q101 q100 :); have q103 := (@Transfer.Prog.rep_readType q98 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
        Matrix ρ.1.2 ρ.2 (MonoidAlgebra D.K Gate)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 q30 D.S) (fun i => ⟨⟨PUnit.unit, q99 i⟩, q99 i⟩) q102 :); have q113 := (fun (q104 : Reidx q98)
        (q105 : (i : ShelfModel.Sample) → Matrix (q99 (q104.run i)) (q99 (q104.run i)) (MonoidAlgebra D.K Gate)) (q106 : Rep q104.stage g q105) => have q107 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q99
        (q104.run i)) (@Transfer.Prog.models_empty q104.stage) (Rep.reidx q100 q104) :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q99 (q104.run i)) q107 (Rep.reidx q100 q104) :);
        have q109 := (@Transfer.Prog.rep_readType q104.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 q30 D.S) (fun i => ⟨⟨PUnit.unit, q99
        (q104.run i)⟩, q99 (q104.run i)⟩) q108 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q99 (q104.run i)) (@Transfer.Prog.models_empty q104.stage) (Rep.reidx q100 q104) :);
        have q111 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) q14 _ g _ q105 q110 q106 :); have q112 := (@Transfer.Prog.fits q104.stage ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2
        (MonoidAlgebra D.K Gate)) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℂ) (fun ρ => Matrix.map (Matrix.map ρ.2 fun a => DFunLike.coe a.coeff 1) (DFunLike.coe (InfinitePlace.embedding v))) q97 q59 (fun i => ⟨⟨PUnit.unit, q99
        (q104.run i)⟩, q105 i⟩) q111 q109 :); (Transfer.doneBase q104.stage _ q112 :) :); (Transfer.discharge _ _ q14 _ _ q103 q113 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q98 (Type 1) Type) q114 :)
      have q117 := Transfer.doneClose _ _ q116
      let q118 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℂ) (fun ρ => Matrix.map (Matrix.map ρ.2 fun a => DFunLike.coe a.coeff 1) (DFunLike.coe
        (InfinitePlace.embedding v))) q97 q59 q117
      have q119 := @HMatrix.mul._proof_1 D.S D.S D.S ℂ Complex.instSemiring D.idx q96 q118
      have q135 := fun (q1 : ShelfModel.Stage) => have q133 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 D.S q2) => have q131 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Fintype (q2 (q5.run i))) (q7 : Rep q5.stage
        (I := FintObj D.S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q5.run i))) idxFin q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage)
        (Rep.reidx q3 q5) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q2 (q5.run i)) q8 (Rep.reidx q3 q5) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra D.K Gate)) _ _ q9 :); have q130 := (fun (q11 : Reidx q5.stage) (q12 : (i : ShelfModel.Sample) → Matrix (q2 (q5.run (q11.run i))) (q2 (q5.run (q11.run i))) (MonoidAlgebra D.K Gate)) (q13 : Rep q11.stage f q12) =>
        have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q2 (q5.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q5) q11) :); have q16 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ D.S _ (fun i => q2 (q5.run (q11.run i))) q15 (Rep.reidx (Rep.reidx q3 q5) q11) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra D.K Gate)) _ _ q16 :); have q129 := (fun
        (q18 : Reidx q11.stage) (q19 : (i : ShelfModel.Sample) → Matrix (q2 (q5.run (q11.run (q18.run i)))) (q2 (q5.run (q11.run (q18.run i)))) (MonoidAlgebra D.K Gate)) (q20 : Rep q18.stage g q19) =>
        have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q2 (q5.run (q11.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q11) q18) :);
        have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q2 (q5.run (q11.run (q18.run i)))) q22 (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q11) q18) :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ D.S _ (fun i => q2 (q5.run (q11.run (q18.run i)))) q24 (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q11) q18) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj D.S) _ idxFin _ (fun i => q6 (q11.run
        (q18.run i))) q25 (Rep.reidx (Rep.reidx q7 q11) q18) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra D.K Gate)) q27 _ f _ (fun i => q12 (q18.run i)) q26 (Rep.reidx q13 q18) :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra D.K Gate)) q27 _ g _ q19 q28 q20 :); have q31 := (@Transfer.Prog.models_push q18.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2
        (MonoidAlgebra D.K Gate)) q14 q30 (f * g) (fun i => ⟨PUnit.unit, q2 (q5.run (q11.run (q18.run i)))⟩) (fun i => q12 (q18.run i) * q19 i) q22 (Transfer.Prog.rep_read _ _ _ _ _ q23 _ q29) :);
        have q34 := (Transfer.Prog.rep_read _ _ _ _ _ q33 _ (@Transfer.Prog.models_push _ _ _ q14 q30 f _ _ q22 (Rep.reidx q13 q18)) :); have q37 := (@Transfer.Prog.models_push q18.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 D.K) q35 q36 (Op.matrix f) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q11.run (q18.run i)))⟩, q2 (q5.run (q11.run
        (q18.run i)))⟩, q2 (q5.run (q11.run (q18.run i)))⟩, q6 (q11.run (q18.run i))⟩) (fun i => Matrix.map (q12 (q18.run i)) fun a => DFunLike.coe a.coeff 1) q26 q34 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ q38 _
        (@Transfer.Prog.models_push _ _ _ q14 q30 g _ q19 q22 q20) :); have q40 := (@Transfer.Prog.models_push q18.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 D.K) (fun ρ =>
        Matrix ρ.1.1.1.2 ρ.1.1.2 D.K) q35 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 D.K) q35 q36 (Op.matrix f)) (Op.matrix g) (fun i =>
        ⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q11.run (q18.run i)))⟩, q2 (q5.run (q11.run (q18.run i)))⟩, q2 (q5.run (q11.run (q18.run i)))⟩, q6 (q11.run (q18.run i))⟩, Matrix.map (q12 (q18.run i)) fun a => DFunLike.coe a.coeff 1⟩) (fun i =>
        Matrix.map (q19 i) fun a => DFunLike.coe a.coeff 1) q37 q39 :); have q41 := (Transfer.tr_eq _ _ (Op.matrix (f * g)) (Op.matrix f * Op.matrix g) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q21 _ q31)
        (Transfer.Prog.rep_read _ _ _ _ _ q32 _ q40) :); have q128 := (fun (q42 : Reidx q18.stage) (q43 : ∀ (i : ShelfModel.Sample), (Matrix.map (q12 (q18.run (q42.run i)) * q19 (q42.run i)) fun a => DFunLike.coe a.coeff 1) = (Matrix.map
        (q12 (q18.run (q42.run i))) fun a => DFunLike.coe a.coeff 1) * Matrix.map (q19 (q42.run i)) fun a => DFunLike.coe a.coeff 1) => have q65 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q11) q18) q42 :);
        have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q2 (q5.run (q11.run (q18.run (q42.run i))))) (@Transfer.Prog.models_empty q42.stage) q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ D.S _ (fun i => q2 (q5.run (q11.run (q18.run (q42.run i))))) q66 q65 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D.S _ (fun i => q2 (q5.run (q11.run (q18.run (q42.run i))))) q67 q65 :);
        have q69 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj D.S) _ idxFin _ (fun i => q6 (q11.run (q18.run (q42.run i)))) q68 (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q7 q11) q18) q42) :);
        have q70 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra D.K Gate)) q27 _ f _ (fun i => q12 (q18.run (q42.run i))) q69 (@Rep.reidx _ q14 _ f _ (Rep.reidx q13 q18) q42) :);
        have q71 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra D.K Gate)) q27 _ g _ (fun i => q19 (q42.run i)) q70 (@Rep.reidx _ q14 _ g q19 q20 q42) :); have q72 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ D.S _ (fun i => q2 (q5.run (q11.run (q18.run (q42.run i))))) (@Transfer.Prog.models_empty q42.stage) q65 :); have q73 := (@Transfer.Prog.models_push q42.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2
        (MonoidAlgebra D.K Gate)) q14 q58 (f * g) (fun i => ⟨PUnit.unit, q2 (q5.run (q11.run (q18.run (q42.run i))))⟩) (fun i => q12 (q18.run (q42.run i)) * q19 (q42.run i)) q72 (Transfer.Prog.rep_read _ _ _ _ _ q23 _ q71) :);
        have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q64) _ q73 :); have q120 := (Transfer.Prog.rep_read _ _ _ _ _ q95 _ (@Transfer.Prog.models_push _ _ _ q14 q58 f _ _ q72 (@Rep.reidx _ q14 _ f _
        (Rep.reidx q13 q18) q42)) :); have q121 := (@Transfer.Prog.models_push q42.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℂ) q59 q36 q96 (fun i => ⟨⟨⟨⟨PUnit.unit, q2
        (q5.run (q11.run (q18.run (q42.run i))))⟩, q2 (q5.run (q11.run (q18.run (q42.run i))))⟩, q2 (q5.run (q11.run (q18.run (q42.run i))))⟩, q6 (q11.run (q18.run (q42.run i)))⟩) (fun i => Matrix.map (Matrix.map (q12 (q18.run (q42.run i)))
        fun a => DFunLike.coe a.coeff 1) (DFunLike.coe (InfinitePlace.embedding v))) q69 q120 :); have q122 := (Transfer.Prog.rep_read _ _ _ _ _ q117 _ (@Transfer.Prog.models_push _ _ _ q14 q58 g _ _ q72
        (@Rep.reidx _ q14 _ g q19 q20 q42)) :); have q123 := (@Transfer.Prog.models_push q42.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 ℂ) (fun ρ =>
        Matrix ρ.1.1.1.2 ρ.1.1.2 ℂ) q59 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ℂ) q59 q36 q96) q118 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q11.run
        (q18.run (q42.run i))))⟩, q2 (q5.run (q11.run (q18.run (q42.run i))))⟩, q2 (q5.run (q11.run (q18.run (q42.run i))))⟩, q6 (q11.run (q18.run (q42.run i)))⟩, Matrix.map (Matrix.map (q12 (q18.run (q42.run i))) fun a =>
        DFunLike.coe a.coeff 1) (DFunLike.coe (InfinitePlace.embedding v))⟩) (fun i => Matrix.map (Matrix.map (q19 (q42.run i)) fun a => DFunLike.coe a.coeff 1) (DFunLike.coe (InfinitePlace.embedding v))) q121 q122 :);
        have q124 := (Transfer.tr_eq _ _ _ (q96 * q118) _ _ q74 (Transfer.Prog.rep_read _ _ _ _ _ q119 _ q123) :); have q126 := (fun (q125 : ShelfModel.Sample) => q0 _ _ (q43 q125) :); (Transfer.doneBase q42.stage _
        (Transfer.finish _ _ q124 q126) :) :); (Transfer.dischargeProof _ _ _ e _ q41 q128 :) :); (Transfer.discharge _ _ q14 _ _ q17 q129 :) :); (Transfer.discharge _ _ q14 _ _ q10 q130 :) :); (Transfer.discharge _ _ (FintObj D.S) _ _
        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q131 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q133 :)
      exact Transfer.doneClose _ _ q135); clear f g wet_mul h k e; intro capture capture f g e)
  rw [e]
  ext; simp [Matrix.mul_apply]

lemma rate_wet (h : f.Bdd x) (e : HasSt (x/D.n) c) : Rate (wet D f) c := by
  intro v
  refine ⟨x, ?_,e⟩
  unfold wet
  (suffices q0 : ∀ (capture : Type) {f : Matrix capture capture (MonoidAlgebra D.K Gate)} {x : ℝ}, (∀ (i j : capture) (g : Gate) (v : Arch D.K), ‖DFunLike.coe v (DFunLike.coe (f i j).coeff g)‖ ≤ Real.exp x) → ∀ (i j : capture), ‖Matrix.map
     (Matrix.map f fun a => DFunLike.coe a.coeff 1) (DFunLike.coe (InfinitePlace.embedding v)) i j‖ ≤ Real.exp x from (by
      set_option backward.isDefEq.respectTransparency false in
      let q10 := opObj D.S D.K Gate
      let q32 := HMatrix D.S D.S ℂ
      let q35 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty D.S) f
      have q40 := fun (q20 : ShelfModel.Stage) => have q38 := (fun (q21 : ShelfModel.Sample → Type) (q22 : Rep q20 D.S q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ q21
        (@Transfer.Prog.models_empty q20) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ q21 q23 q22 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra D.K Gate)) _ _ q24 :); have q37 := (fun (q26 : Reidx q20) (q27 : (i : ShelfModel.Sample) → Matrix (q21 (q26.run i)) (q21 (q26.run i)) (MonoidAlgebra D.K Gate)) (q28 : Rep q26.stage f q27) =>
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q21 (q26.run i)) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx q22 q26) :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ D.S _ (fun i => q21 (q26.run i)) q29 (Rep.reidx q22 q26) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q30 :); have q33 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ D.S _ (fun i => q21 (q26.run i)) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx q22 q26) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2
        (MonoidAlgebra D.K Gate)) q10 _ f _ q27 q33 q28 :); have q36 := (@Transfer.Prog.fits q26.stage ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℂ) (fun ρ => Matrix.map
        (Matrix.map ρ.2 fun a => DFunLike.coe a.coeff 1) (DFunLike.coe (InfinitePlace.embedding v))) q35 q32 (fun i => ⟨⟨PUnit.unit, q21 (q26.run i)⟩, q27 i⟩) q34 q31 :); (Transfer.doneBase q26.stage _ q36 :) :);
        (Transfer.discharge _ _ q10 _ _ q25 q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 (Type 1) Type) q38 :)
      have q42 := Transfer.doneClose _ _ q40
      let q43 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℂ) (fun ρ => Matrix.map (Matrix.map ρ.2 fun a => DFunLike.coe a.coeff 1) (DFunLike.coe
        (InfinitePlace.embedding v))) q35 q32 q42
      have q55 := fun (q1 : ShelfModel.Stage) => have q53 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 D.S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra D.K Gate)) _ _ q5 :); have q52 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) (MonoidAlgebra D.K Gate)) (q9 : Rep q7.stage f q8) =>
        have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q14 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) q10 _ f _ q8 q13 q9 :); have q50 := (fun (q11 : ShelfModel.Sample → ℝ) (q12 : Rep q7.stage x q11) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q11 q14 q12 :);
        have q16 := (@Transfer.Prog.tr_readProp q7.stage ((_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) × ℝ) (fun ρ => ∀ (i j : ρ.1.1.2) (g : Gate) (v : Arch D.K), ‖DFunLike.coe v (DFunLike.coe
        (ρ.1.2 i j).coeff g)‖ ≤ Real.exp ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2
        (MonoidAlgebra D.K Gate)) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty D.S) f) x) (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run i)⟩, q8 i⟩, q11 i⟩) q15 :); have q49 := (fun
        (q17 : Reidx q7.stage) (q18 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q7.run (q17.run i))) (g : Gate) (v : Arch D.K), ‖DFunLike.coe v (DFunLike.coe (q8 (q17.run i) i_1 j).coeff g)‖ ≤ Real.exp (q11 (q17.run i))) =>
        have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q7.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q3 q7) q17) :);
        have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q40) _ (@Transfer.Prog.models_push _ _ _ q10 _ f _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ D.S _ _ (@Transfer.Prog.models_empty q17.stage) (Rep.reidx
        (Rep.reidx q3 q7) q17)) (@Rep.reidx _ q10 _ f q8 q9 q17)) :); have q44 := (@Transfer.Prog.models_push q17.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 ℂ) q32 (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty D.S) q43 (fun i => ⟨PUnit.unit, q2 (q7.run (q17.run i))⟩) (fun i => Matrix.map (Matrix.map (q8 (q17.run i)) fun a => DFunLike.coe a.coeff 1) (DFunLike.coe
        (InfinitePlace.embedding v))) q19 q41 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ (fun i => q11 (q17.run i)) q44 (Rep.reidx q12 q17) :); have q46 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ∀ (i j : ρ.1.1.2), ‖ρ.1.2 i j‖ ≤ Real.exp ρ.2) _ _ q45 :); have q48 := (Transfer.finish (Lip q43 x) _ q46 (fun (q47 : ShelfModel.Sample) => q0 _ (q18 q47)) :); (Transfer.doneBase q17.stage _ q48 :) :);
        (Transfer.dischargeProof _ _ _ h _ q16 q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type ℝ) q50 :) :); (Transfer.discharge _ _ q10 _ _ q6 q52 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q53 :)
      exact Transfer.doneClose _ _ q55); clear f x rate_wet h e; intro capture f x h)
  exact fun i j => h i j 1 v.embedding

lemma rate_of_good (h : f.Good D.n) : Rate (wet D f) (f.cost D.n) :=
  rate_wet D f.bdd_logHouse h.hasSt

lemma rate_mask (p : IPred D.S) : Rate (wet D (Op.mask p)) 0 := by
  simpa using rate_of_good D (Op.good_mask p)

lemma rate_pow (q : Nat.Primes) (x : ℝ) : Rate (wet D (D.pow q x)) x :=
  rate_wet D (Op.bdd_qpow ..) (qLog_hasSt (Fits.large D.S) q x)

variable {D}

lemma Paint.Rate.one : Rate (1 : Paint D) 0 := by
  simpa using rate_of_good D Op.good_one

end OAI.NumberTheory.ShaFiniteness.Arch
