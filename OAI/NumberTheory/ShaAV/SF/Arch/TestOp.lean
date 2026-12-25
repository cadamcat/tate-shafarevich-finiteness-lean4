-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Arch.Frame
public import OAI.NumberTheory.ShaAV.SF.Arch.Params
public import OAI.NumberTheory.ShaFiniteness.Arch.TestOp

/- Modified from ShaFiniteness.Arch.TestOp; see also credits in ShaFiniteness. -/

/-!
# Eligibility and height of test operators
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits NSA Pas

namespace OAI.NumberTheory.ShaFiniteness

open Arch Jets

variable {u : ParamV} {D : ActDataV u}

namespace Arch.FrameV

variable {d : ℕ} (J : ArchKitV D.arena) {j k : ℕˢ}

private def sane {A : Obj.{0}} [HIdx A] {K : Type} [Field K]
    (M : HMatrix A A K) (x : ℝˢ) : Prop :=
  @Transfer.Prog.readProp ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) × Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) K) × ℝ) (fun (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) × Matrix
    (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) K) × ℝ) => @And (@Eq ℕ (@Matrix.rank (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) K (delta% (delta% (delta% ρ.1).1).2) _
    (delta% (delta% ρ.1).2)) (@Fintype.card (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2))) ((∀ (i j : (delta% (delta% (delta% (delta% ρ.1).1).1).2)), IsIntegral ℤ
    ((delta% (delta% ρ.1).2) i j)) ∧ ∀ (i j : (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (v : Arch K), ‖DFunLike.coe v ((delta% (delta% ρ.1).2) i j)‖ ≤ Real.exp (delta% ρ.2))) (Transfer.Prog.push
    ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) × Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) K) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) (fun ρ => Matrix
    (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) K) (HMatrix A A K) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Fintype (delta% ρ.2)) (FintObj A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty A) idxFin) M) x)

set_option maxHeartbeats 4000000 in
private lemma valid_of_matrix {F : FrameV D d} {A : Obj.{0}} [HIdx A]
    (p : HP D.S A) (M : HMatrix A A D.K)
    (e : F.raw = Op.inflate p (Op.ofMatrix M)) {c : ℝ} (hc : 0 ≤ c)
    (h : sane M (D.n * std c)) :
    F.Valid c := by
  constructor
  · exact hc
  · rw [e]
    apply Op.inflate_isUnit
    rw [Op.isUnit_ofMatrix, isUnit_iff_exists]
    (suffices q0 : ∀ {A : Type} (capture : Fintype A) (M : Matrix A A ↥D.K) (capture_1 : ℕ), (Matrix.rank M = Fintype.card A ∧ (∀ (i j : A), IsIntegral ℤ (M i j)) ∧ ∀ (i j : A) (v : Arch ↥D.K), ‖DFunLike.coe v (M i j)‖ ≤ Real.exp
       (Nat.cast capture_1 * c)) → ∀ (capture_2 : DecidableEq A), ∃ b, M * b = 1 ∧ b * M = 1 from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        let q4 := GermKit.U.standard Type
        let q14 := HMatrix A A ↥D.K
        let q20 : (Hy ℝ) := hnatCast D.n
        have q48 := @HMatrix.instOneElOfZero._proof_1 A ↥D.K qi1 instMulZeroClassOfSemiring.toZero Field.toSemifield.toDivisionSemiring.toNonAssocSemiring.toAddCommMonoidWithOne.toOne
        have q71 := fun (q1 : ShelfModel.Stage) => have q69 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q67 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Fintype (q2 (q5.run i))) (q7 : Rep q5.stage
          (I := FintObj A) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q5.run i))) idxFin q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage)
          (Rep.reidx q3 q5) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run i)) q8 (Rep.reidx q3 q5) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q9 :);
          have q66 := (fun (q11 : Reidx q5.stage) (q12 : (i : ShelfModel.Sample) → Matrix (q2 (q5.run (q11.run i))) (q2 (q5.run (q11.run i))) ↥D.K) (q13 : Rep q11.stage M q12) => have q17 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ A _ (fun i => q2 (q5.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q5) q11) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj A) _ idxFin _ (fun i => q6
          (q11.run i)) q17 (Rep.reidx q7 q11) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 ↥D.K) q14 _ M _ q12 q18 q13 :); have q64 := (fun (q15 : ShelfModel.Sample → ℕ) (q16 : Rep q11.stage D.n q15) =>
          have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ q15 (@Transfer.Prog.models_empty q11.stage) q16 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast D.n) _ q21 :);
          have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q20 _ (fun i => Nat.cast (q15 i)) (@Transfer.Prog.models_empty q11.stage) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std c) _
          (fun i => c) q23 (@Transfer.tr_std q11.stage ℝ c) :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q20 (std c)) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
          (q20 * std c) _ (fun i => Nat.cast (q15 i) * c) q19 q25 :); have q27 := (Transfer.Prog.tr_readProp _ (fun (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × Matrix ρ.1.2 ρ.1.2 ↥D.K) × ℝ) => @And (@Eq ℕ
          (@Matrix.rank ρ.1.1.1.2 ρ.1.1.1.2 ↥D.K ρ.1.1.2 _ ρ.1.2) (@Fintype.card ρ.1.1.1.2 ρ.1.1.2)) ((∀ (i j : ρ.1.1.1.2), IsIntegral ℤ (ρ.1.2 i j)) ∧ ∀ (i j : ρ.1.1.1.2) (v : Arch ↥D.K), ‖DFunLike.coe v
          (ρ.1.2 i j)‖ ≤ Real.exp ρ.2)) _ _ q26 :); have q63 := (fun (q28 : Reidx q11.stage) (q29 : ∀ (i : ShelfModel.Sample), Matrix.rank (q12 (q28.run i)) = Fintype.card (q2 (q5.run (q11.run (q28.run i)))) ∧ (∀ (i_1 j : q2 (q5.run
          (q11.run (q28.run i)))), IsIntegral ℤ (q12 (q28.run i) i_1 j)) ∧ ∀ (i_1 j : q2 (q5.run (q11.run (q28.run i)))) (v : Arch ↥D.K), ‖DFunLike.coe v (q12 (q28.run i) i_1 j)‖ ≤ Real.exp (Nat.cast (q15 (q28.run i)) * c)) =>
          have q61 := (fun (q30 : Reidx q28.stage) (q31 : (i : ShelfModel.Sample) → DecidableEq (q2 (q5.run (q11.run (q28.run (q30.run i)))))) (q32 : Rep q30.stage (I := DecEqObj A) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2
          (q5.run (q11.run (q28.run (q30.run i)))))) idxDec q31) => have q33 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q11) q28) q30 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run
          (q11.run (q28.run (q30.run i))))) (@Transfer.Prog.models_empty q30.stage) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run (q11.run (q28.run (q30.run i))))) q34 q33 :);
          have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q35 :); have q56 := (fun (q37 : Obj.El q14) (q38 : Reidx q30.stage) (q39 : (i : ShelfModel.Sample) → Matrix (q2 (q5.run (q11.run (q28.run (q30.run
          (q38.run i)))))) (q2 (q5.run (q11.run (q28.run (q30.run (q38.run i)))))) ↥D.K) (q40 : Rep q38.stage q37 q39) => have q41 := (@HMatrix.mul._proof_1 A A A ↥D.K Field.toSemifield.toDivisionSemiring.toSemiring qi1 M q37 :);
          have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run (q11.run (q28.run (q30.run (q38.run i)))))) (@Transfer.Prog.models_empty q38.stage) (@Rep.reidx _ q4 _ A _ q33 q38) :);
          have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run (q11.run (q28.run (q30.run (q38.run i)))))) q42 (Rep.reidx q33 q38) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _
          (fun i => q2 (q5.run (q11.run (q28.run (q30.run (q38.run i)))))) q43 (Rep.reidx q33 q38) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj A) _ idxFin _ (fun i => q6 (q11.run (q28.run (q30.run
          (q38.run i))))) q44 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q7 q11) q28) q30) q38) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ↥D.K) q14 _ M _ (fun i => q12
          (q28.run (q30.run (q38.run i)))) q45 (@Rep.reidx _ q14 _ M _ (@Rep.reidx _ q14 _ M _ (@Rep.reidx _ q14 _ M q12 q13 q28) q30) q38) :); have q47 := (Transfer.Prog.models_push _ (fun ρ =>
          Matrix ρ.1.1.1.2 ρ.1.1.2 ↥D.K) q14 _ q37 _ q39 q46 q40 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ q48 _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q42 (@Rep.reidx _ _ _ _ q31 q32 q38)) :); have q50 := (Transfer.tr_eq _ _
          (M * q37) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q41 _ q47) q49 :); have q51 := (@HMatrix.mul._proof_1 A A A ↥D.K Field.toSemifield.toDivisionSemiring.toSemiring qi1 q37 M :); have q52 := (Transfer.Prog.models_push _ (fun ρ =>
          Matrix ρ.1.1.1.2 ρ.1.1.2 ↥D.K) q14 _ q37 _ q39 q45 q40 :); have q53 := (Rep.reidx (@Rep.reidx _ q14 _ M _ (@Rep.reidx _ q14 _ M q12 q13 q28) q30) q38 :); have q54 := (Transfer.Prog.models_push _ (fun ρ =>
          Matrix ρ.1.1.1.2 ρ.1.1.2 ↥D.K) q14 _ M _ (fun i => q12 (q28.run (q30.run (q38.run i)))) q52 q53 :); have q55 := (Transfer.tr_eq _ _ (q37 * M) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q51 _ q54) q49 :);
          (Transfer.tr_and _ _ _ _ q50 q55 :) :); have q57 := (@Transfer.tr_ex q30.stage q14 (fun i => Matrix (q2 (q5.run (q11.run (q28.run (q30.run i))))) (q2 (q5.run (q11.run (q28.run (q30.run i))))) ↥D.K) (fun b => M * b = 1 ∧ b * M = 1)
          (fun i b => q12 (q28.run (q30.run i)) * b = 1 ∧ b * q12 (q28.run (q30.run i)) = 1) q36 q56 :); have q59 := (fun (q58 : ShelfModel.Sample) => q0 _ _ _ (q29 (q30.run q58)) (q31 q58) :); (Transfer.doneBase q30.stage _
          (Transfer.finish _ _ q57 q59) :) :); (Transfer.discharge _ _ (DecEqObj A) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ A _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ A _
          (Rep.reidx (Rep.reidx q3 q5) q11) q28))) q61 :) :); (Transfer.dischargeProof _ _ _ h _ q27 q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11.stage Type ℕ) q64 :) :); (Transfer.discharge _ _ q14 _ _ q10 q66 :) :);
          (Transfer.discharge _ _ (FintObj A) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ A _ q2 (@Transfer.Prog.models_empty q1) q3)) q67 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q69 :)
        exact Transfer.doneClose _ _ q71); rename_i qc0; clear A qc0 p M e h; intro A capture M capture h capture)
    rw [← isUnit_iff_exists, Matrix.isUnit_iff_rank_card, Nat.card_eq_fintype_card]
    exact h.1
  · simp [e]
  · rw [e, Op.inflate_integral]
    (suffices q0 : ∀ {A : Type} (capture : Fintype A) (M : Matrix A A ↥D.K) (capture_1 : ℕ), (Matrix.rank M = Fintype.card A ∧ (∀ (i j : A), IsIntegral ℤ (M i j)) ∧ ∀ (i j : A) (v : Arch ↥D.K), ‖DFunLike.coe v (M i j)‖ ≤ Real.exp
       (Nat.cast capture_1 * c)) → ∀ (i j : A) (g : Gate), IsIntegral ℤ (DFunLike.coe (Matrix.map M (MonoidAlgebra.single 1) i j).coeff g) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        let q13 := HMatrix A A ↥D.K
        let q19 : (Hy ℝ) := hnatCast D.n
        have q30 := @Op.ofMatrix._proof_1 A ↥D.K Gate (IntermediateField.toField D.K) Gate.instGroup M
        have q45 := fun (q1 : ShelfModel.Stage) => have q43 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q41 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fintype (q2 (q4.run i))) (q6 : Rep q4.stage
          (I := FintObj A) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q4.run i))) idxFin q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run i))
          (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run i)) q7 (Rep.reidx q3 q4) :);
          have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q8 :); have q40 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Matrix (q2 (q4.run (q10.run i))) (q2 (q4.run (q10.run i))) ↥D.K)
          (q12 : Rep q10.stage M q11) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx
          (Rep.reidx q3 q4) q10) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj A) _ idxFin _ (fun i => q5 (q10.run i)) q16 (Rep.reidx q6 q10) :); have q18 := (Transfer.Prog.models_push _ (fun ρ =>
          Matrix ρ.1.2 ρ.1.2 ↥D.K) q13 _ M _ q11 q17 q12 :); have q38 := (fun (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q10.stage D.n q14) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ q14
          (@Transfer.Prog.models_empty q10.stage) q15 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast D.n) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q19 _ (fun i =>
          Nat.cast (q14 i)) (@Transfer.Prog.models_empty q10.stage) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std c) _ (fun i => c) q22 (@Transfer.tr_std q10.stage ℝ c) :);
          have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q19 (std c)) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (q19 * std c) _ (fun i => Nat.cast (q14 i) * c) q18 q24 :);
          have q26 := (Transfer.Prog.tr_readProp _ (fun (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × Matrix ρ.1.2 ρ.1.2 ↥D.K) × ℝ) => @And (@Eq ℕ (@Matrix.rank ρ.1.1.1.2 ρ.1.1.1.2 ↥D.K ρ.1.1.2 _ ρ.1.2)
          (@Fintype.card ρ.1.1.1.2 ρ.1.1.2)) ((∀ (i j : ρ.1.1.1.2), IsIntegral ℤ (ρ.1.2 i j)) ∧ ∀ (i j : ρ.1.1.1.2) (v : Arch ↥D.K), ‖DFunLike.coe v (ρ.1.2 i j)‖ ≤ Real.exp ρ.2)) _ _ q25 :); have q37 := (fun (q27 : Reidx q10.stage)
          (q28 : ∀ (i : ShelfModel.Sample), Matrix.rank (q11 (q27.run i)) = Fintype.card (q2 (q4.run (q10.run (q27.run i)))) ∧ (∀ (i_1 j : q2 (q4.run (q10.run (q27.run i)))), IsIntegral ℤ (q11 (q27.run i) i_1 j)) ∧ ∀ (i_1 j : q2 (q4.run
          (q10.run (q27.run i)))) (v : Arch ↥D.K), ‖DFunLike.coe v (q11 (q27.run i) i_1 j)‖ ≤ Real.exp (Nat.cast (q14 (q27.run i)) * c)) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i =>
          q2 (q4.run (q10.run (q27.run i)))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q27) :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ q30 _ (@Transfer.Prog.models_push _ _ _ q13 _ M _ _ q29
          (@Rep.reidx _ q13 _ M q11 q12 q27)) :); have q32 := (@Transfer.Prog.models_push q27.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra (↥D.K) Gate)) (opObj A (↥D.K) Gate) (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) (GermKit.U.standard Type) Transfer.Prog.empty A) (Op.ofMatrix M) (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run (q27.run i)))⟩) (fun i => Matrix.map (q11 (q27.run i)) (MonoidAlgebra.single 1)) q29 q31 :);
          have q33 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.2) (g : Gate), IsIntegral ℤ (DFunLike.coe (ρ.2 i j).coeff g)) _ _ q32 :); have q35 := (fun (q34 : ShelfModel.Sample) => q0 _ _ _ (q28 q34) :);
          have q36 := (Transfer.finish (Op.Integral (G := Gate) (Op.ofMatrix M)) _ q33 q35 :); (Transfer.doneBase q27.stage _ q36 :) :); (Transfer.dischargeProof _ _ _ h _ q26 q37 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q10.stage Type ℕ) q38 :) :); (Transfer.discharge _ _ q13 _ _ q9 q40 :) :); (Transfer.discharge _ _ (FintObj A) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ A _ q2
          (@Transfer.Prog.models_empty q1) q3)) q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q43 :)
        exact Transfer.doneClose _ _ q45); rename_i qc0; clear A qc0 p M e h; intro A capture M capture h)
    intro i j g
    simp only [Matrix.map_apply, MonoidAlgebra.coeff_single]
    classical
    rw [Finsupp.single_apply]
    split
    · exact h.2.1 ..
    · exact isIntegral_zero
  · rw [e, Op.inflate_bdd]
    (suffices q0 : ∀ {A : Type} (capture : Fintype A) (M : Matrix A A ↥D.K) (capture_1 : ℕ), (Matrix.rank M = Fintype.card A ∧ (∀ (i j : A), IsIntegral ℤ (M i j)) ∧ ∀ (i j : A) (v : Arch ↥D.K), ‖DFunLike.coe v (M i j)‖ ≤ Real.exp
       (Nat.cast capture_1 * c)) → ∀ (i j : A) (g : Gate) (v : Arch ↥D.K), ‖DFunLike.coe v (DFunLike.coe (Matrix.map M (MonoidAlgebra.single 1) i j).coeff g)‖ ≤ Real.exp (Nat.cast capture_1 * c) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        let q13 := HMatrix A A ↥D.K
        let q19 : (Hy ℝ) := hnatCast D.n
        let q25 := q19 * std c
        have q31 := @Op.ofMatrix._proof_1 A ↥D.K Gate (IntermediateField.toField D.K) Gate.instGroup M
        let q33 := opObj A (↥D.K) Gate
        have q51 := fun (q1 : ShelfModel.Stage) => have q49 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q47 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fintype (q2 (q4.run i))) (q6 : Rep q4.stage
          (I := FintObj A) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q4.run i))) idxFin q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run i))
          (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run i)) q7 (Rep.reidx q3 q4) :);
          have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q8 :); have q46 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Matrix (q2 (q4.run (q10.run i))) (q2 (q4.run (q10.run i))) ↥D.K)
          (q12 : Rep q10.stage M q11) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx
          (Rep.reidx q3 q4) q10) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj A) _ idxFin _ (fun i => q5 (q10.run i)) q16 (Rep.reidx q6 q10) :); have q18 := (Transfer.Prog.models_push _ (fun ρ =>
          Matrix ρ.1.2 ρ.1.2 ↥D.K) q13 _ M _ q11 q17 q12 :); have q44 := (fun (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q10.stage D.n q14) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ q14
          (@Transfer.Prog.models_empty q10.stage) q15 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast D.n) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q19 _ (fun i =>
          Nat.cast (q14 i)) (@Transfer.Prog.models_empty q10.stage) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std c) _ (fun i => c) q22 (@Transfer.tr_std q10.stage ℝ c) :);
          have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q19 (std c)) _ q23 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q25 _ (fun i => Nat.cast (q14 i) * c) q18 q24 :);
          have q27 := (Transfer.Prog.tr_readProp _ (fun (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × Matrix ρ.1.2 ρ.1.2 ↥D.K) × ℝ) => @And (@Eq ℕ (@Matrix.rank ρ.1.1.1.2 ρ.1.1.1.2 ↥D.K ρ.1.1.2 _ ρ.1.2)
          (@Fintype.card ρ.1.1.1.2 ρ.1.1.2)) ((∀ (i j : ρ.1.1.1.2), IsIntegral ℤ (ρ.1.2 i j)) ∧ ∀ (i j : ρ.1.1.1.2) (v : Arch ↥D.K), ‖DFunLike.coe v (ρ.1.2 i j)‖ ≤ Real.exp ρ.2)) _ _ q26 :); have q43 := (fun (q28 : Reidx q10.stage)
          (q29 : ∀ (i : ShelfModel.Sample), Matrix.rank (q11 (q28.run i)) = Fintype.card (q2 (q4.run (q10.run (q28.run i)))) ∧ (∀ (i_1 j : q2 (q4.run (q10.run (q28.run i)))), IsIntegral ℤ (q11 (q28.run i) i_1 j)) ∧ ∀ (i_1 j : q2 (q4.run
          (q10.run (q28.run i)))) (v : Arch ↥D.K), ‖DFunLike.coe v (q11 (q28.run i) i_1 j)‖ ≤ Real.exp (Nat.cast (q14 (q28.run i)) * c)) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i =>
          q2 (q4.run (q10.run (q28.run i)))) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q28) :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ q31 _ (@Transfer.Prog.models_push _ _ _ q13 _ M _ _ q30
          (@Rep.reidx _ q13 _ M q11 q12 q28)) :); have q34 := (@Transfer.Prog.models_push q28.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra (↥D.K) Gate)) q33 (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty A) (Op.ofMatrix M) (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run (q28.run i)))⟩) (fun i => Matrix.map (q11 (q28.run i)) (MonoidAlgebra.single 1)) q30 q32 :);
          have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q19 _ (fun i => Nat.cast (q14 (q28.run i))) (@Transfer.Prog.models_empty q28.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
          (@hnatCast._proof_1 ℝ Real.instNatCast D.n) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q28.stage) (@Rep.reidx _ _ _ _ q14 q15 q28))) :); have q36 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) (fixed ℝ) _ (std c) _ (fun i => c) q35 (@Transfer.tr_std q28.stage ℝ c) :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q19 (std c)) _ q36 :); have q38 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) (fixed ℝ) _ q25 _ (fun i => Nat.cast (q14 (q28.run i)) * c) q34 q37 :); have q39 := (@Transfer.Prog.tr_readProp q28.stage ((_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra (↥D.K) Gate)) × ℝ) (fun ρ =>
          ∀ (i j : ρ.1.1.2) (g : Gate) (v : Arch ↥D.K), ‖DFunLike.coe v (DFunLike.coe (ρ.1.2 i j).coeff g)‖ ≤ Real.exp ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra (↥D.K) Gate)) (fun ρ => ℝ)
          (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra (↥D.K) Gate)) q33 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) (Op.ofMatrix M)) q25)
          (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run (q28.run i)))⟩, Matrix.map (q11 (q28.run i)) (MonoidAlgebra.single 1)⟩, Nat.cast (q14 (q28.run i)) * c⟩) q38 :); have q41 := (fun (q40 : ShelfModel.Sample) => q0 _ _ _ (q29 q40) :);
          have q42 := (Transfer.finish (Op.Bdd (G := Gate) (Op.ofMatrix M) q25) _ q39 q41 :); (Transfer.doneBase q28.stage _ q42 :) :); (Transfer.dischargeProof _ _ _ h _ q27 q43 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q10.stage Type ℕ) q44 :) :); (Transfer.discharge _ _ q13 _ _ q9 q46 :) :); (Transfer.discharge _ _ (FintObj A) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ A _ q2
          (@Transfer.Prog.models_empty q1) q3)) q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q49 :)
        exact Transfer.doneClose _ _ q51); rename_i qc0; clear A qc0 p M e h; intro A capture M capture h)
    intro i j g v
    classical
    simp only [Matrix.map_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split
    · exact h.2.2 ..
    · simpa using (Real.exp_nonneg _)

variable [NeZero d] {a b : ℝ}

lemma tor_valid (p : HP D.S (HCoordV u d j)) (hd : d ∣ u.D) (hlt : d < u.D)
    (hj : Sized D.n j a) (t : u.Γ) :
    (tor J p t).Valid (2 * a * u.L^1000) := by
  have ha := hj.pos
  have hL := u.L_pos
  refine valid_of_matrix p (Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix (CoordV u d (delta% ρ.2)) (CoordV u d (delta% ρ.2)) ↥D.K) (fun ρ => J.tor d (delta% ρ.2) t) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
    (fixed ℕ) Transfer.Prog.empty j) (HMatrix (HCoordV u d j) (HCoordV u d j) ↥D.K) (by
                               (set_option backward.isDefEq.respectTransparency false in
                                let q6 := u.dim + 1
                                have q7 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow q6 j
                                have q19 := @ActDataV.nf u D
                                have q20 := @ActDataV.gal u D
                                have q24 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (ParamV.Grid u d)) _ (fun i => ParamV.Grid u d)
                                  (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type (ParamV.Grid u d)) :); have q22 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 j q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                  (fixed ℕ) _ j _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (j ^ q6 :) _ (fun i => q2 i ^ q6 :) (@Transfer.Prog.models_empty q1)
                                  (Transfer.Prog.rep_read _ _ _ _ _ q7 _ q4) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                  (HFin (j ^ q6) :) _ (fun i => Fin (q2 i ^ q6) :) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q12 := (Transfer.Prog.models_push _
                                  (fun ρ => Type) (GermKit.U.standard Type) _ (HFin j) _ (fun i => Fin (q2 i)) q10 q11 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q12 :); have q14 := (Transfer.Prog.models_push _
                                  (fun ρ => Type) (GermKit.U.standard Type) _ (HPadV u.dim j) _ (fun i => Fin (q2 i ^ q6) × Fin (q2 i) :) q5 q13 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q14 :);
                                  have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HCoordV u d j) _ (fun i => ParamV.Grid u d × Fin (q2 i ^ q6) × Fin (q2 i) :) (@Transfer.Prog.models_empty q1) q15 :);
                                  have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HCoordV u d j) _ (fun i => ParamV.Grid u d × Fin (q2 i ^ q6) × Fin (q2 i) :) q16 q15 :);
                                  have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q17 :); have q21 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix (CoordV u d ρ.2) (CoordV u d ρ.2) ↥D.K)
                                  (fun ρ => J.tor d ρ.2 t) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty j) (HMatrix (HCoordV u d j) (HCoordV u d j) ↥D.K) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q18 :);
                                  (Transfer.doneBase q1 _ q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q22 :)
                                exact Transfer.doneClose _ _ q24))) rfl (by positivity) ?_
  have h := hj.dyadic_atTop (J.tor_good d hd hlt)
  have hb := hj.upper
  (suffices q0 : ∀ {x17 : ℕ}, (∀ (t : ParamV.Γ u), TorGoodV D.arena d x17 t (J.tor d x17 t)) → ∀ (capture : ℕ), (Nat.cast x17 ≤ Nat.cast (nat_lit 2) * (Nat.cast capture * a)) → @And (@Eq ℕ (@Matrix.rank (ParamV.Grid u d × Fin
     (x17 ^ (u.dim + 1)) × Fin x17) (ParamV.Grid u d × Fin (x17 ^ (u.dim + 1)) × Fin x17) ↥D.K (@inferInstance (Fintype (ParamV.Grid u d × Fin (x17 ^ (u.dim + 1)) × Fin x17)) (@instFintypeProd (ParamV.Grid u d) (Fin
     (x17 ^ (u.dim + 1)) × Fin x17) inferInstance (@inferInstance (Fintype (Fin (x17 ^ (u.dim + 1)) × Fin x17)) (@instFintypeProd (Fin (x17 ^ (u.dim + 1))) (Fin x17) inferInstance inferInstance)))) Field.toSemifield.toCommSemiring
     (J.tor d x17 t)) (@Fintype.card (ParamV.Grid u d × Fin (x17 ^ (u.dim + 1)) × Fin x17) (@inferInstance (Fintype (ParamV.Grid u d × Fin (x17 ^ (u.dim + 1)) × Fin x17)) (@instFintypeProd (ParamV.Grid u d) (Fin
     (x17 ^ (u.dim + 1)) × Fin x17) inferInstance (@inferInstance (Fintype (Fin (x17 ^ (u.dim + 1)) × Fin x17)) (@instFintypeProd (Fin (x17 ^ (u.dim + 1))) (Fin x17) inferInstance inferInstance)))))) (@And (∀ (i : ParamV.Grid u d × Fin
     (x17 ^ (u.dim + 1)) × Fin x17), ∀ (x22 : ParamV.Grid u d × Fin (x17 ^ (u.dim + 1)) × Fin x17), @IsIntegral ℤ ↥D.K _ _ (Ring.toIntAlgebra ↥D.K) (J.tor d x17 t i x22)) (∀ (i j : ParamV.Grid u d × Fin (x17 ^ (u.dim + 1)) × Fin x17)
     (v : Arch ↥D.K), ‖DFunLike.coe v (J.tor d x17 t i j)‖ ≤ Real.exp (Nat.cast capture * (2 * a * ParamV.L u ^ 1000)))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q6 := @ActDataV.nf u D
      have q7 := @ActDataV.gal u D
      let q12 := fixed ℝ
      have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q15 : (Hy ℝ) := hnatCast D.n
      let q16 := q15 * std a
      let q30 := GermKit.U.standard Type
      let q31 := fixed (ParamV.Grid u d)
      have q33 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (u.dim + 1) j
      let q35 := j ^ (u.dim + 1)
      let q38 := HFin q35
      let q42 := HPadV u.dim j
      let q45 := HCoordV u d j
      have q47 := @instHIdxProdObj._proof_1 q31 q42 (instHIdxFixedOfFintypeOfDecidableEq (ParamV.Grid u d)) instHIdxProdObj
      have q48 := @instHIdxFixedOfFintypeOfDecidableEq._proof_1 (ParamV.Grid u d) GridV.instFintype
      have q51 := @instHIdxProdObj._proof_1 q38 (HFin j) (instHIdxHFin q35) (instHIdxHFin j)
      let q72 := Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty j
      let q73 := HMatrix q45 q45 ↥D.K
      have q77 := fun (q58 : ShelfModel.Stage) => have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q30 _ q31 _ (fun i => ParamV.Grid u d) (@Transfer.Prog.models_empty q58) (@Transfer.tr_std q58 Type (ParamV.Grid u d)) :);
        have q75 := (fun (q59 : ShelfModel.Sample → ℕ) (q60 : Rep q58 j q59) => have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q59 (@Transfer.Prog.models_empty q58) q60 :); have q63 := (Transfer.Prog.models_push _
        (fun ρ => Type) q30 _ q38 _ (fun i => Fin (q59 i ^ (u.dim + 1))) (@Transfer.Prog.models_empty q58) (@Transfer.Prog.rep_readType q58 _ _ _ _ (@Transfer.Prog.models_push q58 (PUnit.{1}) _ _ _ q35 _ _ (@Transfer.Prog.models_empty q58)
        (@Transfer.Prog.rep_read q58 _ _ _ _ _ q33 _ q61))) :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q61 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q30 _ (HFin j) _ (fun i => Fin
        (q59 i)) q63 q64 :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q30 _ q42 _ (fun i => Fin (q59 i ^ (u.dim + 1)) × Fin (q59 i)) q62 q66 :);
        have q68 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q30 _ q45 _ (fun i => ParamV.Grid u d × Fin (q59 i ^ (u.dim + 1)) × Fin (q59 i))
        (@Transfer.Prog.models_empty q58) q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q30 _ q45 _ (fun i => ParamV.Grid u d × Fin (q59 i ^ (u.dim + 1)) × Fin (q59 i)) q69 q68 :);
        have q71 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q70 :); have q74 := (@Transfer.Prog.fits q58 ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix (CoordV u d ρ.2) (CoordV u d ρ.2) ↥D.K) (fun ρ =>
        J.tor d ρ.2 t) q72 q73 (fun i => ⟨PUnit.unit, q59 i⟩) q61 q71 :); (Transfer.doneBase q58 _ q74 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q58 Type ℕ) q75 :)
      have q79 := Transfer.doneClose _ _ q77
      let q80 := Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix (CoordV u d ρ.2) (CoordV u d ρ.2) ↥D.K) (fun ρ => J.tor d ρ.2 t) q72 q73 q79
      let q82 := std (2 * a * ParamV.L u ^ 1000)
      let q86 := q15 * q82
      have q99 := fun (q1 : ShelfModel.Stage) => have q97 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 j q2) => have q95 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample) (t : ParamV.Γ u), TorGoodV D.arena d (q2 (q4.run i)) t
        (J.tor d (q2 (q4.run i)) t)) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
        have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast j) _ q10 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (hnatCast j) _ (fun i => Nat.cast (q2 (q4.run i)))
        (@Transfer.Prog.models_empty q4.stage) q11 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage ℝ (Nat.cast 2)) :);
        have q93 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q4.stage D.n q8) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ q8 (@Transfer.Prog.models_empty q4.stage) q9 :);
        have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast D.n) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q15 _ (fun i => Nat.cast (q8 i))
        (@Transfer.Prog.models_empty q4.stage) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (std a) _ (fun i => a) q20 (@Transfer.tr_std q4.stage ℝ a) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℝ Real.instMul q15 (std a)) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q16 _ (fun i => Nat.cast (q8 i) * a) q17 q22 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℝ Real.instMul 2 q16) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (2 * q16) _ (fun i => Nat.cast 2 * (Nat.cast (q8 i) * a)) q13 q24 :); have q26 := (Transfer.Prog.tr_readProp _
        (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q25 :); have q92 := (fun (q27 : Reidx q4.stage) (q28 : ∀ (i : ShelfModel.Sample), Nat.cast (q2 (q4.run (q27.run i))) ≤ Nat.cast 2 * (Nat.cast (q8 (q27.run i)) * a)) =>
        have q29 := (@Transfer.tr_std q27.stage Type (ParamV.Grid u d) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q30 _ q31 _ (fun i => ParamV.Grid u d) (@Transfer.Prog.models_empty q27.stage) q29 :);
        have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ (fun i => q2 (q4.run (q27.run i))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx q3 q4) q27) :); have q36 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ q35 _ (fun i => q2 (q4.run (q27.run i)) ^ (u.dim + 1)) (@Transfer.Prog.models_empty q27.stage) (Transfer.Prog.rep_read _ _ _ _ _ q33 _ q34) :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q36 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q30 _ q38 _ (fun i => Fin (q2 (q4.run (q27.run i)) ^ (u.dim + 1))) (@Transfer.Prog.models_empty q27.stage) q37 :);
        have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q30 _ (HFin j) _ (fun i => Fin (q2 (q4.run (q27.run i)))) q39 (@Transfer.Prog.rep_readType _ _ _ _ _ q34) :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q40 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q30 _ q42 _ (fun i => Fin (q2 (q4.run (q27.run i)) ^ (u.dim + 1)) × Fin (q2 (q4.run (q27.run i)))) q32 q41 :);
        have q44 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q43 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q30 _ q45 _ (fun i => ParamV.Grid u d × Fin (q2 (q4.run (q27.run i)) ^ (u.dim + 1)) × Fin (q2
        (q4.run (q27.run i)))) (@Transfer.Prog.models_empty q27.stage) q44 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ q48 _ (@Transfer.Prog.models_empty q27.stage) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2)
        (FintObj q31) _ idxFin _ (fun i => inferInstance) q43 q49 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_1 q35) _ q36 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2)
        (FintObj q38) _ idxFin _ (fun i => inferInstance) q40 q52 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_1 j) _ q34 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj
        (HFin j)) _ idxFin _ (fun i => inferInstance) q53 q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q42) _ idxFin _ (fun i => inferInstance) q50 (Transfer.Prog.rep_read _ _ _ _ _ q51 _ q55) :);
        have q57 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj q45) _ idxFin _ (fun i => inferInstance) q46 (Transfer.Prog.rep_read _ _ _ _ _ q47 _ q56) :); have q78 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q77) _ q34 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 ↥D.K) q73 _ q80 _ (fun i => J.tor d (q2 (q4.run (q27.run i))) t) q57 q78 :); have q83 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q12 _ q15 _ (fun i => Nat.cast (q8 (q27.run i))) (@Transfer.Prog.models_empty q27.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q12 (@hnatCast._proof_1 ℝ Real.instNatCast D.n) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q27.stage) (@Rep.reidx _ _ _ _ q8 q9 q27))) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q82 _ (fun i => 2 * a * ParamV.L u ^ 1000) q83
        (@Transfer.tr_std _ ℝ _) :); have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q15 q82) _ q84 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q86 _ (fun i => Nat.cast (q8
        (q27.run i)) * (2 * a * ParamV.L u ^ 1000)) q81 q85 :); have q88 := (Transfer.Prog.tr_readProp _ (fun (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × Matrix ρ.1.2 ρ.1.2 ↥D.K) × ℝ) => @And (@Eq ℕ
        (@Matrix.rank ρ.1.1.1.2 ρ.1.1.1.2 ↥D.K ρ.1.1.2 _ ρ.1.2) (@Fintype.card ρ.1.1.1.2 ρ.1.1.2)) ((∀ (i j : ρ.1.1.1.2), IsIntegral ℤ (ρ.1.2 i j)) ∧ ∀ (i j : ρ.1.1.1.2) (v : Arch ↥D.K), ‖DFunLike.coe v
        (ρ.1.2 i j)‖ ≤ Real.exp ρ.2)) _ _ q87 :); have q90 := (fun (q89 : ShelfModel.Sample) => q0 (q5 (q27.run q89)) _ (q28 q89) :); (Transfer.doneBase q27.stage _ (Transfer.finish (sane q80 q86) _ q88 q90) :) :);
        (Transfer.dischargeProof _ _ _ hb _ q26 q92 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℕ) q93 :) :); (Transfer.dischargeProof _ _ _ h _ (@Transfer.Prog.tr_readProp q1 _ _ _ _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ j _ q2 (@Transfer.Prog.models_empty q1) q3)) q95 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q97 :)
      exact Transfer.doneClose _ _ q99); clear j tor_valid p hj h hb; intro j h capture hb)
  have hg := h t
  refine ⟨hg.rank, hg.integral, fun i j v => (hg.bound i j v).trans ?_⟩
  apply Real.exp_le_exp.mpr
  apply (mul_le_mul_of_nonneg_right hb (pow_pos hL _).le).trans
  exact (by apply le_of_eq; ring)

lemma formal_valid (p : HP D.S (HCoordV u d j ×ᵢ HFin k)) (hd : d = u.D) (axis : Fin u.dim)
    (hj : Sized D.n j a) (hk : Sized D.n k b) :
    (formal J p axis).Valid (2 * (a + b) * u.L^2) := by
  subst d
  have ha := hj.pos
  have hb := hk.pos
  refine valid_of_matrix p (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Matrix (CoordV u (ParamV.D u) (delta% (delta% ρ.1).2) × Fin (delta% ρ.2)) (CoordV u (ParamV.D u) (delta% (delta% ρ.1).2) × Fin (delta% ρ.2)) ↥D.K)
    (fun ρ => J.formal (ParamV.D u) (delta% (delta% ρ.1).2) (delta% ρ.2) axis) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty j) k) (HMatrix (ProdObj
    (HCoordV u (ParamV.D u) j) (HFin k)) (ProdObj (HCoordV u (ParamV.D u) j) (HFin k)) ↥D.K) (by
                               (set_option backward.isDefEq.respectTransparency false in
                                let q9 := GermKit.U.standard Type
                                let q11 := u.dim + 1
                                have q12 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow q11 j
                                let q26 := ProdObj (HCoordV u (ParamV.D u) j) (HFin k)
                                have q30 := @ActDataV.nf u D
                                have q31 := @ActDataV.gal u D
                                have q37 := fun (q1 : ShelfModel.Stage) => have q8 := (@Transfer.tr_std q1 Type (ParamV.Grid u (ParamV.D u)) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ (fixed (ParamV.Grid u
                                  (ParamV.D u))) _ (fun i => ParamV.Grid u (ParamV.D u)) (@Transfer.Prog.models_empty q1) q8 :); have q35 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 j q2) => have q6 := (Transfer.Prog.models_push _
                                  (fun ρ => ℕ) (fixed ℕ) _ j _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (j ^ q11 :) _ (fun i => q2 i ^ q11 :)
                                  (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q12 _ q6) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ =>
                                  Type) q9 _ (HFin (j ^ q11) :) _ (fun i => Fin (q2 i ^ q11) :) (@Transfer.Prog.models_empty q1) q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q6 :);
                                  have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ (HFin j) _ (fun i => Fin (q2 i)) q15 q16 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q17 :);
                                  have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ (HPadV u.dim j) _ (fun i => Fin (q2 i ^ q11) × Fin (q2 i) :) q10 q18 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                  ρ.1.2 × ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ (HCoordV u (ParamV.D u) j) _ (fun i => ParamV.Grid u (ParamV.D u) × Fin (q2 i ^ q11) × Fin (q2 i) :)
                                  (@Transfer.Prog.models_empty q1) q20 :); have q33 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 k q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q4 q6 q5 :);
                                  have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q22 :);
                                  have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ (HFin k) _ (fun i => Fin (q4 i)) q21 q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q24 :);
                                  have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ q26 _ (fun i => (ParamV.Grid u (ParamV.D u) × Fin (q2 i ^ q11) × Fin (q2 i)) × Fin (q4 i) :) (@Transfer.Prog.models_empty q1) q25 :);
                                  have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ q26 _ (fun i => (ParamV.Grid u (ParamV.D u) × Fin (q2 i ^ q11) × Fin (q2 i)) × Fin (q4 i) :) q27 q25 :);
                                  have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q28 :); have q32 := (@Transfer.Prog.fits q1 ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Matrix (CoordV u
                                  (ParamV.D u) ρ.1.2 × Fin ρ.2) (CoordV u (ParamV.D u) ρ.1.2 × Fin ρ.2) ↥D.K) (fun ρ => J.formal (ParamV.D u) ρ.1.2 ρ.2 axis) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ)
                                  (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty j) k) (HMatrix q26 q26 ↥D.K) (fun i => ⟨⟨PUnit.unit, q2 i⟩, q4 i⟩) q7 q29 :); (Transfer.doneBase q1 _ q32 :) :);
                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q35 :)
                                exact Transfer.doneClose _ _ q37))) rfl (by positivity) ?_
  have h := hj.dyadic_atTop J.formal_good
  have h₁ := hj.upper
  have h₂ := hk.upper
  (suffices q0 : ∀ {j : ℕ}, (∀ (k : ℕ) (axis : Fin u.dim), FormalGoodV D.arena (ParamV.D u) j k (J.formal
     (ParamV.D u) j k axis)) → ∀ (capture : ℕ), Nat.cast j ≤ Nat.cast 2 * (Nat.cast capture * a) → ∀ {k : ℕ}, Nat.cast k ≤ Nat.cast 2 * (Nat.cast capture * b) → Matrix.rank (J.formal (ParamV.D u) j k axis) = Fintype.card ((ParamV.Grid u
     (ParamV.D u) × Fin (j ^ (u.dim + 1)) × Fin j) × Fin k) ∧ (∀ (i j_1 : (ParamV.Grid u (ParamV.D u) × Fin (j ^ (u.dim + 1)) × Fin j) × Fin k), IsIntegral ℤ (J.formal (ParamV.D u) j k axis i j_1)) ∧ ∀ (i j_1 : (ParamV.Grid u
     (ParamV.D u) × Fin (j ^ (u.dim + 1)) × Fin j) × Fin k) (v : Arch ↥D.K), ‖DFunLike.coe v (J.formal (ParamV.D u) j k axis i j_1)‖ ≤ Real.exp (Nat.cast capture * (2 * (a + b) * ParamV.L u ^ 2)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q6 := @ActDataV.nf u D
      have q7 := @ActDataV.gal u D
      have q8 := ParamV.instNeZeroNatD u
      let q11 := D.n
      let q14 := fixed ℝ
      have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q17 : (Hy ℝ) := hnatCast q11
      let q18 := q17 * std a
      let q36 := q17 * std b
      let q48 := GermKit.U.standard Type
      let q49 := fixed (ParamV.Grid u (ParamV.D u))
      have q51 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (u.dim + 1) j
      let q53 := j ^ (u.dim + 1)
      let q56 := HFin q53
      let q60 := HPadV u.dim j
      let q63 := HCoordV u (ParamV.D u) j
      let q69 := ProdObj q63 (HFin k)
      have q71 := @instHIdxProdObj._proof_1 q63 (HFin k) instHIdxProdObj (instHIdxHFin k)
      have q72 := @instHIdxProdObj._proof_1 q49 q60 (instHIdxFixedOfFintypeOfDecidableEq (ParamV.Grid u (ParamV.D u))) instHIdxProdObj
      have q73 := @instHIdxFixedOfFintypeOfDecidableEq._proof_1 (ParamV.Grid u (ParamV.D u)) GridV.instFintype
      have q76 := @instHIdxProdObj._proof_1 q56 (HFin j) (instHIdxHFin q53) (instHIdxHFin j)
      let q109 := HMatrix q69 q69 ↥D.K
      let q110 := Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty j) k
      have q116 := fun (q86 : ShelfModel.Stage) => have q93 := (@Transfer.tr_std q86 Type (ParamV.Grid u (ParamV.D u)) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q48 _ q49 _ (fun i => ParamV.Grid u (ParamV.D u))
        (@Transfer.Prog.models_empty q86) q93 :); have q114 := (fun (q87 : ShelfModel.Sample → ℕ) (q88 : Rep q86 j q87) => have q91 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q87 (@Transfer.Prog.models_empty q86) q88 :);
        have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q48 _ q56 _ (fun i => Fin (q87 i ^ (u.dim + 1))) (@Transfer.Prog.models_empty q86) (@Transfer.Prog.rep_readType q86 _ _ _ _ (@Transfer.Prog.models_push q86
        (PUnit.{1}) _ _ _ q53 _ _ (@Transfer.Prog.models_empty q86) (@Transfer.Prog.rep_read q86 _ _ _ _ _ q51 _ q91))) :); have q96 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q91 :); have q97 := (Transfer.Prog.models_push _
        (fun ρ => Type) q48 _ (HFin j) _ (fun i => Fin (q87 i)) q95 q96 :); have q98 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) q48 _ q60 _ (fun i => Fin
        (q87 i ^ (u.dim + 1)) × Fin (q87 i)) q94 q98 :); have q100 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) q48 _ q63 _ (fun i => ParamV.Grid u
        (ParamV.D u) × Fin (q87 i ^ (u.dim + 1)) × Fin (q87 i)) (@Transfer.Prog.models_empty q86) q100 :); have q112 := (fun (q89 : ShelfModel.Sample → ℕ) (q90 : Rep q86 k q89) => have q92 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ k _ q89 q91 q90 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q89 (@Transfer.Prog.models_empty q86) q90 :); have q103 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q102 :);
        have q104 := (Transfer.Prog.models_push _ (fun ρ => Type) q48 _ (HFin k) _ (fun i => Fin (q89 i)) q101 q103 :); have q105 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q104 :); have q106 := (Transfer.Prog.models_push _
        (fun ρ => Type) q48 _ q69 _ (fun i => (ParamV.Grid u (ParamV.D u) × Fin (q87 i ^ (u.dim + 1)) × Fin (q87 i)) × Fin (q89 i)) (@Transfer.Prog.models_empty q86) q105 :); have q107 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q48 _ q69 _ (fun i => (ParamV.Grid u (ParamV.D u) × Fin (q87 i ^ (u.dim + 1)) × Fin (q87 i)) × Fin (q89 i)) q106 q105 :); have q108 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q107 :);
        have q111 := (@Transfer.Prog.fits q86 ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Matrix (CoordV u (ParamV.D u) ρ.1.2 × Fin ρ.2) (CoordV u (ParamV.D u) ρ.1.2 × Fin ρ.2) ↥D.K) (fun ρ => J.formal (ParamV.D u) ρ.1.2 ρ.2 axis) q110 q109
        (fun i => ⟨⟨PUnit.unit, q87 i⟩, q89 i⟩) q92 q108 :); (Transfer.doneBase q86 _ q111 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q86 Type ℕ) q112 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q86 Type ℕ) q114 :)
      have q118 := Transfer.doneClose _ _ q116
      let q119 := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Matrix (CoordV u (ParamV.D u) ρ.1.2 × Fin ρ.2) (CoordV u (ParamV.D u) ρ.1.2 × Fin ρ.2) ↥D.K) (fun ρ => J.formal (ParamV.D u) ρ.1.2 ρ.2 axis) q110 q109 q118
      let q121 := std (2 * (a + b) * ParamV.L u ^ 2)
      let q127 := q17 * q121
      have q144 := fun (q1 : ShelfModel.Stage) => have q142 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 j q2) => have q140 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample) (k : ℕ) (axis : Fin u.dim), FormalGoodV D.arena
        (ParamV.D u) (q2 (q4.run i)) k (J.formal (ParamV.D u) (q2 (q4.run i)) k axis)) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
        (Rep.reidx q3 q4) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast j) _ q12 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ (hnatCast j) _ (fun i => Nat.cast (q2 (q4.run i)))
        (@Transfer.Prog.models_empty q4.stage) q13 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage ℝ (Nat.cast 2)) :);
        have q138 := (fun (q9 : ShelfModel.Sample → ℕ) (q10 : Rep q4.stage q11 q9) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _ q9 (@Transfer.Prog.models_empty q4.stage) q10 :);
        have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q11) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ q17 _ (fun i => Nat.cast (q9 i))
        (@Transfer.Prog.models_empty q4.stage) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ (std a) _ (fun i => a) q22 (@Transfer.tr_std q4.stage ℝ a) :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℝ Real.instMul q17 (std a)) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ q18 _ (fun i => Nat.cast (q9 i) * a) q19 q24 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℝ Real.instMul 2 q18) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ (2 * q18) _ (fun i => Nat.cast 2 * (Nat.cast (q9 i) * a)) q15 q26 :); have q28 := (Transfer.Prog.tr_readProp _
        (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q27 :); have q137 := (fun (q29 : Reidx q4.stage) (q30 : ∀ (i : ShelfModel.Sample), Nat.cast (q2 (q4.run (q29.run i))) ≤ Nat.cast 2 * (Nat.cast (q9 (q29.run i)) * a)) =>
        have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q29.stage) (@Transfer.tr_std q29.stage ℝ (Nat.cast 2)) :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q14 _ q17 _ (fun i => Nat.cast (q9 (q29.run i))) (@Transfer.Prog.models_empty q29.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q14 (@hnatCast._proof_1 ℝ Real.instNatCast q11) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q11 _ _
        (@Transfer.Prog.models_empty q29.stage) (@Rep.reidx _ _ _ _ q9 q10 q29))) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ (std b) _ (fun i => b) q38 (@Transfer.tr_std q29.stage ℝ b) :);
        have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q17 (std b)) _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ q36 _ (fun i => Nat.cast (q9 (q29.run i)) * b) q37 q40 :);
        have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 2 q36) _ q41 :); have q135 := (fun (q31 : ShelfModel.Sample → ℕ) (q32 : Rep q29.stage k q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ k _ q31 (@Transfer.Prog.models_empty q29.stage) q32 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast k) _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _
        (hnatCast k) _ (fun i => Nat.cast (q31 i)) (@Transfer.Prog.models_empty q29.stage) q34 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ (2 * q36) _ (fun i => Nat.cast 2 * (Nat.cast (q9 (q29.run i)) * b)) q35 q42 :);
        have q44 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q43 :); have q134 := (fun (q45 : Reidx q29.stage) (q46 : ∀ (i : ShelfModel.Sample), Nat.cast (q31 (q45.run i)) ≤ Nat.cast 2 * (Nat.cast (q9 (q29.run
        (q45.run i))) * b)) => have q47 := (@Transfer.tr_std q45.stage Type (ParamV.Grid u (ParamV.D u)) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q48 _ q49 _ (fun i => ParamV.Grid u (ParamV.D u))
        (@Transfer.Prog.models_empty q45.stage) q47 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ (fun i => q2 (q4.run (q29.run (q45.run i)))) (@Transfer.Prog.models_empty q45.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q4) q29) q45) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q53 _ (fun i => q2 (q4.run (q29.run (q45.run i))) ^ (u.dim + 1)) (@Transfer.Prog.models_empty q45.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q51 _ q52) :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q54 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q48 _ q56 _ (fun i => Fin (q2 (q4.run (q29.run
        (q45.run i))) ^ (u.dim + 1))) (@Transfer.Prog.models_empty q45.stage) q55 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q48 _ (HFin j) _ (fun i => Fin (q2 (q4.run (q29.run (q45.run i))))) q57
        (@Transfer.Prog.rep_readType _ _ _ _ _ q52) :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q58 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q48 _ q60 _ (fun i => Fin (q2 (q4.run (q29.run
        (q45.run i))) ^ (u.dim + 1)) × Fin (q2 (q4.run (q29.run (q45.run i))))) q50 q59 :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q61 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q48 _ q63 _
        (fun i => ParamV.Grid u (ParamV.D u) × Fin (q2 (q4.run (q29.run (q45.run i))) ^ (u.dim + 1)) × Fin (q2 (q4.run (q29.run (q45.run i))))) (@Transfer.Prog.models_empty q45.stage) q62 :); have q65 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q31 (q45.run i)) (@Transfer.Prog.models_empty q45.stage) (Rep.reidx q32 q45) :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q65 :);
        have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q48 _ (HFin k) _ (fun i => Fin (q31 (q45.run i))) q64 q66 :); have q68 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q67 :);
        have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q48 _ q69 _ (fun i => (ParamV.Grid u (ParamV.D u) × Fin (q2 (q4.run (q29.run (q45.run i))) ^ (u.dim + 1)) × Fin (q2 (q4.run (q29.run (q45.run i))))) × Fin (q31 (q45.run i)))
        (@Transfer.Prog.models_empty q45.stage) q68 :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _ q73 _ (@Transfer.Prog.models_empty q45.stage) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2)
        (FintObj q49) _ idxFin _ (fun i => inferInstance) q61 q74 :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_1 q53) _ q54 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2)
        (FintObj q56) _ idxFin _ (fun i => inferInstance) q58 q77 :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_1 j) _ q52 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj
        (HFin j)) _ idxFin _ (fun i => inferInstance) q78 q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q60) _ idxFin _ (fun i => inferInstance) q75 (Transfer.Prog.rep_read _ _ _ _ _ q76 _ q80) :);
        have q82 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q63) _ idxFin _ (fun i => inferInstance) q67 (Transfer.Prog.rep_read _ _ _ _ _ q72 _ q81) :); have q83 := (Transfer.Prog.rep_read _ _ _ _ _
        (instHIdxHFin._proof_1 k) _ q65 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj (HFin k)) _ idxFin _ (fun i => inferInstance) q82 q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2)
        (FintObj q69) _ idxFin _ (fun i => inferInstance) q70 (Transfer.Prog.rep_read _ _ _ _ _ q71 _ q84) :); have q117 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q116) _ (@Transfer.Prog.models_push _ _ _ _ _ k _ _ q52
        (Rep.reidx q32 q45)) :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 ↥D.K) q109 _ q119 _ (fun i => J.formal (ParamV.D u) (q2 (q4.run (q29.run (q45.run i)))) (q31 (q45.run i)) axis) q85 q117 :);
        have q122 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _ (fun i => q9 (q29.run (q45.run i))) (@Transfer.Prog.models_empty q45.stage) (Rep.reidx (Rep.reidx q10 q29) q45) :);
        have q123 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q11) _ q122 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ q17 _ (fun i => Nat.cast (q9 (q29.run (q45.run i))))
        (@Transfer.Prog.models_empty q45.stage) q123 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ q121 _ (fun i => 2 * (a + b) * ParamV.L u ^ 2) q124 (@Transfer.tr_std _ ℝ _) :);
        have q126 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q17 q121) _ q125 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ q127 _ (fun i => Nat.cast (q9 (q29.run
        (q45.run i))) * (2 * (a + b) * ParamV.L u ^ 2)) q120 q126 :); have q129 := (Transfer.Prog.tr_readProp _ (fun (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × Matrix ρ.1.2 ρ.1.2 ↥D.K) × ℝ) => @And (@Eq ℕ
        (@Matrix.rank ρ.1.1.1.2 ρ.1.1.1.2 ↥D.K ρ.1.1.2 _ ρ.1.2) (@Fintype.card ρ.1.1.1.2 ρ.1.1.2)) ((∀ (i j : ρ.1.1.1.2), IsIntegral ℤ (ρ.1.2 i j)) ∧ ∀ (i j : ρ.1.1.1.2) (v : Arch ↥D.K), ‖DFunLike.coe v
        (ρ.1.2 i j)‖ ≤ Real.exp ρ.2)) _ _ q128 :); have q132 := (fun (q130 : ShelfModel.Sample) => q0 (q5 (q29.run (q45.run q130))) _ (q30 (q45.run q130)) (q46 q130) :); (Transfer.doneBase q45.stage _ (Transfer.finish
        (sane q119 q127) _ q129 q132) :) :); (Transfer.dischargeProof _ _ _ h₂ _ q44 q134 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29.stage Type ℕ) q135 :) :); (Transfer.dischargeProof _ _ _ h₁ _ q28 q137 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℕ) q138 :) :); (Transfer.dischargeProof _ _ _ h _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ j _ q2
        (@Transfer.Prog.models_empty q1) q3)) q140 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q142 :)
      exact Transfer.doneClose _ _ q144); clear j k hj hk p h h₁ h₂; intro j h capture h₁ k h₂)
  have hg := h k axis
  refine ⟨hg.rank, hg.integral, fun x y v => (hg.bound x y v).trans (Real.exp_le_exp.mpr ?_)⟩
  refine (mul_le_mul_of_nonneg_right ((sub_le_self _ (by positivity)).trans
    (add_le_add h₁ (le_trans (by exact_mod_cast y.2.isLt.le) h₂))) (sq_nonneg _)).trans ?_
  apply le_of_eq; ring

set_option maxHeartbeats 4000000 in
lemma formal_band (p : HP D.S (HCoordV u d j ×ᵢ HFin k)) (hd : d = u.D) (axis : Fin u.dim)
    (hj : Sized D.n j a) (x y : D.S) (g : Hy Gate)
    (h : (formal J p axis).raw.coeff x y g ≠ 0) :
    let f := hpSub p hpSnd
    hval (f x) ≤ hval (f y) ∧
    Op.archBdd ((formal J p axis).raw.coeff x y g)
      (((j : ℝˢ) + hval (f y) - hval (f x)) * std (u.L^2)) := by
  subst d
  dsimp only [formal] at h ⊢
  rw [Op.coeff_inflate, ArchKitV.formalOp, Op.coeff_ofMatrix] at h ⊢
  split_ifs at h ⊢ <;> try exact (h rfl).elim
  have ht := hj.dyadic_atTop J.formal_good
  (suffices q0 : ∀ {x27 : ℕ}, (∀ (x28 : ℕ), ∀ (x29 : Fin u.dim), @FormalGoodV u D.K _ _ D.arena (ParamV.D u) x27 x28 (ParamV.instNeZeroNatD u) (J.formal (ParamV.D u) x27 x28 x29)) → ∀ {k : ℕ} (capture : Type) (p : Port capture
     ((ParamV.Grid u (ParamV.D u) × Fin (x27 ^ (u.dim + 1)) × Fin x27) × Fin k)) (x y : capture), ¬J.formal (ParamV.D u) x27 k axis (p.get x)
     (p.get y) = 0 → ((Port.sub p Port.snd).get x).val ≤ ((Port.sub p Port.snd).get y).val ∧ ∀ (v : Arch ↥D.K), ‖DFunLike.coe v (J.formal (ParamV.D u) x27 k axis (p.get x) (p.get y))‖ ≤ Real.exp ((Nat.cast x27 + Nat.cast
     ((Port.sub p Port.snd).get y).val - Nat.cast ((Port.sub p Port.snd).get x).val) * ParamV.L u ^ 2) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q6 := @ActDataV.nf u D
      have q7 := @ActDataV.gal u D
      have q8 := ParamV.instNeZeroNatD u
      let q13 := GermKit.U.standard Type
      let q14 := D.S
      let q17 := fixed (ParamV.Grid u (ParamV.D u))
      have q19 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (u.dim + 1) j
      let q21 := j ^ (u.dim + 1)
      let q24 := HFin q21
      let q31 := HCoordV u (ParamV.D u) j
      let q37 := ProdObj q31 (HFin k)
      let q43 := HP q14 q37
      let q50 := HMatrix q37 q37 ↥D.K
      have q51 := @ArchKitV.formalOp._proof_1 u _ q6 q7 D.arena J (ParamV.D u) j k axis
      let q52 := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Matrix (CoordV u (ParamV.D u) ρ.1.2 × Fin ρ.2) (CoordV u (ParamV.D u) ρ.1.2 × Fin ρ.2) ↥D.K) (fun ρ => J.formal (ParamV.D u) ρ.1.2 ρ.2 axis) (Transfer.Prog.push
        ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty j) k) q50 q51
      let q53 := ieval (hpGet p) x
      let q54 := ieval (hpGet p) y
      let q80 := Arr q14 q37
      have q89 := @IntermediateField.instSubfieldClass ℚ ℂ Rat.instField Complex.instField DivisionRing.toRatAlgebra
      have q90 := @SubringClass.toSubsemiringClass _ _ _ _ (@SubfieldClass.toSubringClass _ _ _ _ q89)
      have q91 := @SubsemiringClass.toAddSubmonoidClass _ _ _ _ q90
      have q92 := @AddSubmonoidClass.toZeroMemClass _ _ _ _ q91
      let q93 := HMatrix.entry q52 q53 q54
      let q97 := hpGet (hpSub p hpSnd)
      let q98 := ieval q97 x
      let q128 := hval q98
      let q130 := ieval q97 y
      let q134 := hval q130
      let q150 : (Hy ℝ) := hnatCast q134
      let q151 := hnatCast j + q150
      let q152 : (Hy ℝ) := hnatCast q128
      let q153 := q151 - q152
      let q154 := std (ParamV.L u ^ 2)
      have q155 := @instAddHy._proof_1 ℝ Real.instAdd (hnatCast j) q150
      let q167 := q153 * q154
      have q190 := fun (q1 : ShelfModel.Stage) => have q188 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 j q2) => have q186 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample) (k : ℕ) (axis : Fin u.dim), FormalGoodV D.arena
        (ParamV.D u) (q2 (q4.run i)) k (J.formal (ParamV.D u) (q2 (q4.run i)) k axis)) => have q16 := (@Transfer.tr_std q4.stage Type (ParamV.Grid u (ParamV.D u)) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q17 _
        (fun i => ParamV.Grid u (ParamV.D u)) (@Transfer.Prog.models_empty q4.stage) q16 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
        (Rep.reidx q3 q4) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q21 _ (fun i => q2 (q4.run i) ^ (u.dim + 1)) (@Transfer.Prog.models_empty q4.stage) (Transfer.Prog.rep_read _ _ _ _ _ q19 _ q20) :);
        have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q24 _ (fun i => Fin (q2 (q4.run i) ^ (u.dim + 1)))
        (@Transfer.Prog.models_empty q4.stage) q23 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q20 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (HFin j) _ (fun i => Fin (q2
        (q4.run i))) q25 q26 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (HPadV u.dim j) _ (fun i => Fin (q2 (q4.run i) ^ (u.dim + 1)) × Fin
        (q2 (q4.run i))) q18 q28 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q29 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q31 _ (fun i => ParamV.Grid u (ParamV.D u) × Fin (q2
        (q4.run i) ^ (u.dim + 1)) × Fin (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) q30 :); have q184 := (fun (q9 : ShelfModel.Sample → ℕ) (q10 : Rep q4.stage k q9) => have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ k _ q9 (@Transfer.Prog.models_empty q4.stage) q10 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (HFin k) _ (fun i => Fin
        (q9 i)) q32 q34 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q35 :); have q182 := (fun (q11 : ShelfModel.Sample → Type) (q12 : Rep q4.stage q14 q11) => have q15 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q13 _ q14 _ q11 (@Transfer.Prog.models_empty q4.stage) q12 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q37 _ (fun i => (ParamV.Grid u (ParamV.D u) × Fin (q2 (q4.run i) ^ (u.dim + 1)) × Fin (q2
        (q4.run i))) × Fin (q9 i)) q15 q36 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q38 :); have q181 := (fun (q40 : Reidx q4.stage) (q41 : (i : ShelfModel.Sample) → Port (q11 (q40.run i)) ((ParamV.Grid u
        (ParamV.D u) × Fin (q2 (q4.run (q40.run i)) ^ (u.dim + 1)) × Fin (q2 (q4.run (q40.run i)))) × Fin (q9 (q40.run i)))) (q42 : Rep q40.stage p q41) => have q179 := (fun (q44 : Reidx q40.stage) (q45 : (i : ShelfModel.Sample) → q11
        (q40.run (q44.run i))) (q46 : Rep q44.stage x q45) => have q177 := (fun (q47 : Reidx q44.stage) (q48 : (i : ShelfModel.Sample) → q11 (q40.run (q44.run (q47.run i)))) (q49 : Rep q47.stage y q48) =>
        have q55 := (@Transfer.tr_std q47.stage Type (ParamV.Grid u (ParamV.D u)) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q17 _ (fun i => ParamV.Grid u (ParamV.D u)) (@Transfer.Prog.models_empty q47.stage) q55 :);
        have q57 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q40) q44) q47 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ (fun i => q2 (q4.run (q40.run (q44.run (q47.run i)))))
        (@Transfer.Prog.models_empty q47.stage) q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q21 _ (fun i => q2 (q4.run (q40.run (q44.run (q47.run i)))) ^ (u.dim + 1)) (@Transfer.Prog.models_empty q47.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q19 _ q58) :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q24 _ (fun i => Fin (q2 (q4.run (q40.run
        (q44.run (q47.run i)))) ^ (u.dim + 1))) (@Transfer.Prog.models_empty q47.stage) q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (HFin j) _ (fun i => Fin (q2 (q4.run (q40.run (q44.run (q47.run i)))))) q61
        (@Transfer.Prog.rep_readType _ _ _ _ _ q58) :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (HPadV u.dim j) _ (fun i => Fin (q2 (q4.run
        (q40.run (q44.run (q47.run i)))) ^ (u.dim + 1)) × Fin (q2 (q4.run (q40.run (q44.run (q47.run i)))))) q56 q63 :); have q65 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q64 :); have q66 := (Transfer.Prog.models_push _
        (fun ρ => Type) q13 _ q31 _ (fun i => ParamV.Grid u (ParamV.D u) × Fin (q2 (q4.run (q40.run (q44.run (q47.run i)))) ^ (u.dim + 1)) × Fin (q2 (q4.run (q40.run (q44.run (q47.run i)))))) (@Transfer.Prog.models_empty q47.stage) q65 :);
        have q67 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q40) q44) q47 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q9 (q40.run (q44.run (q47.run i)))) (@Transfer.Prog.models_empty q47.stage) q67 :);
        have q69 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (HFin k) _ (fun i => Fin (q9 (q40.run (q44.run (q47.run i))))) q66 q69 :);
        have q71 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q37 _ (fun i => (ParamV.Grid u (ParamV.D u) × Fin (q2 (q4.run (q40.run (q44.run
        (q47.run i)))) ^ (u.dim + 1)) × Fin (q2 (q4.run (q40.run (q44.run (q47.run i)))))) × Fin (q9 (q40.run (q44.run (q47.run i))))) (@Transfer.Prog.models_empty q47.stage) q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q13 _ q37 _ (fun i => (ParamV.Grid u (ParamV.D u) × Fin (q2 (q4.run (q40.run (q44.run (q47.run i)))) ^ (u.dim + 1)) × Fin (q2 (q4.run (q40.run (q44.run (q47.run i)))))) × Fin (q9 (q40.run (q44.run (q47.run i))))) q72 q71 :);
        have q74 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) q50 _ q52 _ (fun i => J.formal (ParamV.D u) (q2 (q4.run (q40.run (q44.run (q47.run i))))) (q9 (q40.run (q44.run (q47.run i)))) axis) q73
        (@Transfer.Prog.rep_read _ _ _ _ _ q50 q51 _ (@Transfer.Prog.models_push _ _ _ _ _ k _ _ q58 q67)) :); have q75 := (Rep.reidx (Rep.reidx (Rep.reidx q12 q40) q44) q47 :); have q76 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q13 _ q14 _ (fun i => q11 (q40.run (q44.run (q47.run i)))) (@Transfer.Prog.models_empty q47.stage) q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q37 _ (fun i => (ParamV.Grid u (ParamV.D u) × Fin (q2
        (q4.run (q40.run (q44.run (q47.run i)))) ^ (u.dim + 1)) × Fin (q2 (q4.run (q40.run (q44.run (q47.run i)))))) × Fin (q9 (q40.run (q44.run (q47.run i))))) q76 q71 :); have q78 := (Transfer.Prog.models_push _ (fun ρ =>
        Port ρ.1.2 ρ.2) q43 _ p _ (fun i => q41 (q44.run (q47.run i))) q77 (Rep.reidx (@Rep.reidx _ q43 _ p q41 q42 q44) q47) :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q14 q37 p) _ q78 :);
        have q81 := (@Transfer.Prog.models_push q47.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q80 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q13 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q13 Transfer.Prog.empty q14) q37) (hpGet p) (fun i => ⟨⟨PUnit.unit, q11 (q40.run (q44.run (q47.run i)))⟩, (ParamV.Grid u (ParamV.D u) × Fin (q2 (q4.run (q40.run (q44.run (q47.run i)))) ^ (u.dim + 1)) × Fin (q2 (q4.run (q40.run
        (q44.run (q47.run i)))))) × Fin (q9 (q40.run (q44.run (q47.run i))))⟩) (fun i => (q41 (q44.run (q47.run i))).get) q77 q79 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q14 _ x _ (fun i => q45 (q47.run i)) q81
        (Rep.reidx q46 q47) :); have q83 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q14 q37 (hpGet p) x) _ q82 :); have q84 := (@Transfer.Prog.models_push q47.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 ↥D.K) (fun ρ => ρ.1.1.2) q37 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) q50 (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => Type) q13 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q13 Transfer.Prog.empty q37) q37) q52) q53 (fun i => ⟨⟨⟨PUnit.unit, (ParamV.Grid u (ParamV.D u) × Fin (q2 (q4.run (q40.run (q44.run
        (q47.run i)))) ^ (u.dim + 1)) × Fin (q2 (q4.run (q40.run (q44.run (q47.run i)))))) × Fin (q9 (q40.run (q44.run (q47.run i))))⟩, (ParamV.Grid u (ParamV.D u) × Fin (q2 (q4.run (q40.run (q44.run (q47.run i)))) ^ (u.dim + 1)) × Fin (q2
        (q4.run (q40.run (q44.run (q47.run i)))))) × Fin (q9 (q40.run (q44.run (q47.run i))))⟩, J.formal (ParamV.D u) (q2 (q4.run (q40.run (q44.run (q47.run i))))) (q9 (q40.run (q44.run (q47.run i)))) axis⟩) (fun i => (q41 (q44.run
        (q47.run i))).get (q45 (q47.run i))) q74 q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q14 _ y _ q48 q81 q49 :); have q86 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q14 q37 (hpGet p) y) _ q85 :);
        have q87 := (@Transfer.Prog.models_push q47.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 ↥D.K) × ρ.1.1.2) (fun ρ => ρ.1.1.2) q37 (Transfer.Prog.push
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 ↥D.K) (fun ρ => ρ.1.1.2) q37 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) q50 (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => Type) q13 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q13 Transfer.Prog.empty q37) q37) q52) q53) q54 (fun i => ⟨⟨⟨⟨PUnit.unit, (ParamV.Grid u (ParamV.D u) × Fin (q2 (q4.run (q40.run (q44.run
        (q47.run i)))) ^ (u.dim + 1)) × Fin (q2 (q4.run (q40.run (q44.run (q47.run i)))))) × Fin (q9 (q40.run (q44.run (q47.run i))))⟩, (ParamV.Grid u (ParamV.D u) × Fin (q2 (q4.run (q40.run (q44.run (q47.run i)))) ^ (u.dim + 1)) × Fin (q2
        (q4.run (q40.run (q44.run (q47.run i)))))) × Fin (q9 (q40.run (q44.run (q47.run i))))⟩, J.formal (ParamV.D u) (q2 (q4.run (q40.run (q44.run (q47.run i))))) (q9 (q40.run (q44.run (q47.run i)))) axis⟩, (q41 (q44.run (q47.run i))).get
        (q45 (q47.run i))⟩) (fun i => (q41 (q44.run (q47.run i))).get (q48 i)) q84 q86 :); have q88 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMatrix.entry._proof_1 q37 q37 ↥D.K q52 q53 q54) _ q87 :);
        have q94 := (Transfer.tr_eq _ _ q93 _ _ _ q88 (@Transfer.tr_std q47.stage ↥D.K 0) :); have q175 := (fun (q95 : Reidx q47.stage) (q96 : ∀ (i : ShelfModel.Sample), ¬J.formal (ParamV.D u) (q2 (q4.run (q40.run (q44.run (q47.run
        (q95.run i)))))) (q9 (q40.run (q44.run (q47.run (q95.run i))))) axis ((q41 (q44.run (q47.run (q95.run i)))).get (q45 (q47.run (q95.run i)))) ((q41 (q44.run (q47.run (q95.run i)))).get (q48 (q95.run i))) = 0) =>
        have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q14 _ (fun i => q11 (q40.run (q44.run (q47.run (q95.run i))))) (@Transfer.Prog.models_empty q95.stage) (Rep.reidx q75 q95) :); have q100 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q9 (q40.run (q44.run (q47.run (q95.run i))))) (@Transfer.Prog.models_empty q95.stage) (Rep.reidx q67 q95) :); have q101 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q100 :);
        have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (HFin k) _ (fun i => Fin (q9 (q40.run (q44.run (q47.run (q95.run i)))))) q99 q101 :); have q103 := (@Transfer.tr_std q95.stage Type (ParamV.Grid u (ParamV.D u)) :);
        have q104 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q17 _ (fun i => ParamV.Grid u (ParamV.D u)) (@Transfer.Prog.models_empty q95.stage) q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q21 _
        (fun i => q2 (q4.run (q40.run (q44.run (q47.run (q95.run i))))) ^ (u.dim + 1)) (@Transfer.Prog.models_empty q95.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ q19 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ j _ _
        (@Transfer.Prog.models_empty q95.stage) (@Rep.reidx _ _ _ j _ q57 q95))) :); have q106 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q105 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q24 _ (fun i =>
        Fin (q2 (q4.run (q40.run (q44.run (q47.run (q95.run i))))) ^ (u.dim + 1))) (@Transfer.Prog.models_empty q95.stage) q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (HFin j) _ (fun i => Fin (q2 (q4.run
        (q40.run (q44.run (q47.run (q95.run i))))))) q107 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ j _ _ (@Transfer.Prog.models_empty q95.stage) (@Rep.reidx _ _ _ j _ q57 q95))) :);
        have q109 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q108 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (HPadV u.dim j) _ (fun i => Fin (q2 (q4.run (q40.run (q44.run (q47.run
        (q95.run i))))) ^ (u.dim + 1)) × Fin (q2 (q4.run (q40.run (q44.run (q47.run (q95.run i))))))) q104 q109 :); have q111 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q110 :); have q112 := (Transfer.Prog.models_push _
        (fun ρ => Type) q13 _ q31 _ (fun i => ParamV.Grid u (ParamV.D u) × Fin (q2 (q4.run (q40.run (q44.run (q47.run (q95.run i))))) ^ (u.dim + 1)) × Fin (q2 (q4.run (q40.run (q44.run (q47.run (q95.run i)))))))
        (@Transfer.Prog.models_empty q95.stage) q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (HFin k) _ (fun i => Fin (q9 (q40.run (q44.run (q47.run (q95.run i)))))) q112 q101 :);
        have q114 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q113 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q37 _ (fun i => (ParamV.Grid u (ParamV.D u) × Fin (q2 (q4.run (q40.run (q44.run (q47.run
        (q95.run i))))) ^ (u.dim + 1)) × Fin (q2 (q4.run (q40.run (q44.run (q47.run (q95.run i))))))) × Fin (q9 (q40.run (q44.run (q47.run (q95.run i)))))) q99 q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _
        (HFin k) _ (fun i => Fin (q9 (q40.run (q44.run (q47.run (q95.run i)))))) q115 q101 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) q43 _ p _ (fun i => q41 (q44.run (q47.run (q95.run i)))) q116
        (@Rep.reidx _ q43 _ p _ (Rep.reidx (@Rep.reidx _ q43 _ p q41 q42 q44) q47) q95) :); have q118 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpSnd._proof_1 q31 (HFin k)) _ q113 :); have q119 := (@Transfer.Prog.models_push q95.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Port ρ.1.1.2 ρ.1.2) (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP q37 (HFin k)) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2) q43
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q13 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q13 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q13 Transfer.Prog.empty q14) q37)
        (HFin k)) p) hpSnd (fun i => ⟨⟨⟨⟨PUnit.unit, q11 (q40.run (q44.run (q47.run (q95.run i))))⟩, (ParamV.Grid u (ParamV.D u) × Fin (q2 (q4.run (q40.run (q44.run (q47.run (q95.run i))))) ^ (u.dim + 1)) × Fin (q2 (q4.run (q40.run (q44.run
        (q47.run (q95.run i))))))) × Fin (q9 (q40.run (q44.run (q47.run (q95.run i)))))⟩, Fin (q9 (q40.run (q44.run (q47.run (q95.run i)))))⟩, q41 (q44.run (q47.run (q95.run i)))⟩) (fun i => Port.snd) q117 q118 :);
        have q120 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpSub._proof_1 q14 q37 (HFin k) p hpSnd) _ q119 :); have q121 := (@Transfer.Prog.models_push q95.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) (HP q14
        (HFin k)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q13 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q13 Transfer.Prog.empty q14) (HFin k)) (hpSub p hpSnd) (fun i => ⟨⟨PUnit.unit, q11 (q40.run (q44.run (q47.run
        (q95.run i))))⟩, Fin (q9 (q40.run (q44.run (q47.run (q95.run i)))))⟩) (fun i => Port.sub (q41 (q44.run (q47.run (q95.run i)))) Port.snd) q102 q120 :); have q122 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q14 (HFin k)
        (hpSub p hpSnd)) _ q121 :); have q123 := (@Transfer.Prog.models_push q95.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q14 (HFin k)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q13
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q13 Transfer.Prog.empty q14) (HFin k)) q97 (fun i => ⟨⟨PUnit.unit, q11 (q40.run (q44.run (q47.run (q95.run i))))⟩, Fin (q9 (q40.run (q44.run (q47.run (q95.run i)))))⟩) (fun i =>
        (Port.sub (q41 (q44.run (q47.run (q95.run i)))) Port.snd).get) q102 q122 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q14 _ x _ (fun i => q45 (q47.run (q95.run i))) q123 (Rep.reidx (Rep.reidx q46 q47) q95) :);
        have q125 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q14 (HFin k) q97 x) _ q124 :); have q126 := (@Transfer.Prog.models_push q95.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin k)
        (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) q98 (fun i => ⟨PUnit.unit, q9 (q40.run (q44.run (q47.run (q95.run i))))⟩) (fun i => (Port.sub (q41 (q44.run (q47.run (q95.run i)))) Port.snd).get (q45
        (q47.run (q95.run i)))) q100 q125 :); have q127 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 k q98) _ q126 :); have q129 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q128 _ (fun i => ((Port.sub (q41 (q44.run
        (q47.run (q95.run i)))) Port.snd).get (q45 (q47.run (q95.run i)))).val) (@Transfer.Prog.models_empty q95.stage) q127 :); have q131 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q14 (HFin k) q97 y) _
        (@Transfer.Prog.models_push _ _ _ q14 _ y _ _ q123 (@Rep.reidx _ q14 _ y q48 q49 q95)) :); have q132 := (@Transfer.Prog.models_push q95.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin k) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        ℕ) (fixed ℕ) Transfer.Prog.empty k) q130 (fun i => ⟨PUnit.unit, q9 (q40.run (q44.run (q47.run (q95.run i))))⟩) (fun i => (Port.sub (q41 (q44.run (q47.run (q95.run i)))) Port.snd).get (q48 (q95.run i))) q100 q131 :);
        have q133 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 k q130) _ q132 :); have q135 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q134 _ (fun i => ((Port.sub (q41 (q44.run (q47.run (q95.run i)))) Port.snd).get
        (q48 (q95.run i))).val) q129 q133 :); have q136 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q135 :); have q137 := (Transfer.Prog.rep_read _ _ _ _ _ q51 _ (@Transfer.Prog.models_push _ _ _ _ _ k _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ j _ _ (@Transfer.Prog.models_empty q95.stage) (@Rep.reidx _ _ _ j _ q57 q95)) (Rep.reidx q67 q95)) :); have q138 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q37 _ (fun i =>
        (ParamV.Grid u (ParamV.D u) × Fin (q2 (q4.run (q40.run (q44.run (q47.run (q95.run i))))) ^ (u.dim + 1)) × Fin (q2 (q4.run (q40.run (q44.run (q47.run (q95.run i))))))) × Fin (q9 (q40.run (q44.run (q47.run (q95.run i))))))
        (@Transfer.Prog.models_empty q95.stage) q114 :); have q139 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q37 _ (fun i => (ParamV.Grid u (ParamV.D u) × Fin (q2 (q4.run (q40.run (q44.run (q47.run
        (q95.run i))))) ^ (u.dim + 1)) × Fin (q2 (q4.run (q40.run (q44.run (q47.run (q95.run i))))))) × Fin (q9 (q40.run (q44.run (q47.run (q95.run i)))))) q138 q114 :); have q140 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.2 ρ.2 ↥D.K) q50 _ q52 _ (fun i => J.formal (ParamV.D u) (q2 (q4.run (q40.run (q44.run (q47.run (q95.run i)))))) (q9 (q40.run (q44.run (q47.run (q95.run i))))) axis) q139 q137 :);
        have q141 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q14 q37 p) _ (@Transfer.Prog.models_push _ _ _ q43 _ p _ _ q115 (@Rep.reidx _ q43 _ p _ (Rep.reidx (@Rep.reidx _ q43 _ p q41 q42 q44) q47) q95)) :);
        have q142 := (@Transfer.Prog.models_push q95.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q80 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q13 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q13 Transfer.Prog.empty q14) q37) (hpGet p) (fun i => ⟨⟨PUnit.unit, q11 (q40.run (q44.run (q47.run (q95.run i))))⟩, (ParamV.Grid u (ParamV.D u) × Fin (q2 (q4.run (q40.run (q44.run (q47.run (q95.run i))))) ^ (u.dim + 1)) × Fin
        (q2 (q4.run (q40.run (q44.run (q47.run (q95.run i))))))) × Fin (q9 (q40.run (q44.run (q47.run (q95.run i)))))⟩) (fun i => (q41 (q44.run (q47.run (q95.run i)))).get) q115 q141 :); have q143 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) q14 _ x _ (fun i => q45 (q47.run (q95.run i))) q142 (Rep.reidx (Rep.reidx q46 q47) q95) :); have q144 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q14 q37 (hpGet p) x) _ q143 :);
        have q145 := (@Transfer.Prog.models_push q95.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 ↥D.K) (fun ρ => ρ.1.1.2) q37 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
        Matrix ρ.1.2 ρ.2 ↥D.K) q50 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q13 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q13 Transfer.Prog.empty q37) q37) q52) q53 (fun i => ⟨⟨⟨PUnit.unit, (ParamV.Grid u
        (ParamV.D u) × Fin (q2 (q4.run (q40.run (q44.run (q47.run (q95.run i))))) ^ (u.dim + 1)) × Fin (q2 (q4.run (q40.run (q44.run (q47.run (q95.run i))))))) × Fin (q9 (q40.run (q44.run (q47.run (q95.run i)))))⟩, (ParamV.Grid u
        (ParamV.D u) × Fin (q2 (q4.run (q40.run (q44.run (q47.run (q95.run i))))) ^ (u.dim + 1)) × Fin (q2 (q4.run (q40.run (q44.run (q47.run (q95.run i))))))) × Fin (q9 (q40.run (q44.run (q47.run (q95.run i)))))⟩, J.formal (ParamV.D u) (q2
        (q4.run (q40.run (q44.run (q47.run (q95.run i)))))) (q9 (q40.run (q44.run (q47.run (q95.run i))))) axis⟩) (fun i => (q41 (q44.run (q47.run (q95.run i)))).get (q45 (q47.run (q95.run i)))) q140 q144 :);
        have q146 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q14 q37 (hpGet p) y) _ (@Transfer.Prog.models_push _ _ _ q14 _ y _ _ q142 (@Rep.reidx _ q14 _ y q48 q49 q95)) :); have q147 := (@Transfer.Prog.models_push q95.stage
        ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 ↥D.K) × ρ.1.1.2) (fun ρ => ρ.1.1.2) q37 (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 ↥D.K) (fun ρ => ρ.1.1.2) q37
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) q50 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q13 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q13 Transfer.Prog.empty q37) q37) q52) q53) q54 (fun i => ⟨⟨⟨⟨PUnit.unit, (ParamV.Grid u (ParamV.D u) × Fin (q2 (q4.run (q40.run (q44.run (q47.run (q95.run i))))) ^ (u.dim + 1)) × Fin (q2 (q4.run (q40.run (q44.run (q47.run
        (q95.run i))))))) × Fin (q9 (q40.run (q44.run (q47.run (q95.run i)))))⟩, (ParamV.Grid u (ParamV.D u) × Fin (q2 (q4.run (q40.run (q44.run (q47.run (q95.run i))))) ^ (u.dim + 1)) × Fin (q2 (q4.run (q40.run (q44.run (q47.run
        (q95.run i))))))) × Fin (q9 (q40.run (q44.run (q47.run (q95.run i)))))⟩, J.formal (ParamV.D u) (q2 (q4.run (q40.run (q44.run (q47.run (q95.run i)))))) (q9 (q40.run (q44.run (q47.run (q95.run i))))) axis⟩, (q41 (q44.run (q47.run
        (q95.run i)))).get (q45 (q47.run (q95.run i)))⟩) (fun i => (q41 (q44.run (q47.run (q95.run i)))).get (q48 (q95.run i))) q145 q146 :); have q148 := (Transfer.Prog.rep_read _ _ _ _ _
        (@HMatrix.entry._proof_1 q37 q37 ↥D.K q52 q53 q54) _ q147 :); have q149 := (Transfer.Prog.models_push _ (fun ρ => ↥D.K) (fixed ↥D.K) _ q93 _ (fun i => J.formal (ParamV.D u) (q2 (q4.run (q40.run (q44.run (q47.run (q95.run i)))))) (q9
        (q40.run (q44.run (q47.run (q95.run i))))) axis ((q41 (q44.run (q47.run (q95.run i)))).get (q45 (q47.run (q95.run i)))) ((q41 (q44.run (q47.run (q95.run i)))).get (q48 (q95.run i)))) (@Transfer.Prog.models_empty q95.stage) q148 :);
        have q156 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast j) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ j _ _ (@Transfer.Prog.models_empty q95.stage) (@Rep.reidx _ _ _ j _ q57 q95)) :);
        have q157 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast j) _ (fun i => Nat.cast (q2 (q4.run (q40.run (q44.run (q47.run (q95.run i))))))) (@Transfer.Prog.models_empty q95.stage) q156 :);
        have q158 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q134) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q134 _ _ (@Transfer.Prog.models_empty q95.stage) q133) :);
        have q159 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q150 _ (fun i => Nat.cast ((Port.sub (q41 (q44.run (q47.run (q95.run i)))) Port.snd).get (q48 (q95.run i))).val) q157 q158 :);
        have q160 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q151 _ (fun i => Nat.cast (q2 (q4.run (q40.run (q44.run (q47.run (q95.run i)))))) + Nat.cast ((Port.sub (q41 (q44.run (q47.run (q95.run i)))) Port.snd).get (q48
        (q95.run i))).val) (@Transfer.Prog.models_empty q95.stage) (Transfer.Prog.rep_read _ _ _ _ _ q155 _ q159) :); have q161 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q128) _ q129 :);
        have q162 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q152 _ (fun i => Nat.cast ((Port.sub (q41 (q44.run (q47.run (q95.run i)))) Port.snd).get (q45 (q47.run (q95.run i)))).val) q160 q161 :);
        have q163 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub q151 q152) _ q162 :); have q164 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q153 _ (fun i => Nat.cast (q2 (q4.run (q40.run (q44.run
        (q47.run (q95.run i)))))) + Nat.cast ((Port.sub (q41 (q44.run (q47.run (q95.run i)))) Port.snd).get (q48 (q95.run i))).val - Nat.cast ((Port.sub (q41 (q44.run (q47.run (q95.run i)))) Port.snd).get (q45 (q47.run (q95.run i)))).val)
        (@Transfer.Prog.models_empty q95.stage) q163 :); have q165 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q154 _ (fun i => ParamV.L u ^ 2) q164 (@Transfer.tr_std q95.stage ℝ (ParamV.L u ^ 2)) :);
        have q166 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q153 q154) _ q165 :); have q168 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q167 _ (fun i => (Nat.cast (q2 (q4.run (q40.run (q44.run
        (q47.run (q95.run i)))))) + Nat.cast ((Port.sub (q41 (q44.run (q47.run (q95.run i)))) Port.snd).get (q48 (q95.run i))).val - Nat.cast ((Port.sub (q41 (q44.run (q47.run (q95.run i)))) Port.snd).get (q45 (q47.run
        (q95.run i)))).val) * ParamV.L u ^ 2) q149 q166 :); have q169 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (v : Arch ↥D.K), ‖DFunLike.coe v ρ.1.2‖ ≤ Real.exp ρ.2) _ _ q168 :); have q170 := (Transfer.tr_and _
        (Op.archBdd q93 q167) _ _ q136 q169 :); have q173 := (fun (q171 : ShelfModel.Sample) => q0 (q5 (q40.run (q44.run (q47.run (q95.run q171))))) _ _ _ _ (q96 q171) :); (Transfer.doneBase q95.stage _
        (Transfer.finish _ _ q170 q173) :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_not _ _ q94) q175 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q12 q40) q44) q177 :) :); (Transfer.discharge _ _ _ _ _
        (Rep.reidx q12 q40) q179 :) :); (Transfer.discharge _ _ q43 _ _ q39 q181 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage (Type 1) Type) q182 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q4.stage Type ℕ) q184 :) :); (Transfer.dischargeProof _ _ _ ht _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ j _ q2 (@Transfer.Prog.models_empty q1) q3)) q186 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q188 :)
      exact Transfer.doneClose _ _ q190); rename_i qc1 _; clear j k hj x y p qc1 h ht; intro j ht k capture p x y h)
  have hg := ht k axis
  refine ⟨le_of_not_gt ?_, hg.bound (p.get x) (p.get y)⟩
  exact fun hlt => h (hg.tri _ _ hlt)

end Arch.FrameV

namespace Jets.WorkshopV

variable {s : ℝ} (W : WorkshopV D s) (J : ArchKitV D.arena)

def frameF (t : u.Γ) : FrameV D (u.lvl none) := FrameV.tor J (W.station none) t

def frameO (i : Fin u.cap) (axis : Fin u.dim) : FrameV D (u.lvl (some i)) :=
  FrameV.formal J (W.both (some i)) axis

lemma frameF_valid (t : u.Γ) :
    (W.frameF J t).Valid (2 * (s * u.L^5) * u.L^1000) :=
  FrameV.tor_valid J _ (u.lvl_dvd _) (fek_fitsV u W.pos).1 (u.j_sized D.large W.pos none) _

lemma frameO_valid (i : Fin u.cap) (axis : Fin u.dim) :
    (W.frameO J i axis).Valid (2 * (u.jScale s (some i) + s*u.L^2) * u.L^2) :=
  FrameV.formal_valid J (W.both (some i)) rfl axis
    (u.j_sized D.large W.pos _) (u.k_sized D.large W.pos)

lemma frameO_band (i : Fin u.cap) (axis : Fin u.dim) (x y : D.S) (g : Hy Gate)
    (h : (W.frameO J i axis).raw.coeff x y g ≠ 0) :
    hval (W.probe x) ≤ hval (W.probe y) ∧
    Op.archBdd ((W.frameO J i axis).raw.coeff x y g)
      (((u.j D.n s (some i) : ℝˢ) + hval (W.probe y) - hval (W.probe x)) * std (u.L^2)) := by
  have := FrameV.formal_band J (W.both (some i)) rfl axis
    (u.j_sized D.large W.pos _) x y g h
  rw [show hpSub (W.both (some i)) hpSnd = W.probe from hpPair_snd _] at this
  exact this

variable {M : Type} (l : LayoutV u M)

section F

variable (β : M → ℤ) (t : u.Γ)

lemma testF_eq :
    W.testF J l β t = (W.frameF J t).test (gatesV D.arena l (u.lvl_dvd _) β) :=
  FrameV.tor_eq ..

lemma testF_good : (W.testF J l β t).Good D.n := by
  rw [testF_eq]; exact (W.frameF_valid J t).test_good _

lemma testF_eligible : Eligible D.n l.safe (W.testF J l β t) := by
  rw [testF_eq]
  exact (W.frameF_valid J t).eligible (fun _ => l.mark_shift _)

lemma testF_diag (x y : D.S) (g : Hy Gate)
    (h : (W.testF J l β t).coeff x y g ≠ 0) : W.probe x = W.probe y :=
  Op.diag_inflate (W.orth_probe none).symm h

lemma testF_tri : TriV W (W.testF J l β t) :=
  fun x y g h => by rw [W.testF_diag J l β t x y g h]

lemma testF_onPool : OnPort W.pool (W.testF J l β t) := by
  rw [testF, station, Op.inflate_subport]
  exact ⟨_, rfl⟩

end F

section O

variable (i : Fin u.cap) (β : M → ℤ) (axis : Fin u.dim)

lemma testO_eq :
    W.testO J l i β axis = (W.frameO J i axis).test (gatesV D.arena l (u.lvl_dvd _) β) :=
  FrameV.formal_eq ..

lemma testO_good : (W.testO J l i β axis).Good D.n := by
  rw [testO_eq]; exact (W.frameO_valid J i axis).test_good _

lemma testO_eligible : Eligible D.n l.safe (W.testO J l i β axis) := by
  rw [testO_eq]
  exact (W.frameO_valid J i axis).eligible (fun _ => l.mark_shift _)

lemma testO_diag (x y : D.S) (g : Hy Gate)
    (h : (W.testO J l i β axis).coeff x y g ≠ 0) : W.fl x = W.fl y :=
  Op.diag_inflate (W.orth_fl_both i) h

lemma testO_tri : TriV W (W.testO J l i β axis) := by
  intro x y g h
  rw [testO_eq, FrameV.coeff_test] at h
  exact (W.frameO_band J i axis x y _ h).1

lemma both_inside (i : u.Index) : ∃ p, W.both i = hpSub W.port p := by
  refine ⟨hpPair (hpSub hpFst (PoolV.port _ _ _ i)) hpSnd (hpFst_orth_snd.sub_left _), ?_⟩
  simp only [hpSub_pair, ← hpSub_assoc]
  rfl

lemma testO_onPort : OnPort W.port (W.testO J l i β axis) := by
  obtain ⟨p, hp⟩ := W.both_inside (some i)
  rw [testO, hp, Op.inflate_subport]
  exact ⟨_, rfl⟩

end O

end Jets.WorkshopV
end OAI.NumberTheory.ShaFiniteness
