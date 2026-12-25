-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Arch.Frame

/-!
# Eligibility and height of test operators
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits EC NSA Pas

namespace OAI.NumberTheory.ShaFiniteness

open Arch Jets

variable {E : Geo} {u : Param} {D : ActData E u}

namespace Arch.Frame

variable {d : ℕ} (J : ArchKit D.arena) {j k : ℕˢ}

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
private lemma valid_of_matrix {F : Frame D d} {A : Obj.{0}} [HIdx A]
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
        let q18 : (Hy ℝ) := hnatCast D.n
        have q29 := @Op.ofMatrix._proof_1 A ↥D.K Gate (IntermediateField.toField D.K) Gate.instGroup M
        have q45 := fun (q1 : ShelfModel.Stage) => have q43 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q41 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fintype (q2 (q4.run i))) (q6 : Rep q4.stage
          (I := FintObj A) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q4.run i))) idxFin q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run i))
          (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run i)) q7 (Rep.reidx q3 q4) :);
          have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q8 :); have q39 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Matrix (q2 (q4.run (q10.run i))) (q2 (q4.run (q10.run i))) ↥D.K)
          (q12 : Rep q10.stage M q11) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx
          (Rep.reidx q3 q4) q10) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj A) _ idxFin _ (fun i => q5 (q10.run i)) q15 (Rep.reidx q6 q10) :); have q17 := (Transfer.Prog.models_push _ (fun ρ =>
          Matrix ρ.1.2 ρ.1.2 ↥D.K) (HMatrix A A ↥D.K) _ M _ q11 q16 q12 :); have q37 := (fun (q13 : ShelfModel.Sample → ℕ) (q14 : Rep q10.stage D.n q13) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ q13
          (@Transfer.Prog.models_empty q10.stage) q14 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast D.n) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q18 _ (fun i =>
          Nat.cast (q13 i)) (@Transfer.Prog.models_empty q10.stage) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std c) _ (fun i => c) q21 (@Transfer.tr_std q10.stage ℝ c) :);
          have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q18 (std c)) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (q18 * std c) _ (fun i => Nat.cast (q13 i) * c) q17 q23 :);
          have q25 := (Transfer.Prog.tr_readProp _ (fun (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × Matrix ρ.1.2 ρ.1.2 ↥D.K) × ℝ) => @And (@Eq ℕ (@Matrix.rank ρ.1.1.1.2 ρ.1.1.1.2 ↥D.K ρ.1.1.2 _ ρ.1.2)
          (@Fintype.card ρ.1.1.1.2 ρ.1.1.2)) ((∀ (i j : ρ.1.1.1.2), IsIntegral ℤ (ρ.1.2 i j)) ∧ ∀ (i j : ρ.1.1.1.2) (v : Arch ↥D.K), ‖DFunLike.coe v (ρ.1.2 i j)‖ ≤ Real.exp ρ.2)) _ _ q24 :); have q36 := (fun (q26 : Reidx q10.stage)
          (q27 : ∀ (i : ShelfModel.Sample), Matrix.rank (q11 (q26.run i)) = Fintype.card (q2 (q4.run (q10.run (q26.run i)))) ∧ (∀ (i_1 j : q2 (q4.run (q10.run (q26.run i)))), IsIntegral ℤ (q11 (q26.run i) i_1 j)) ∧ ∀ (i_1 j : q2 (q4.run
          (q10.run (q26.run i)))) (v : Arch ↥D.K), ‖DFunLike.coe v (q11 (q26.run i) i_1 j)‖ ≤ Real.exp (Nat.cast (q13 (q26.run i)) * c)) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i =>
          q2 (q4.run (q10.run (q26.run i)))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q26) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ q29 _ (@Transfer.Prog.models_push _ _ _ _ _ M _ _ q28
          (@Rep.reidx _ _ _ M q11 q12 q26)) :); have q31 := (@Transfer.Prog.models_push q26.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra (↥D.K) Gate)) (opObj A (↥D.K) Gate) (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) (GermKit.U.standard Type) Transfer.Prog.empty A) (Op.ofMatrix M) (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run (q26.run i)))⟩) (fun i => Matrix.map (q11 (q26.run i)) (MonoidAlgebra.single 1)) q28 q30 :);
          have q32 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.2) (g : Gate), IsIntegral ℤ (DFunLike.coe (ρ.2 i j).coeff g)) _ _ q31 :); have q34 := (fun (q33 : ShelfModel.Sample) => q0 _ _ _ (q27 q33) :);
          have q35 := (Transfer.finish (Op.Integral (G := Gate) (Op.ofMatrix M)) _ q32 q34 :); (Transfer.doneBase q26.stage _ q35 :) :); (Transfer.dischargeProof _ _ _ h _ q25 q36 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q10.stage Type ℕ) q37 :) :); (Transfer.discharge _ _ (HMatrix A A ↥D.K) _ _ q9 q39 :) :); (Transfer.discharge _ _ (FintObj A) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
          (PUnit.{1}) _ _ _ A _ q2 (@Transfer.Prog.models_empty q1) q3)) q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q43 :)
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
        let q18 : (Hy ℝ) := hnatCast D.n
        let q24 := q18 * std c
        have q30 := @Op.ofMatrix._proof_1 A ↥D.K Gate (IntermediateField.toField D.K) Gate.instGroup M
        let q32 := opObj A (↥D.K) Gate
        have q51 := fun (q1 : ShelfModel.Stage) => have q49 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q47 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fintype (q2 (q4.run i))) (q6 : Rep q4.stage
          (I := FintObj A) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q4.run i))) idxFin q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run i))
          (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run i)) q7 (Rep.reidx q3 q4) :);
          have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q8 :); have q45 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Matrix (q2 (q4.run (q10.run i))) (q2 (q4.run (q10.run i))) ↥D.K)
          (q12 : Rep q10.stage M q11) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx
          (Rep.reidx q3 q4) q10) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj A) _ idxFin _ (fun i => q5 (q10.run i)) q15 (Rep.reidx q6 q10) :); have q17 := (Transfer.Prog.models_push _ (fun ρ =>
          Matrix ρ.1.2 ρ.1.2 ↥D.K) (HMatrix A A ↥D.K) _ M _ q11 q16 q12 :); have q43 := (fun (q13 : ShelfModel.Sample → ℕ) (q14 : Rep q10.stage D.n q13) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ q13
          (@Transfer.Prog.models_empty q10.stage) q14 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast D.n) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q18 _ (fun i =>
          Nat.cast (q13 i)) (@Transfer.Prog.models_empty q10.stage) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std c) _ (fun i => c) q21 (@Transfer.tr_std q10.stage ℝ c) :);
          have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q18 (std c)) _ q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q24 _ (fun i => Nat.cast (q13 i) * c) q17 q23 :);
          have q26 := (Transfer.Prog.tr_readProp _ (fun (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × Matrix ρ.1.2 ρ.1.2 ↥D.K) × ℝ) => @And (@Eq ℕ (@Matrix.rank ρ.1.1.1.2 ρ.1.1.1.2 ↥D.K ρ.1.1.2 _ ρ.1.2)
          (@Fintype.card ρ.1.1.1.2 ρ.1.1.2)) ((∀ (i j : ρ.1.1.1.2), IsIntegral ℤ (ρ.1.2 i j)) ∧ ∀ (i j : ρ.1.1.1.2) (v : Arch ↥D.K), ‖DFunLike.coe v (ρ.1.2 i j)‖ ≤ Real.exp ρ.2)) _ _ q25 :); have q42 := (fun (q27 : Reidx q10.stage)
          (q28 : ∀ (i : ShelfModel.Sample), Matrix.rank (q11 (q27.run i)) = Fintype.card (q2 (q4.run (q10.run (q27.run i)))) ∧ (∀ (i_1 j : q2 (q4.run (q10.run (q27.run i)))), IsIntegral ℤ (q11 (q27.run i) i_1 j)) ∧ ∀ (i_1 j : q2 (q4.run
          (q10.run (q27.run i)))) (v : Arch ↥D.K), ‖DFunLike.coe v (q11 (q27.run i) i_1 j)‖ ≤ Real.exp (Nat.cast (q13 (q27.run i)) * c)) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i =>
          q2 (q4.run (q10.run (q27.run i)))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q27) :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ q30 _ (@Transfer.Prog.models_push _ _ _ _ _ M _ _ q29
          (@Rep.reidx _ _ _ M q11 q12 q27)) :); have q33 := (@Transfer.Prog.models_push q27.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra (↥D.K) Gate)) q32 (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty A) (Op.ofMatrix M) (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run (q27.run i)))⟩) (fun i => Matrix.map (q11 (q27.run i)) (MonoidAlgebra.single 1)) q29 q31 :);
          have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q18 _ (fun i => Nat.cast (q13 (q27.run i))) (@Transfer.Prog.models_empty q27.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
          (@hnatCast._proof_1 ℝ Real.instNatCast D.n) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q27.stage) (@Rep.reidx _ _ _ _ q13 q14 q27))) :); have q35 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) (fixed ℝ) _ (std c) _ (fun i => c) q34 (@Transfer.tr_std q27.stage ℝ c) :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q18 (std c)) _ q35 :); have q37 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) (fixed ℝ) _ q24 _ (fun i => Nat.cast (q13 (q27.run i)) * c) q33 q36 :); have q38 := (@Transfer.Prog.tr_readProp q27.stage ((_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra (↥D.K) Gate)) × ℝ) (fun ρ =>
          ∀ (i j : ρ.1.1.2) (g : Gate) (v : Arch ↥D.K), ‖DFunLike.coe v (DFunLike.coe (ρ.1.2 i j).coeff g)‖ ≤ Real.exp ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra (↥D.K) Gate)) (fun ρ => ℝ)
          (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra (↥D.K) Gate)) q32 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) (Op.ofMatrix M)) q24)
          (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run (q27.run i)))⟩, Matrix.map (q11 (q27.run i)) (MonoidAlgebra.single 1)⟩, Nat.cast (q13 (q27.run i)) * c⟩) q37 :); have q40 := (fun (q39 : ShelfModel.Sample) => q0 _ _ _ (q28 q39) :);
          have q41 := (Transfer.finish (Op.Bdd (G := Gate) (Op.ofMatrix M) q24) _ q38 q40 :); (Transfer.doneBase q27.stage _ q41 :) :); (Transfer.dischargeProof _ _ _ h _ q26 q42 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q10.stage Type ℕ) q43 :) :); (Transfer.discharge _ _ (HMatrix A A ↥D.K) _ _ q9 q45 :) :); (Transfer.discharge _ _ (FintObj A) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
          (PUnit.{1}) _ _ _ A _ q2 (@Transfer.Prog.models_empty q1) q3)) q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q49 :)
        exact Transfer.doneClose _ _ q51); rename_i qc0; clear A qc0 p M e h; intro A capture M capture h)
    intro i j g v
    classical
    simp only [Matrix.map_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split
    · exact h.2.2 ..
    · simpa using (Real.exp_nonneg _)

variable [NeZero d] {a b : ℝ}

lemma tor_valid (p : HP D.S (HCoord d j)) (hd : d ∣ u.D) (hj : Sized D.n j a) (t : u.Γ) :
    (tor J p t).Valid (2 * a * u.L^2) := by
  have ha := hj.pos
  refine valid_of_matrix p (Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix (Coord d (delta% ρ.2)) (Coord d (delta% ρ.2)) ↥D.K) (fun ρ => J.tor d (delta% ρ.2) t) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
    (fixed ℕ) Transfer.Prog.empty j) (HMatrix (HCoord d j) (HCoord d j) ↥D.K) (by
                               (set_option backward.isDefEq.respectTransparency false in
                                have q12 := @ActData.nf E u D
                                have q13 := @ActData.gal E u D
                                have q17 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Grid d)) _ (fun i => Grid d) (@Transfer.Prog.models_empty q1)
                                  (@Transfer.tr_std q1 Type (Grid d)) :); have q15 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 j q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q2
                                  (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin j) _
                                  (fun i => Fin (q2 i)) q5 q6 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HCoord d j) _
                                  (fun i => Grid d × Fin (q2 i)) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HCoord d j) _ (fun i => Grid d × Fin
                                  (q2 i)) q9 q8 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q10 :); have q14 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix (Coord d ρ.2)
                                  (Coord d ρ.2) ↥D.K) (fun ρ => J.tor d ρ.2 t) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty j) (HMatrix (HCoord d j) (HCoord d j) ↥D.K) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q11 :);
                                  (Transfer.doneBase q1 _ q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q15 :)
                                exact Transfer.doneClose _ _ q17))) rfl (by positivity) ?_
  have h := hj.dyadic
  have hb := hj.upper
  (suffices q0 : ∀ {x16 : ℕ}, (∃ (k : ℕ), x16 = Nat.cast (nat_lit 2) ^ k) → ∀ (capture : ℕ), (Nat.cast x16 ≤ Nat.cast (nat_lit 2) * (Nat.cast capture * a)) → @And (@Eq ℕ (@Matrix.rank (Grid d × Fin x16) (Grid d × Fin x16) ↥D.K
     (@inferInstance (Fintype (Grid d × Fin x16)) (@instFintypeProd (Grid d) (Fin x16) inferInstance inferInstance)) Field.toSemifield.toCommSemiring (J.tor d x16 t)) (@Fintype.card (Grid d × Fin x16) (@inferInstance (Fintype
     (Grid d × Fin x16)) (@instFintypeProd (Grid d) (Fin x16) inferInstance inferInstance)))) (@And (∀ (i : Grid d × Fin x16), ∀ (x21 : Grid d × Fin x16), @IsIntegral ℤ ↥D.K _ _ (Ring.toIntAlgebra ↥D.K) (J.tor d x16 t i x21))
     (∀ (i j : Grid d × Fin x16) (v : Arch ↥D.K), ‖DFunLike.coe v (J.tor d x16 t i j)‖ ≤ Real.exp (Nat.cast capture * (2 * a * Param.L u ^ 2)))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q17 := fixed ℝ
      have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q20 : (Hy ℝ) := hnatCast D.n
      let q21 := q20 * std a
      let q37 := HCoord d j
      have q39 := @instHIdxProdObj._proof_1 (fixed (Grid d)) (HFin j) (instHIdxFixedOfFintypeOfDecidableEq (Grid d)) (instHIdxHFin j)
      have q40 := @instHIdxFixedOfFintypeOfDecidableEq._proof_1 (Grid d) Grid.instFintype
      have q58 := @ActData.nf E u D
      have q59 := @ActData.gal E u D
      let q60 := Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty j
      let q61 := HMatrix q37 q37 ↥D.K
      have q65 := fun (q47 : ShelfModel.Stage) => have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Grid d)) _ (fun i => Grid d) (@Transfer.Prog.models_empty q47) (@Transfer.tr_std q47 Type
        (Grid d)) :); have q63 := (fun (q48 : ShelfModel.Sample → ℕ) (q49 : Rep q47 j q48) => have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q48 (@Transfer.Prog.models_empty q47) q49 :);
        have q52 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q50 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin j) _ (fun i => Fin (q48 i)) q51 q52 :);
        have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q37 _ (fun i => Grid d × Fin (q48 i))
        (@Transfer.Prog.models_empty q47) q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q37 _ (fun i => Grid d × Fin (q48 i)) q55 q54 :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q56 :); have q62 := (@Transfer.Prog.fits q47 ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix (Coord d ρ.2) (Coord d ρ.2) ↥D.K) (fun ρ => J.tor d ρ.2 t) q60 q61 (fun i => ⟨PUnit.unit, q48 i⟩) q50 q57 :);
        (Transfer.doneBase q47 _ q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q47 Type ℕ) q63 :)
      have q67 := Transfer.doneClose _ _ q65
      let q68 := Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix (Coord d ρ.2) (Coord d ρ.2) ↥D.K) (fun ρ => J.tor d ρ.2 t) q60 q61 q67
      let q70 := std (2 * a * Param.L u ^ 2)
      let q74 := q20 * q70
      have q86 := fun (q1 : ShelfModel.Stage) => have q84 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 j q2) => have q9 := (fun (q4 : Obj.El (fixed ℕ)) (q5 : Reidx q1) (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q5.stage q4 q6) =>
        have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q4) _ (@Transfer.Prog.models_push _ _ _ _ _ q4 _ q6 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
        (@Transfer.tr_std _ ℕ _)) q7) :); (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q3 q5) q8 :) :); have q10 := (@Transfer.tr_ex q1 (fixed ℕ) (fun i => ℕ) (fun k => j = 2 ^ k) (fun i k => q2 i = Nat.cast 2 ^ k)
        (@Transfer.tr_std q1 Type ℕ) q9 :); have q83 := (fun (q11 : Reidx q1) (q12 : ∀ (i : ShelfModel.Sample), ∃ k, q2 (q11.run i) = Nat.cast 2 ^ k) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ (fun i => q2
        (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast j) _ q15 :); have q18 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q17 _ (hnatCast j) _ (fun i => Nat.cast (q2 (q11.run i))) (@Transfer.Prog.models_empty q11.stage) q16 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q17 _ 2 _ (fun i => Nat.cast 2)
        (@Transfer.Prog.models_empty q11.stage) (@Transfer.tr_std q11.stage ℝ (Nat.cast 2)) :); have q81 := (fun (q13 : ShelfModel.Sample → ℕ) (q14 : Rep q11.stage D.n q13) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ D.n _ q13 (@Transfer.Prog.models_empty q11.stage) q14 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast D.n) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q17 _ q20 _ (fun i => Nat.cast (q13 i)) (@Transfer.Prog.models_empty q11.stage) q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q17 _ (std a) _ (fun i => a) q25 (@Transfer.tr_std q11.stage ℝ a) :);
        have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q20 (std a)) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q17 _ q21 _ (fun i => Nat.cast (q13 i) * a) q22 q27 :);
        have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 2 q21) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q17 _ (2 * q21) _ (fun i => Nat.cast 2 * (Nat.cast (q13 i) * a)) q18 q29 :);
        have q31 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q30 :); have q80 := (fun (q32 : Reidx q11.stage) (q33 : ∀ (i : ShelfModel.Sample), Nat.cast (q2 (q11.run (q32.run i))) ≤ Nat.cast 2 * (Nat.cast (q13
        (q32.run i)) * a)) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Grid d)) _ (fun i => Grid d) (@Transfer.Prog.models_empty q32.stage) (@Transfer.tr_std q32.stage Type (Grid d)) :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin j) _ (fun i => Fin (q2 (q11.run (q32.run i)))) q34 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ j _ _ (@Transfer.Prog.models_empty q32.stage) (@Rep.reidx _ _ _ j _ (Rep.reidx q3 q11) q32))) :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q35 :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q37 _ (fun i => Grid d × Fin (q2 (q11.run (q32.run i)))) (@Transfer.Prog.models_empty q32.stage) q36 :);
        have q41 := (Transfer.Prog.rep_read _ _ _ _ _ q40 _ (@Transfer.Prog.models_empty q32.stage) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj (fixed (Grid d))) _ idxFin _ (fun i =>
        inferInstance) q35 q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ (fun i => q2 (q11.run (q32.run i))) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx (Rep.reidx q3 q11) q32) :);
        have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_1 j) _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj (HFin j)) _ idxFin _ (fun i => inferInstance) q42 q44 :);
        have q46 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj q37) _ idxFin _ (fun i => inferInstance) q38 (Transfer.Prog.rep_read _ _ _ _ _ q39 _ q45) :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q65) _ q43 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 ↥D.K) q61 _ q68 _ (fun i => J.tor d (q2 (q11.run (q32.run i))) t) q46 q66 :); have q71 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q17 _ q20 _ (fun i => Nat.cast (q13 (q32.run i))) (@Transfer.Prog.models_empty q32.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q17 (@hnatCast._proof_1 ℝ Real.instNatCast D.n) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q32.stage) (@Rep.reidx _ _ _ _ q13 q14 q32))) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q17 _ q70 _ (fun i => 2 * a * Param.L u ^ 2) q71
        (@Transfer.tr_std _ ℝ _) :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q20 q70) _ q72 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q17 _ q74 _ (fun i => Nat.cast (q13
        (q32.run i)) * (2 * a * Param.L u ^ 2)) q69 q73 :); have q76 := (Transfer.Prog.tr_readProp _ (fun (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × Matrix ρ.1.2 ρ.1.2 ↥D.K) × ℝ) => @And (@Eq ℕ
        (@Matrix.rank ρ.1.1.1.2 ρ.1.1.1.2 ↥D.K ρ.1.1.2 _ ρ.1.2) (@Fintype.card ρ.1.1.1.2 ρ.1.1.2)) ((∀ (i j : ρ.1.1.1.2), IsIntegral ℤ (ρ.1.2 i j)) ∧ ∀ (i j : ρ.1.1.1.2) (v : Arch ↥D.K), ‖DFunLike.coe v
        (ρ.1.2 i j)‖ ≤ Real.exp ρ.2)) _ _ q75 :); have q78 := (fun (q77 : ShelfModel.Sample) => q0 (q12 (q32.run q77)) _ (q33 q77) :); (Transfer.doneBase q32.stage _ (Transfer.finish (sane q68 q74) _ q76 q78) :) :);
        (Transfer.dischargeProof _ _ _ hb _ q31 q80 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11.stage Type ℕ) q81 :) :); (Transfer.dischargeProof _ _ _ h _ q10 q83 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q84 :)
      exact Transfer.doneClose _ _ q86); clear j tor_valid p hj h hb; intro j h capture hb)
  have hg := J.tor_good d j hd h t
  refine ⟨hg.rank, hg.integral, fun i j v => (hg.bound i j v).trans ?_⟩
  apply Real.exp_le_exp.mpr
  exact (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans (by apply le_of_eq; ring)

lemma formal_valid (p : HP D.S (HCoord d j ×ᵢ HFin k)) (hd : d ∣ u.D)
    (hj : Sized D.n j a) (hk : Sized D.n k b) :
    (formal J p).Valid (2 * (a + b) * u.L^2) := by
  have ha := hj.pos
  have hb := hk.pos
  refine valid_of_matrix p (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Matrix (Coord d (delta% (delta% ρ.1).2) × Fin (delta% ρ.2)) (Coord d (delta% (delta% ρ.1).2) × Fin (delta% ρ.2)) ↥D.K) (fun ρ => J.formal d
    (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty j) k) (HMatrix (ProdObj (HCoord d j) (HFin k)) (ProdObj
    (HCoord d j) (HFin k)) ↥D.K) (by
                               (set_option backward.isDefEq.respectTransparency false in
                                let q17 := ProdObj (HCoord d j) (HFin k)
                                have q21 := @ActData.nf E u D
                                have q22 := @ActData.gal E u D
                                have q28 := fun (q1 : ShelfModel.Stage) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Grid d)) _ (fun i => Grid d) (@Transfer.Prog.models_empty q1)
                                  (@Transfer.tr_std q1 Type (Grid d)) :); have q26 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 j q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q2
                                  (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q6 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin j) _
                                  (fun i => Fin (q2 i)) q8 q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                  (HCoord d j) _ (fun i => Grid d × Fin (q2 i)) (@Transfer.Prog.models_empty q1) q11 :); have q24 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 k q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ =>
                                  ℕ) (fixed ℕ) _ k _ q4 q6 q5 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                  Fin ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin k) _ (fun i => Fin (q4 i)) q12 q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                  ρ.1.2 × ρ.2) _ _ q15 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q17 _ (fun i => (Grid d × Fin (q2 i)) × Fin (q4 i)) (@Transfer.Prog.models_empty q1) q16 :);
                                  have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q17 _ (fun i => (Grid d × Fin (q2 i)) × Fin (q4 i)) q18 q16 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                  Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q19 :); have q23 := (@Transfer.Prog.fits q1 ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Matrix (Coord d ρ.1.2 × Fin ρ.2) (Coord d ρ.1.2 × Fin ρ.2) ↥D.K) (fun ρ =>
                                  J.formal d ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty j) k) (HMatrix q17 q17 ↥D.K) (fun i =>
                                  ⟨⟨PUnit.unit, q2 i⟩, q4 i⟩) q7 q20 :); (Transfer.doneBase q1 _ q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q24 :) :);
                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q26 :)
                                exact Transfer.doneClose _ _ q28))) rfl (by positivity) ?_
  have h := hj.dyadic
  have h₁ := hj.upper
  have h₂ := hk.upper
  (suffices q0 : ∀ {x20 : ℕ}, (∃ (k : ℕ), x20 = Nat.cast (nat_lit 2) ^ k) → ∀ (capture : ℕ), (Nat.cast x20 ≤ Nat.cast (nat_lit 2) * (Nat.cast capture * a)) → ∀ {x24 : ℕ}, (Nat.cast x24 ≤ Nat.cast (nat_lit 2) * (Nat.cast capture * b)) → @And
     (@Eq ℕ (@Matrix.rank ((Grid d × Fin x20) × Fin x24) ((Grid d × Fin x20) × Fin x24) ↥D.K (@inferInstance (Fintype ((Grid d × Fin x20) × Fin x24)) (@instFintypeProd (Grid d × Fin x20) (Fin x24) (@inferInstance (Fintype
     (Grid d × Fin x20)) (@instFintypeProd (Grid d) (Fin x20) inferInstance inferInstance)) inferInstance)) Field.toSemifield.toCommSemiring (J.formal d x20 x24)) (@Fintype.card ((Grid d × Fin x20) × Fin x24) (@inferInstance (Fintype
     ((Grid d × Fin x20) × Fin x24)) (@instFintypeProd (Grid d × Fin x20) (Fin x24) (@inferInstance (Fintype (Grid d × Fin x20)) (@instFintypeProd (Grid d) (Fin x20) inferInstance inferInstance)) inferInstance)))) (@And
     (∀ (i : (Grid d × Fin x20) × Fin x24), ∀ (x27 : (Grid d × Fin x20) × Fin x24), @IsIntegral ℤ ↥D.K _ _ (Ring.toIntAlgebra ↥D.K) (J.formal d x20 x24 i x27)) (∀ (i j : (Grid d × Fin x20) × Fin x24) (v : Arch ↥D.K), ‖DFunLike.coe v
     (J.formal d x20 x24 i j)‖ ≤ Real.exp (Nat.cast capture * (2 * (a + b) * Param.L u ^ 2)))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q15 := D.n
      let q18 := fixed ℝ
      have q20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q21 : (Hy ℝ) := hnatCast q15
      let q22 := q21 * std a
      let q40 := q21 * std b
      let q51 := GermKit.U.standard Type
      let q62 := ProdObj (HCoord d j) (HFin k)
      have q64 := @instHIdxProdObj._proof_1 (HCoord d j) (HFin k) instHIdxProdObj (instHIdxHFin k)
      have q65 := @instHIdxProdObj._proof_1 (fixed (Grid d)) (HFin j) (instHIdxFixedOfFintypeOfDecidableEq (Grid d)) (instHIdxHFin j)
      have q66 := @instHIdxFixedOfFintypeOfDecidableEq._proof_1 (Grid d) Grid.instFintype
      have q94 := @ActData.nf E u D
      have q95 := @ActData.gal E u D
      let q96 := HMatrix q62 q62 ↥D.K
      let q97 := Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty j) k
      have q103 := fun (q75 : ShelfModel.Stage) => have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q51 _ (fixed (Grid d)) _ (fun i => Grid d) (@Transfer.Prog.models_empty q75) (@Transfer.tr_std q75 Type (Grid d)) :);
        have q101 := (fun (q76 : ShelfModel.Sample → ℕ) (q77 : Rep q75 j q76) => have q80 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q76 (@Transfer.Prog.models_empty q75) q77 :); have q83 := (Transfer.Prog.rep_readType _
        (fun ρ => Fin ρ.2) _ _ q80 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q51 _ (HFin j) _ (fun i => Fin (q76 i)) q82 q83 :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q84 :);
        have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q51 _ (HCoord d j) _ (fun i => Grid d × Fin (q76 i)) (@Transfer.Prog.models_empty q75) q85 :); have q99 := (fun (q78 : ShelfModel.Sample → ℕ) (q79 : Rep q75 k q78) =>
        have q81 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q78 q80 q79 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q78 (@Transfer.Prog.models_empty q75) q79 :);
        have q88 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q51 _ (HFin k) _ (fun i => Fin (q78 i)) q86 q88 :); have q90 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 × ρ.2) _ _ q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q51 _ q62 _ (fun i => (Grid d × Fin (q76 i)) × Fin (q78 i)) (@Transfer.Prog.models_empty q75) q90 :);
        have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q51 _ q62 _ (fun i => (Grid d × Fin (q76 i)) × Fin (q78 i)) q91 q90 :); have q93 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q92 :);
        have q98 := (@Transfer.Prog.fits q75 ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Matrix (Coord d ρ.1.2 × Fin ρ.2) (Coord d ρ.1.2 × Fin ρ.2) ↥D.K) (fun ρ => J.formal d ρ.1.2 ρ.2) q97 q96 (fun i =>
        ⟨⟨PUnit.unit, q76 i⟩, q78 i⟩) q81 q93 :); (Transfer.doneBase q75 _ q98 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q75 Type ℕ) q99 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q75 Type ℕ) q101 :)
      have q105 := Transfer.doneClose _ _ q103
      let q106 := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Matrix (Coord d ρ.1.2 × Fin ρ.2) (Coord d ρ.1.2 × Fin ρ.2) ↥D.K) (fun ρ => J.formal d ρ.1.2 ρ.2) q97 q96 q105
      let q108 := std (2 * (a + b) * Param.L u ^ 2)
      let q114 := q21 * q108
      have q130 := fun (q1 : ShelfModel.Stage) => have q128 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 j q2) => have q9 := (fun (q4 : Obj.El (fixed ℕ)) (q5 : Reidx q1) (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q5.stage q4 q6) =>
        have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q4) _ (@Transfer.Prog.models_push _ _ _ _ _ q4 _ q6 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
        (@Transfer.tr_std _ ℕ _)) q7) :); (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q3 q5) q8 :) :); have q10 := (@Transfer.tr_ex q1 (fixed ℕ) (fun i => ℕ) (fun k => j = 2 ^ k) (fun i k => q2 i = Nat.cast 2 ^ k)
        (@Transfer.tr_std q1 Type ℕ) q9 :); have q127 := (fun (q11 : Reidx q1) (q12 : ∀ (i : ShelfModel.Sample), ∃ k, q2 (q11.run i) = Nat.cast 2 ^ k) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ (fun i => q2
        (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast j) _ q16 :); have q19 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q18 _ (hnatCast j) _ (fun i => Nat.cast (q2 (q11.run i))) (@Transfer.Prog.models_empty q11.stage) q17 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ 2 _ (fun i => Nat.cast 2)
        (@Transfer.Prog.models_empty q11.stage) (@Transfer.tr_std q11.stage ℝ (Nat.cast 2)) :); have q125 := (fun (q13 : ShelfModel.Sample → ℕ) (q14 : Rep q11.stage q15 q13) => have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q15 _ q13 (@Transfer.Prog.models_empty q11.stage) q14 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q15) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q18 _ q21 _ (fun i => Nat.cast (q13 i)) (@Transfer.Prog.models_empty q11.stage) q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ (std a) _ (fun i => a) q26 (@Transfer.tr_std q11.stage ℝ a) :);
        have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q21 (std a)) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ q22 _ (fun i => Nat.cast (q13 i) * a) q23 q28 :);
        have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 2 q22) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ (2 * q22) _ (fun i => Nat.cast 2 * (Nat.cast (q13 i) * a)) q19 q30 :);
        have q32 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q31 :); have q124 := (fun (q33 : Reidx q11.stage) (q34 : ∀ (i : ShelfModel.Sample), Nat.cast (q2 (q11.run (q33.run i))) ≤ Nat.cast 2 * (Nat.cast (q13
        (q33.run i)) * a)) => have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q33.stage) (@Transfer.tr_std q33.stage ℝ (Nat.cast 2)) :);
        have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ q21 _ (fun i => Nat.cast (q13 (q33.run i))) (@Transfer.Prog.models_empty q33.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q18 (@hnatCast._proof_1 ℝ Real.instNatCast q15) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q15 _ _ (@Transfer.Prog.models_empty q33.stage) (@Rep.reidx _ _ _ _ q13 q14 q33))) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ (std b) _ (fun i => b) q42
        (@Transfer.tr_std q33.stage ℝ b) :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q21 (std b)) _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ q40 _ (fun i => Nat.cast (q13
        (q33.run i)) * b) q41 q44 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 2 q40) _ q45 :); have q122 := (fun (q35 : ShelfModel.Sample → ℕ) (q36 : Rep q33.stage k q35) =>
        have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q35 (@Transfer.Prog.models_empty q33.stage) q36 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast k) _ q37 :);
        have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ (hnatCast k) _ (fun i => Nat.cast (q35 i)) (@Transfer.Prog.models_empty q33.stage) q38 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ (2 * q40) _ (fun i =>
        Nat.cast 2 * (Nat.cast (q13 (q33.run i)) * b)) q39 q46 :); have q48 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q47 :); have q121 := (fun (q49 : Reidx q33.stage) (q50 : ∀ (i : ShelfModel.Sample), Nat.cast (q35
        (q49.run i)) ≤ Nat.cast 2 * (Nat.cast (q13 (q33.run (q49.run i))) * b)) => have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q51 _ (fixed (Grid d)) _ (fun i => Grid d) (@Transfer.Prog.models_empty q49.stage)
        (@Transfer.tr_std q49.stage Type (Grid d)) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ (fun i => q2 (q11.run (q33.run (q49.run i)))) (@Transfer.Prog.models_empty q49.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q11) q33) q49) :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q51 _ (HFin j) _ (fun i => Fin (q2 (q11.run (q33.run
        (q49.run i))))) q52 q54 :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q51 _ (HCoord d j) _ (fun i => Grid d × Fin (q2 (q11.run (q33.run
        (q49.run i))))) (@Transfer.Prog.models_empty q49.stage) q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q35 (q49.run i)) (@Transfer.Prog.models_empty q49.stage) (Rep.reidx q36 q49) :);
        have q59 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q51 _ (HFin k) _ (fun i => Fin (q35 (q49.run i))) q57 q59 :);
        have q61 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q60 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q51 _ q62 _ (fun i => (Grid d × Fin (q2 (q11.run (q33.run (q49.run i))))) × Fin (q35 (q49.run i)))
        (@Transfer.Prog.models_empty q49.stage) q61 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ q66 _ (@Transfer.Prog.models_empty q49.stage) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj (fixed
        (Grid d))) _ idxFin _ (fun i => inferInstance) q55 q67 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_1 j) _ q53 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj
        (HFin j)) _ idxFin _ (fun i => inferInstance) q68 q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj (HCoord d j)) _ idxFin _ (fun i => inferInstance) q60
        (Transfer.Prog.rep_read _ _ _ _ _ q65 _ q70) :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_1 k) _ q58 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj (HFin k)) _ idxFin _
        (fun i => inferInstance) q71 q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj q62) _ idxFin _ (fun i => inferInstance) q63 (Transfer.Prog.rep_read _ _ _ _ _ q64 _ q73) :);
        have q104 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q103) _ (@Transfer.Prog.models_push _ _ _ _ _ k _ _ q53 (Rep.reidx q36 q49)) :); have q107 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.2 ρ.1.2 ↥D.K) q96 _ q106 _ (fun i => J.formal d (q2 (q11.run (q33.run (q49.run i)))) (q35 (q49.run i))) q74 q104 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q15 _ (fun i => q13 (q33.run
        (q49.run i))) (@Transfer.Prog.models_empty q49.stage) (Rep.reidx (Rep.reidx q14 q33) q49) :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q15) _ q109 :);
        have q111 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ q21 _ (fun i => Nat.cast (q13 (q33.run (q49.run i)))) (@Transfer.Prog.models_empty q49.stage) q110 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ q108 _
        (fun i => 2 * (a + b) * Param.L u ^ 2) q111 (@Transfer.tr_std _ ℝ _) :); have q113 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q21 q108) _ q112 :); have q115 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q18 _ q114 _ (fun i => Nat.cast (q13 (q33.run (q49.run i))) * (2 * (a + b) * Param.L u ^ 2)) q107 q113 :); have q116 := (Transfer.Prog.tr_readProp _ (fun
        (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × Matrix ρ.1.2 ρ.1.2 ↥D.K) × ℝ) => @And (@Eq ℕ (@Matrix.rank ρ.1.1.1.2 ρ.1.1.1.2 ↥D.K ρ.1.1.2 _ ρ.1.2) (@Fintype.card ρ.1.1.1.2 ρ.1.1.2)) ((∀ (i j : ρ.1.1.1.2), IsIntegral ℤ
        (ρ.1.2 i j)) ∧ ∀ (i j : ρ.1.1.1.2) (v : Arch ↥D.K), ‖DFunLike.coe v (ρ.1.2 i j)‖ ≤ Real.exp ρ.2)) _ _ q115 :); have q119 := (fun (q117 : ShelfModel.Sample) => q0 (q12 (q33.run (q49.run q117))) _ (q34 (q49.run q117)) (q50 q117) :);
        (Transfer.doneBase q49.stage _ (Transfer.finish (sane q106 q114) _ q116 q119) :) :); (Transfer.dischargeProof _ _ _ h₂ _ q48 q121 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q33.stage Type ℕ) q122 :) :);
        (Transfer.dischargeProof _ _ _ h₁ _ q32 q124 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11.stage Type ℕ) q125 :) :); (Transfer.dischargeProof _ _ _ h _ q10 q127 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q128 :)
      exact Transfer.doneClose _ _ q130); clear j k formal_valid p hj hk h h₁ h₂; intro j h capture h₁ k h₂)
  have hg := J.formal_good d j hd h k
  refine ⟨hg.rank, hg.integral, fun x y v => (hg.bound x y v).trans (Real.exp_le_exp.mpr ?_)⟩
  refine (mul_le_mul_of_nonneg_right ((sub_le_self _ (by positivity)).trans
    (add_le_add h₁ (le_trans (by exact_mod_cast y.2.isLt.le) h₂))) (sq_nonneg _)).trans ?_
  apply le_of_eq; ring

set_option maxHeartbeats 4000000 in
lemma formal_band (p : HP D.S (HCoord d j ×ᵢ HFin k)) (hd : d ∣ u.D)
    (hj : PowTwo j) (x y : D.S) (g : Hy Gate)
    (h : (formal J p).raw.coeff x y g ≠ 0) :
    let f := hpSub p hpSnd
    hval (f x) ≤ hval (f y) ∧
    Op.archBdd ((formal J p).raw.coeff x y g)
      (((j : ℝˢ) + hval (f y) - hval (f x)) * std (u.L^2)) := by
  dsimp only [formal] at h ⊢
  rw [Op.coeff_inflate, ArchKit.formalOp, Op.coeff_ofMatrix] at h ⊢
  split_ifs at h ⊢ <;> try exact (h rfl).elim
  (suffices q0 : ∀ {j : ℕ}, (∃ (k : ℕ), j = Nat.cast (nat_lit 2) ^ k) → ∀ {k : ℕ} (capture : Type) (p : Port capture ((Grid d × Fin j) × Fin k)) (x y : capture), ¬J.formal d j k (p.get x) (p.get y) = OfNat.ofNat
     (nat_lit 0) → ((Port.sub p Port.snd).get x).val ≤ ((Port.sub p Port.snd).get y).val ∧ ∀ (v : Arch ↥D.K), ‖DFunLike.coe v (J.formal d j k (p.get x) (p.get y))‖ ≤ Real.exp ((Nat.cast j + Nat.cast
     ((Port.sub p Port.snd).get y).val - Nat.cast ((Port.sub p Port.snd).get x).val) * Param.L u ^ OfNat.ofNat (nat_lit 2)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q17 := GermKit.U.standard Type
      let q18 := D.S
      let q30 := ProdObj (HCoord d j) (HFin k)
      let q36 := HP q18 q30
      have q43 := @ActData.nf E u D
      have q44 := @ActData.gal E u D
      let q45 := HMatrix q30 q30 ↥D.K
      have q46 := @ArchKit.formalOp._proof_1 E u _ q43 q44 D.arena J d j k
      let q47 := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Matrix (Coord d ρ.1.2 × Fin ρ.2) (Coord d ρ.1.2 × Fin ρ.2) ↥D.K) (fun ρ => J.formal d ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ)
        (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty j) k) q45 q46
      let q48 := ieval (hpGet p) x
      let q49 := ieval (hpGet p) y
      let q70 := Arr q18 q30
      have q79 := @IntermediateField.instSubfieldClass ℚ ℂ Rat.instField Complex.instField DivisionRing.toRatAlgebra
      have q80 := @SubringClass.toSubsemiringClass _ _ _ _ (@SubfieldClass.toSubringClass _ _ _ _ q79)
      have q81 := @SubsemiringClass.toAddSubmonoidClass _ _ _ _ q80
      have q82 := @AddSubmonoidClass.toZeroMemClass _ _ _ _ q81
      let q83 := HMatrix.entry q47 q48 q49
      let q87 := hpGet (hpSub p hpSnd)
      let q88 := ieval q87 x
      let q112 := hval q88
      let q114 := ieval q87 y
      let q118 := hval q114
      let q134 : (Hy ℝ) := hnatCast q118
      let q135 := hnatCast j + q134
      let q136 : (Hy ℝ) := hnatCast q112
      let q137 := q135 - q136
      let q138 := std (Param.L u ^ 2)
      have q139 := @instAddHy._proof_1 ℝ Real.instAdd (hnatCast j) q134
      let q151 := q137 * q138
      have q173 := fun (q1 : ShelfModel.Stage) => have q171 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 j q2) => have q9 := (fun (q4 : Obj.El (fixed ℕ)) (q5 : Reidx q1) (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q5.stage q4 q6) =>
        have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q4) _ (@Transfer.Prog.models_push _ _ _ _ _ q4 _ q6 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
        (@Transfer.tr_std _ ℕ _)) q7) :); (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q3 q5) q8 :) :); have q10 := (@Transfer.tr_ex q1 (fixed ℕ) (fun i => ℕ) (fun k => j = 2 ^ k) (fun i k => q2 i = Nat.cast 2 ^ k)
        (@Transfer.tr_std q1 Type ℕ) q9 :); have q170 := (fun (q11 : Reidx q1) (q12 : ∀ (i : ShelfModel.Sample), ∃ k, q2 (q11.run i) = Nat.cast 2 ^ k) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ (fixed (Grid d)) _
        (fun i => Grid d) (@Transfer.Prog.models_empty q11.stage) (@Transfer.tr_std q11.stage Type (Grid d)) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ (fun i => q2 (q11.run i))
        (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ (HFin j) _ (fun i => Fin (q2
        (q11.run i))) q20 q22 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ (HCoord d j) _ (fun i => Grid d × Fin (q2 (q11.run i)))
        (@Transfer.Prog.models_empty q11.stage) q24 :); have q168 := (fun (q13 : ShelfModel.Sample → ℕ) (q14 : Rep q11.stage k q13) => have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q13
        (@Transfer.Prog.models_empty q11.stage) q14 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ (HFin k) _ (fun i => Fin (q13 i)) q25 q27 :);
        have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q28 :); have q166 := (fun (q15 : ShelfModel.Sample → Type) (q16 : Rep q11.stage q18 q15) => have q19 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q17 _ q18 _ q15 (@Transfer.Prog.models_empty q11.stage) q16 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q30 _ (fun i => (Grid d × Fin (q2 (q11.run i))) × Fin (q13 i)) q19 q29 :);
        have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q31 :); have q165 := (fun (q33 : Reidx q11.stage) (q34 : (i : ShelfModel.Sample) → Port (q15 (q33.run i)) ((Grid d × Fin (q2 (q11.run (q33.run i)))) × Fin (q13
        (q33.run i)))) (q35 : Rep q33.stage p q34) => have q163 := (fun (q37 : Reidx q33.stage) (q38 : (i : ShelfModel.Sample) → q15 (q33.run (q37.run i))) (q39 : Rep q37.stage x q38) => have q161 := (fun (q40 : Reidx q37.stage)
        (q41 : (i : ShelfModel.Sample) → q15 (q33.run (q37.run (q40.run i)))) (q42 : Rep q40.stage y q41) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ (fixed (Grid d)) _ (fun i => Grid d)
        (@Transfer.Prog.models_empty q40.stage) (@Transfer.tr_std q40.stage Type (Grid d)) :); have q51 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q33) q37) q40 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ j _ (fun i => q2 (q11.run (q33.run (q37.run (q40.run i))))) (@Transfer.Prog.models_empty q40.stage) q51 :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q52 :);
        have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ (HFin j) _ (fun i => Fin (q2 (q11.run (q33.run (q37.run (q40.run i)))))) q50 q53 :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q54 :);
        have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ (HCoord d j) _ (fun i => Grid d × Fin (q2 (q11.run (q33.run (q37.run (q40.run i)))))) (@Transfer.Prog.models_empty q40.stage) q55 :); have q57 := (Rep.reidx (Rep.reidx
        (Rep.reidx q14 q33) q37) q40 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q13 (q33.run (q37.run (q40.run i)))) (@Transfer.Prog.models_empty q40.stage) q57 :);
        have q59 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ (HFin k) _ (fun i => Fin (q13 (q33.run (q37.run (q40.run i))))) q56 q59 :);
        have q61 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q30 _ (fun i => (Grid d × Fin (q2 (q11.run (q33.run (q37.run (q40.run i)))))) × Fin (q13
        (q33.run (q37.run (q40.run i))))) (@Transfer.Prog.models_empty q40.stage) q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q30 _ (fun i => (Grid d × Fin (q2 (q11.run (q33.run (q37.run (q40.run i)))))) × Fin
        (q13 (q33.run (q37.run (q40.run i))))) q62 q61 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) q45 _ q47 _ (fun i => J.formal d (q2 (q11.run (q33.run (q37.run (q40.run i))))) (q13 (q33.run (q37.run
        (q40.run i))))) q63 (@Transfer.Prog.rep_read _ _ _ _ _ q45 q46 _ (@Transfer.Prog.models_push _ _ _ _ _ k _ _ q52 q57)) :); have q65 := (Rep.reidx (Rep.reidx (Rep.reidx q16 q33) q37) q40 :); have q66 := (Transfer.Prog.models_push _
        (fun ρ => Type) q17 _ q18 _ (fun i => q15 (q33.run (q37.run (q40.run i)))) (@Transfer.Prog.models_empty q40.stage) q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q30 _ (fun i => (Grid d × Fin (q2 (q11.run
        (q33.run (q37.run (q40.run i)))))) × Fin (q13 (q33.run (q37.run (q40.run i))))) q66 q61 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) q36 _ p _ (fun i => q34 (q37.run (q40.run i))) q67 (Rep.reidx
        (@Rep.reidx _ q36 _ p q34 q35 q37) q40) :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q18 q30 p) _ q68 :); have q71 := (@Transfer.Prog.models_push q40.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
        ρ.1.2 → ρ.2) q70 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q17 Transfer.Prog.empty q18) q30) (hpGet p) (fun i => ⟨⟨PUnit.unit, q15 (q33.run (q37.run
        (q40.run i)))⟩, (Grid d × Fin (q2 (q11.run (q33.run (q37.run (q40.run i)))))) × Fin (q13 (q33.run (q37.run (q40.run i))))⟩) (fun i => (q34 (q37.run (q40.run i))).get) q67 q69 :); have q72 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) q18 _ x _ (fun i => q38 (q40.run i)) q71 (Rep.reidx q39 q40) :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q18 q30 (hpGet p) x) _ q72 :); have q74 := (@Transfer.Prog.models_push q40.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 ↥D.K) (fun ρ => ρ.1.1.2) q30 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) q45 (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => Type) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q17 Transfer.Prog.empty q30) q30) q47) q48 (fun i => ⟨⟨⟨PUnit.unit, (Grid d × Fin (q2 (q11.run (q33.run (q37.run (q40.run i)))))) × Fin (q13 (q33.run (q37.run
        (q40.run i))))⟩, (Grid d × Fin (q2 (q11.run (q33.run (q37.run (q40.run i)))))) × Fin (q13 (q33.run (q37.run (q40.run i))))⟩, J.formal d (q2 (q11.run (q33.run (q37.run (q40.run i))))) (q13 (q33.run (q37.run (q40.run i))))⟩) (fun i =>
        (q34 (q37.run (q40.run i))).get (q38 (q40.run i))) q64 q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q18 _ y _ q41 q71 q42 :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q18 q30
        (hpGet p) y) _ q75 :); have q77 := (@Transfer.Prog.models_push q40.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 ↥D.K) × ρ.1.1.2) (fun ρ => ρ.1.1.2) q30 (Transfer.Prog.push
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 ↥D.K) (fun ρ => ρ.1.1.2) q30 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) q45 (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => Type) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q17 Transfer.Prog.empty q30) q30) q47) q48) q49 (fun i => ⟨⟨⟨⟨PUnit.unit, (Grid d × Fin (q2 (q11.run (q33.run (q37.run (q40.run i)))))) × Fin (q13 (q33.run (q37.run
        (q40.run i))))⟩, (Grid d × Fin (q2 (q11.run (q33.run (q37.run (q40.run i)))))) × Fin (q13 (q33.run (q37.run (q40.run i))))⟩, J.formal d (q2 (q11.run (q33.run (q37.run (q40.run i))))) (q13 (q33.run (q37.run (q40.run i))))⟩, (q34
        (q37.run (q40.run i))).get (q38 (q40.run i))⟩) (fun i => (q34 (q37.run (q40.run i))).get (q41 i)) q74 q76 :); have q78 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMatrix.entry._proof_1 q30 q30 ↥D.K q47 q48 q49) _ q77 :);
        have q84 := (Transfer.tr_eq _ _ q83 _ _ _ q78 (@Transfer.tr_std q40.stage ↥D.K 0) :); have q159 := (fun (q85 : Reidx q40.stage) (q86 : ∀ (i : ShelfModel.Sample), ¬J.formal d (q2 (q11.run (q33.run (q37.run (q40.run (q85.run i))))))
        (q13 (q33.run (q37.run (q40.run (q85.run i))))) ((q34 (q37.run (q40.run (q85.run i)))).get (q38 (q40.run (q85.run i)))) ((q34 (q37.run (q40.run (q85.run i)))).get (q41 (q85.run i))) = 0) => have q89 := (Transfer.Prog.models_push _
        (fun ρ => Type) q17 _ q18 _ (fun i => q15 (q33.run (q37.run (q40.run (q85.run i))))) (@Transfer.Prog.models_empty q85.stage) (Rep.reidx q65 q85) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q13
        (q33.run (q37.run (q40.run (q85.run i))))) (@Transfer.Prog.models_empty q85.stage) (Rep.reidx q57 q85) :); have q91 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q17 _ (HFin k) _ (fun i => Fin (q13 (q33.run (q37.run (q40.run (q85.run i)))))) q89 q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ (fixed (Grid d)) _ (fun i => Grid d)
        (@Transfer.Prog.models_empty q85.stage) (@Transfer.tr_std q85.stage Type (Grid d)) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ (HFin j) _ (fun i => Fin (q2 (q11.run (q33.run (q37.run (q40.run
        (q85.run i))))))) q93 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ j _ _ (@Transfer.Prog.models_empty q85.stage) (@Rep.reidx _ _ _ j _ q51 q85))) :);
        have q95 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ (HCoord d j) _ (fun i => Grid d × Fin (q2 (q11.run (q33.run (q37.run (q40.run
        (q85.run i))))))) (@Transfer.Prog.models_empty q85.stage) q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ (HFin k) _ (fun i => Fin (q13 (q33.run (q37.run (q40.run (q85.run i)))))) q96 q91 :);
        have q98 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q30 _ (fun i => (Grid d × Fin (q2 (q11.run (q33.run (q37.run (q40.run
        (q85.run i))))))) × Fin (q13 (q33.run (q37.run (q40.run (q85.run i)))))) q89 q98 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ (HFin k) _ (fun i => Fin (q13 (q33.run (q37.run (q40.run
        (q85.run i)))))) q99 q91 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) q36 _ p _ (fun i => q34 (q37.run (q40.run (q85.run i)))) q100 (@Rep.reidx _ q36 _ p _ (Rep.reidx
        (@Rep.reidx _ q36 _ p q34 q35 q37) q40) q85) :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpSnd._proof_1 (HCoord d j) (HFin k)) _ q97 :); have q103 := (@Transfer.Prog.models_push q85.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Port ρ.1.1.2 ρ.1.2) (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP q30 (HFin k)) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2) q36
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q17 Transfer.Prog.empty q18) q30)
        (HFin k)) p) hpSnd (fun i => ⟨⟨⟨⟨PUnit.unit, q15 (q33.run (q37.run (q40.run (q85.run i))))⟩, (Grid d × Fin (q2 (q11.run (q33.run (q37.run (q40.run (q85.run i))))))) × Fin (q13 (q33.run (q37.run (q40.run (q85.run i)))))⟩, Fin (q13
        (q33.run (q37.run (q40.run (q85.run i)))))⟩, q34 (q37.run (q40.run (q85.run i)))⟩) (fun i => Port.snd) q101 q102 :); have q104 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpSub._proof_1 q18 q30 (HFin k) p hpSnd) _ q103 :);
        have q105 := (@Transfer.Prog.models_push q85.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) (HP q18 (HFin k)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q17
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q17 Transfer.Prog.empty q18) (HFin k)) (hpSub p hpSnd) (fun i => ⟨⟨PUnit.unit, q15 (q33.run (q37.run (q40.run (q85.run i))))⟩, Fin (q13 (q33.run (q37.run (q40.run (q85.run i)))))⟩)
        (fun i => Port.sub (q34 (q37.run (q40.run (q85.run i)))) Port.snd) q92 q104 :); have q106 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q18 (HFin k) (hpSub p hpSnd)) _ q105 :);
        have q107 := (@Transfer.Prog.models_push q85.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q18 (HFin k)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q17
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q17 Transfer.Prog.empty q18) (HFin k)) q87 (fun i => ⟨⟨PUnit.unit, q15 (q33.run (q37.run (q40.run (q85.run i))))⟩, Fin (q13 (q33.run (q37.run (q40.run (q85.run i)))))⟩) (fun i =>
        (Port.sub (q34 (q37.run (q40.run (q85.run i)))) Port.snd).get) q92 q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q18 _ x _ (fun i => q38 (q40.run (q85.run i))) q107 (Rep.reidx (Rep.reidx q39 q40) q85) :);
        have q109 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q18 (HFin k) q87 x) _ q108 :); have q110 := (@Transfer.Prog.models_push q85.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin k)
        (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) q88 (fun i => ⟨PUnit.unit, q13 (q33.run (q37.run (q40.run (q85.run i))))⟩) (fun i => (Port.sub (q34 (q37.run (q40.run (q85.run i)))) Port.snd).get (q38
        (q40.run (q85.run i)))) q90 q109 :); have q111 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 k q88) _ q110 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q112 _ (fun i => ((Port.sub (q34 (q37.run
        (q40.run (q85.run i)))) Port.snd).get (q38 (q40.run (q85.run i)))).val) (@Transfer.Prog.models_empty q85.stage) q111 :); have q115 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q18 (HFin k) q87 y) _
        (@Transfer.Prog.models_push _ _ _ q18 _ y _ _ q107 (@Rep.reidx _ q18 _ y q41 q42 q85)) :); have q116 := (@Transfer.Prog.models_push q85.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin k) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        ℕ) (fixed ℕ) Transfer.Prog.empty k) q114 (fun i => ⟨PUnit.unit, q13 (q33.run (q37.run (q40.run (q85.run i))))⟩) (fun i => (Port.sub (q34 (q37.run (q40.run (q85.run i)))) Port.snd).get (q41 (q85.run i))) q90 q115 :);
        have q117 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 k q114) _ q116 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q118 _ (fun i => ((Port.sub (q34 (q37.run (q40.run (q85.run i)))) Port.snd).get
        (q41 (q85.run i))).val) q113 q117 :); have q120 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q119 :); have q121 := (Transfer.Prog.rep_read _ _ _ _ _ q46 _ (@Transfer.Prog.models_push _ _ _ _ _ k _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ j _ _ (@Transfer.Prog.models_empty q85.stage) (@Rep.reidx _ _ _ j _ q51 q85)) (Rep.reidx q57 q85)) :); have q122 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q30 _ (fun i =>
        (Grid d × Fin (q2 (q11.run (q33.run (q37.run (q40.run (q85.run i))))))) × Fin (q13 (q33.run (q37.run (q40.run (q85.run i)))))) (@Transfer.Prog.models_empty q85.stage) q98 :); have q123 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q17 _ q30 _ (fun i => (Grid d × Fin (q2 (q11.run (q33.run (q37.run (q40.run (q85.run i))))))) × Fin (q13 (q33.run (q37.run (q40.run (q85.run i)))))) q122 q98 :); have q124 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.2 ρ.2 ↥D.K) q45 _ q47 _ (fun i => J.formal d (q2 (q11.run (q33.run (q37.run (q40.run (q85.run i)))))) (q13 (q33.run (q37.run (q40.run (q85.run i)))))) q123 q121 :); have q125 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hpGet._proof_1 q18 q30 p) _ (@Transfer.Prog.models_push _ _ _ q36 _ p _ _ q99 (@Rep.reidx _ q36 _ p _ (Rep.reidx (@Rep.reidx _ q36 _ p q34 q35 q37) q40) q85)) :); have q126 := (@Transfer.Prog.models_push q85.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q70 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q17 Transfer.Prog.empty q18) q30) (hpGet p) (fun i =>
        ⟨⟨PUnit.unit, q15 (q33.run (q37.run (q40.run (q85.run i))))⟩, (Grid d × Fin (q2 (q11.run (q33.run (q37.run (q40.run (q85.run i))))))) × Fin (q13 (q33.run (q37.run (q40.run (q85.run i)))))⟩) (fun i => (q34 (q37.run (q40.run
        (q85.run i)))).get) q99 q125 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q18 _ x _ (fun i => q38 (q40.run (q85.run i))) q126 (Rep.reidx (Rep.reidx q39 q40) q85) :); have q128 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 q18 q30 (hpGet p) x) _ q127 :); have q129 := (@Transfer.Prog.models_push q85.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 ↥D.K) (fun ρ => ρ.1.1.2) q30 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) q45 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q17 Transfer.Prog.empty q30) q30) q47) q48
        (fun i => ⟨⟨⟨PUnit.unit, (Grid d × Fin (q2 (q11.run (q33.run (q37.run (q40.run (q85.run i))))))) × Fin (q13 (q33.run (q37.run (q40.run (q85.run i)))))⟩, (Grid d × Fin (q2 (q11.run (q33.run (q37.run (q40.run (q85.run i))))))) × Fin
        (q13 (q33.run (q37.run (q40.run (q85.run i)))))⟩, J.formal d (q2 (q11.run (q33.run (q37.run (q40.run (q85.run i)))))) (q13 (q33.run (q37.run (q40.run (q85.run i)))))⟩) (fun i => (q34 (q37.run (q40.run (q85.run i)))).get (q38
        (q40.run (q85.run i)))) q124 q128 :); have q130 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q18 q30 (hpGet p) y) _ (@Transfer.Prog.models_push _ _ _ q18 _ y _ _ q126 (@Rep.reidx _ q18 _ y q41 q42 q85)) :);
        have q131 := (@Transfer.Prog.models_push q85.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 ↥D.K) × ρ.1.1.2) (fun ρ => ρ.1.1.2) q30 (Transfer.Prog.push
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 ↥D.K) (fun ρ => ρ.1.1.2) q30 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) q45 (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => Type) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q17 Transfer.Prog.empty q30) q30) q47) q48) q49 (fun i => ⟨⟨⟨⟨PUnit.unit, (Grid d × Fin (q2 (q11.run (q33.run (q37.run (q40.run (q85.run i))))))) × Fin (q13 (q33.run
        (q37.run (q40.run (q85.run i)))))⟩, (Grid d × Fin (q2 (q11.run (q33.run (q37.run (q40.run (q85.run i))))))) × Fin (q13 (q33.run (q37.run (q40.run (q85.run i)))))⟩, J.formal d (q2 (q11.run (q33.run (q37.run (q40.run (q85.run i))))))
        (q13 (q33.run (q37.run (q40.run (q85.run i)))))⟩, (q34 (q37.run (q40.run (q85.run i)))).get (q38 (q40.run (q85.run i)))⟩) (fun i => (q34 (q37.run (q40.run (q85.run i)))).get (q41 (q85.run i))) q129 q130 :);
        have q132 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMatrix.entry._proof_1 q30 q30 ↥D.K q47 q48 q49) _ q131 :); have q133 := (Transfer.Prog.models_push _ (fun ρ => ↥D.K) (fixed ↥D.K) _ q83 _ (fun i => J.formal d (q2 (q11.run (q33.run
        (q37.run (q40.run (q85.run i)))))) (q13 (q33.run (q37.run (q40.run (q85.run i))))) ((q34 (q37.run (q40.run (q85.run i)))).get (q38 (q40.run (q85.run i)))) ((q34 (q37.run (q40.run (q85.run i)))).get (q41 (q85.run i))))
        (@Transfer.Prog.models_empty q85.stage) q132 :); have q140 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast j) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ j _ _
        (@Transfer.Prog.models_empty q85.stage) (@Rep.reidx _ _ _ j _ q51 q85)) :); have q141 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast j) _ (fun i => Nat.cast (q2 (q11.run (q33.run (q37.run (q40.run
        (q85.run i))))))) (@Transfer.Prog.models_empty q85.stage) q140 :); have q142 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q118) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q118 _ _
        (@Transfer.Prog.models_empty q85.stage) q117) :); have q143 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q134 _ (fun i => Nat.cast ((Port.sub (q34 (q37.run (q40.run (q85.run i)))) Port.snd).get (q41
        (q85.run i))).val) q141 q142 :); have q144 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q135 _ (fun i => Nat.cast (q2 (q11.run (q33.run (q37.run (q40.run (q85.run i)))))) + Nat.cast ((Port.sub (q34 (q37.run (q40.run
        (q85.run i)))) Port.snd).get (q41 (q85.run i))).val) (@Transfer.Prog.models_empty q85.stage) (Transfer.Prog.rep_read _ _ _ _ _ q139 _ q143) :); have q145 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast q112) _ q113 :); have q146 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q136 _ (fun i => Nat.cast ((Port.sub (q34 (q37.run (q40.run (q85.run i)))) Port.snd).get (q38 (q40.run
        (q85.run i)))).val) q144 q145 :); have q147 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub q135 q136) _ q146 :); have q148 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q137 _ (fun i => Nat.cast
        (q2 (q11.run (q33.run (q37.run (q40.run (q85.run i)))))) + Nat.cast ((Port.sub (q34 (q37.run (q40.run (q85.run i)))) Port.snd).get (q41 (q85.run i))).val - Nat.cast ((Port.sub (q34 (q37.run (q40.run (q85.run i)))) Port.snd).get (q38
        (q40.run (q85.run i)))).val) (@Transfer.Prog.models_empty q85.stage) q147 :); have q149 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q138 _ (fun i => Param.L u ^ 2) q148 (@Transfer.tr_std q85.stage ℝ (Param.L u ^ 2)) :);
        have q150 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q137 q138) _ q149 :); have q152 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q151 _ (fun i => (Nat.cast (q2 (q11.run (q33.run (q37.run
        (q40.run (q85.run i)))))) + Nat.cast ((Port.sub (q34 (q37.run (q40.run (q85.run i)))) Port.snd).get (q41 (q85.run i))).val - Nat.cast ((Port.sub (q34 (q37.run (q40.run (q85.run i)))) Port.snd).get (q38 (q40.run
        (q85.run i)))).val) * Param.L u ^ 2) q133 q150 :); have q153 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (v : Arch ↥D.K), ‖DFunLike.coe v ρ.1.2‖ ≤ Real.exp ρ.2) _ _ q152 :); have q154 := (Transfer.tr_and _
        (Op.archBdd q83 q151) _ _ q120 q153 :); have q157 := (fun (q155 : ShelfModel.Sample) => q0 (q12 (q33.run (q37.run (q40.run (q85.run q155))))) _ _ _ _ (q86 q155) :); (Transfer.doneBase q85.stage _
        (Transfer.finish _ _ q154 q157) :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_not _ _ q84) q159 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q16 q33) q37) q161 :) :); (Transfer.discharge _ _ _ _ _
        (Rep.reidx q16 q33) q163 :) :); (Transfer.discharge _ _ q36 _ _ q32 q165 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11.stage (Type 1) Type) q166 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q11.stage Type ℕ) q168 :) :); (Transfer.dischargeProof _ _ _ hj _ q10 q170 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q171 :)
      exact Transfer.doneClose _ _ q173); rename_i qc1 _; clear j k formal_band p hj x y qc1 h; intro j hj k capture p x y h)
  have hg := J.formal_good d j hd hj k
  refine ⟨le_of_not_gt ?_, hg.bound (p.get x) (p.get y)⟩
  exact fun hlt => h (hg.tri _ _ hlt)

end Arch.Frame

namespace Jets.Workshop

variable {s : ℝ} (W : Workshop D s) (J : ArchKit D.arena)

def frameF (t : u.Γ) : Frame D (u.lvl none) := Frame.tor J (W.station none) t

def frameO (i : Fin u.cap) : Frame D (u.lvl (some i)) := Frame.formal J (W.both (some i))

lemma frameF_valid (t : u.Γ) :
    (W.frameF J t).Valid (2 * (s * u.L^5) * u.L^2) :=
  Frame.tor_valid J _ (u.lvl_dvd _) (u.j_sized D.large W.pos none) _

lemma frameO_valid (i : Fin u.cap) :
    (W.frameO J i).Valid (2 * (u.jScale s (some i) + s*u.L^2) * u.L^2) :=
  Frame.formal_valid J _ (u.lvl_dvd _) (u.j_sized D.large W.pos _) (u.k_sized D.large W.pos)

lemma frameO_band (i : Fin u.cap) (x y : D.S) (g : Hy Gate)
    (h : (W.frameO J i).raw.coeff x y g ≠ 0) :
    hval (W.probe x) ≤ hval (W.probe y) ∧
    Op.archBdd ((W.frameO J i).raw.coeff x y g)
      (((u.j D.n s (some i) : ℝˢ) + hval (W.probe y) - hval (W.probe x)) * std (u.L^2)) := by
  have := Frame.formal_band J (W.both (some i)) (u.lvl_dvd _)
    (u.j_sized D.large W.pos _).dyadic x y g h
  rw [show hpSub (W.both (some i)) hpSnd = W.probe from hpPair_snd _] at this
  exact this

variable {M : Type} (l : Layout u M)

section F

variable (β : M → ℤ) (t : u.Γ)

lemma testF_eq :
    W.testF J l β t = (W.frameF J t).test (gates D.arena l (u.lvl_dvd _) β) :=
  Frame.tor_eq ..

lemma testF_good : (W.testF J l β t).Good D.n := by
  rw [testF_eq]; exact (W.frameF_valid J t).test_good _

lemma testF_eligible : Eligible D.n l.safe (W.testF J l β t) := by
  rw [testF_eq]
  exact (W.frameF_valid J t).eligible (fun _ => l.mark_shift _)

lemma testF_diag (x y : D.S) (g : Hy Gate)
    (h : (W.testF J l β t).coeff x y g ≠ 0) : W.probe x = W.probe y :=
  Op.diag_inflate (W.orth_probe none).symm h

lemma testF_tri : Tri W (W.testF J l β t) :=
  fun x y g h => by rw [W.testF_diag J l β t x y g h]

lemma testF_onPool : OnPort W.pool (W.testF J l β t) := by
  rw [testF, station, Op.inflate_subport]
  exact ⟨_, rfl⟩

end F

section O

variable (i : Fin u.cap) (β : M → ℤ)

lemma testO_eq :
    W.testO J l i β = (W.frameO J i).test (gates D.arena l (u.lvl_dvd _) β) :=
  Frame.formal_eq ..

lemma testO_good : (W.testO J l i β).Good D.n := by
  rw [testO_eq]; exact (W.frameO_valid J i).test_good _

lemma testO_eligible : Eligible D.n l.safe (W.testO J l i β) := by
  rw [testO_eq]
  exact (W.frameO_valid J i).eligible (fun _ => l.mark_shift _)

lemma testO_diag (x y : D.S) (g : Hy Gate)
    (h : (W.testO J l i β).coeff x y g ≠ 0) : W.fl x = W.fl y :=
  Op.diag_inflate (W.orth_fl_both i) h

lemma testO_tri : Tri W (W.testO J l i β) := by
  intro x y g h
  rw [testO_eq, Frame.coeff_test] at h
  exact (W.frameO_band J i x y _ h).1

lemma _root_.OAI.NumberTheory.RankCircuits.Pas.hpSub_pair {S A B C : Obj.{0}} (x : HP S A)
    (y : HP A B) (z : HP A C) (h : hpOrth y z) :
    hpSub x (hpPair y z h) = hpPair (hpSub x y) (hpSub x z) (h.inside x) := by
  (suffices q0 : ∀ {A B C : Type} (y : Port A B) (z : Port A C) (h : Port.Orth y z) {S : Type} (x : Port S A) (capture : Port.Orth (Port.sub x y) (Port.sub x z)), Port.sub x (Port.pair y z (hpPair._proof_1
     ⟨⟨⟨⟨⟨⟨PUnit.unit, A⟩, B⟩, C⟩, y⟩, z⟩, h⟩)) = Port.pair (Port.sub x y) (Port.sub x z) (hpPair._proof_1 ⟨⟨⟨⟨⟨⟨PUnit.unit, S⟩, B⟩, C⟩, Port.sub x y⟩, Port.sub x z⟩, capture⟩) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q48 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) B) C
      let q51 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S B) q48 (hpSub x y)
      have q56 := @hpSub._proof_1 S A (ProdObj B C) x (hpPair y z h)
      have q75 := hpPair._proof_2 _ _ (@hpOrth.inside _ _ _ S _ _ h x)
      have q87 := @hpOrth.inside _ _ _ S _ _ h x
      have q106 := fun (q1 : ShelfModel.Stage) => have q104 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q102 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 B q5) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ q5 q9 q6 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q10 :);
        have q100 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q1 C q7) => have q99 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → Port (q2 (q12.run i)) (q5 (q12.run i))) (q14 : Rep q12.stage y q13) =>
        have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q3 q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ C _ (fun i =>
        q7 (q12.run i)) q15 (Rep.reidx q8 q12) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q16 :); have q98 := (fun (q18 : Reidx q12.stage) (q19 : (i : ShelfModel.Sample) → Port (q2 (q12.run (q18.run i))) (q7
        (q12.run (q18.run i)))) (q20 : Rep q18.stage z q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q12.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx
        (Rep.reidx q3 q12) q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ (fun i => q5 (q12.run (q18.run i))) q21 (Rep.reidx (Rep.reidx q6 q12) q18) :); have q23 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ C _ (fun i => q7 (q12.run (q18.run i))) q22 (Rep.reidx (Rep.reidx q8 q12) q18) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP A B) _ y _ (fun i => q13 (q18.run i)) q23
        (@Rep.reidx _ _ _ y q13 q14 q18) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.1.2 ρ.1.2) (HP A C) _ z _ q19 q24 q20 :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => Port.Orth ρ.1.2 ρ.2) _ _ q25 :);
        have q97 := (fun (q27 : Reidx q18.stage) (q28 : ∀ (i : ShelfModel.Sample), Port.Orth (q13 (q18.run (q27.run i))) (q19 (q27.run i))) => have q95 := (fun (q29 : ShelfModel.Sample → Type) (q30 : Rep q27.stage S q29) =>
        have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q29 (@Transfer.Prog.models_empty q27.stage) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q12.run (q18.run
        (q27.run i)))) q31 (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q18) q27) :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q32 :); have q94 := (fun (q34 : Reidx q27.stage) (q35 : (i : ShelfModel.Sample) → Port
        (q29 (q34.run i)) (q2 (q12.run (q18.run (q27.run (q34.run i)))))) (q36 : Rep q34.stage x q35) => have q37 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q8 q12) q18) q27) q34 :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ S _ (fun i => q29 (q34.run i)) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx q30 q34) :); have q39 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q12) q18) q27) q34 :); have q40 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ B _ (fun i => q5 (q12.run (q18.run (q27.run (q34.run i))))) q38 q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ C _ (fun i => q7 (q12.run (q18.run (q27.run (q34.run i))))) q40 q37 :);
        have q42 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q18) q27) q34 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q12.run (q18.run (q27.run (q34.run i))))) q38 q42 :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ (fun i => q5 (q12.run (q18.run (q27.run (q34.run i))))) q43 q39 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2)
        (HP S A) _ x _ q35 q44 q36 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP A B) _ y _ (fun i => q13 (q18.run (q27.run (q34.run i)))) q45 (@Rep.reidx _ _ _ y _ (@Rep.reidx _ _ _ y _
        (@Rep.reidx _ _ _ y q13 q14 q18) q27) q34) :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpSub._proof_1 S A B x y) _ q46 :); have q49 := (@Transfer.Prog.models_push q34.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type)
        (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S B) q48 (hpSub x y) (fun i => ⟨⟨⟨PUnit.unit, q29 (q34.run i)⟩, q5 (q12.run (q18.run (q27.run (q34.run i))))⟩, q7 (q12.run (q18.run (q27.run (q34.run i))))⟩) (fun i => Port.sub (q35 i) (q13 (q18.run
        (q27.run (q34.run i))))) q41 q47 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpSub._proof_1 S A C x z) _ (@Transfer.Prog.models_push _ _ _ _ _ z _ _ (@Transfer.Prog.models_push _ _ _ _ _ x _ q35
        (@Transfer.Prog.models_push _ _ _ q4 _ C _ _ q43 q37) q36) (@Rep.reidx _ _ _ z _ (@Rep.reidx _ _ _ z q19 q20 q27) q34)) :); have q52 := (@Transfer.Prog.models_push q34.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Port ρ.1.1.2 ρ.1.2) (fun ρ => Port ρ.1.1.1.2 ρ.1.2) (HP S C) q51 (hpSub x z) (fun i => ⟨⟨⟨⟨PUnit.unit, q29 (q34.run i)⟩, q5 (q12.run (q18.run (q27.run (q34.run i))))⟩, q7
        (q12.run (q18.run (q27.run (q34.run i))))⟩, Port.sub (q35 i) (q13 (q18.run (q27.run (q34.run i))))⟩) (fun i => Port.sub (q35 i) (q19 (q27.run (q34.run i)))) q49 q50 :); have q53 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Port.Orth ρ.1.2 ρ.2) _ _ q52 :); have q92 := (fun (q54 : Reidx q34.stage) (q55 : ∀ (i : ShelfModel.Sample), Port.Orth (Port.sub (q35 (q54.run i)) (q13 (q18.run (q27.run (q34.run (q54.run i)))))) (Port.sub (q35 (q54.run i)) (q19
        (q27.run (q34.run (q54.run i)))))) => have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ (fun i => q5 (q12.run (q18.run (q27.run (q34.run (q54.run i)))))) (@Transfer.Prog.models_empty q54.stage)
        (@Rep.reidx _ q4 _ B _ q39 q54) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ C _ (fun i => q7 (q12.run (q18.run (q27.run (q34.run (q54.run i)))))) q57 (Rep.reidx q37 q54) :);
        have q59 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q29 (q34.run (q54.run i))) (@Transfer.Prog.models_empty q54.stage) (Rep.reidx
        (Rep.reidx q30 q34) q54) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q12.run (q18.run (q27.run (q34.run (q54.run i)))))) q60 (@Rep.reidx _ q4 _ A _ q42 q54) :);
        have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (ProdObj B C) _ (fun i => q5 (q12.run (q18.run (q27.run (q34.run (q54.run i))))) × q7 (q12.run (q18.run (q27.run (q34.run (q54.run i)))))) q61 q59 :);
        have q63 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S A) _ x _ (fun i => q35 (q54.run i)) q62 (@Rep.reidx _ _ _ x q35 q36 q54) :); have q65 := (fun (q64 : ShelfModel.Sample) => q28 (q34.run (q54.run q64)) :);
        have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q12.run (q18.run (q27.run (q34.run (q54.run i)))))) (@Transfer.Prog.models_empty q54.stage) (@Rep.reidx _ q4 _ A _ q42 q54) :);
        have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ (fun i => q5 (q12.run (q18.run (q27.run (q34.run (q54.run i)))))) q66 (Rep.reidx q39 q54) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ C _
        (fun i => q7 (q12.run (q18.run (q27.run (q34.run (q54.run i)))))) q67 (Rep.reidx q37 q54) :); have q69 := (Rep.reidx (@Rep.reidx _ _ _ y _ (@Rep.reidx _ _ _ y _ (@Rep.reidx _ _ _ y q13 q14 q18) q27) q34) q54 :);
        have q70 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP A B) _ y _ (fun i => q13 (q18.run (q27.run (q34.run (q54.run i))))) q68 q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.1.2 ρ.1.2)
        (HP A C) _ z _ (fun i => q19 (q27.run (q34.run (q54.run i)))) q70 (@Rep.reidx _ _ _ z _ (@Rep.reidx _ _ _ z _ (@Rep.reidx _ _ _ z q19 q20 q27) q34) q54) :); have q72 := (@Transfer.Prog.models_assumeProof q54.stage
        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Port ρ.1.1.2 ρ.1.2) × Port ρ.1.1.1.2 ρ.1.2) (fun ρ => Port.Orth ρ.1.2 ρ.2) (hpOrth y z) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Port ρ.1.1.2 ρ.1.2) (fun ρ => Port ρ.1.1.1.2 ρ.1.2) (HP A C) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP A B)
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) B) C) y) z) h
        (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q12.run (q18.run (q27.run (q34.run (q54.run i)))))⟩, q5 (q12.run (q18.run (q27.run (q34.run (q54.run i)))))⟩, q7 (q12.run (q18.run (q27.run (q34.run (q54.run i)))))⟩, q13 (q18.run (q27.run (q34.run
        (q54.run i))))⟩, q19 (q27.run (q34.run (q54.run i)))⟩) q65 q71 :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (hpPair._proof_2 _ _ h) _ q72 :); have q74 := (@Transfer.Prog.models_push q54.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Port ρ.1.1.2 ρ.1.2) (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP A (ProdObj B C)) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2)
        (HP S A) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) A)
        (ProdObj B C)) x) (hpPair y z h) (fun i => ⟨⟨⟨⟨PUnit.unit, q29 (q34.run (q54.run i))⟩, q2 (q12.run (q18.run (q27.run (q34.run (q54.run i)))))⟩, q5 (q12.run (q18.run (q27.run (q34.run (q54.run i))))) × q7 (q12.run (q18.run (q27.run
        (q34.run (q54.run i)))))⟩, q35 (q54.run i)⟩) (fun i => Port.pair (q13 (q18.run (q27.run (q34.run (q54.run i))))) (q19 (q27.run (q34.run (q54.run i)))) (hpPair._proof_1 ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q12.run (q18.run (q27.run (q34.run
        (q54.run i)))))⟩, q5 (q12.run (q18.run (q27.run (q34.run (q54.run i)))))⟩, q7 (q12.run (q18.run (q27.run (q34.run (q54.run i)))))⟩, q13 (q18.run (q27.run (q34.run (q54.run i))))⟩, q19 (q27.run (q34.run (q54.run i)))⟩, q28 (q34.run
        (q54.run i))⟩)) q63 q73 :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpSub._proof_1 S A B x y) _ (@Transfer.Prog.models_push _ _ _ _ _ y _ _ (@Transfer.Prog.models_push _ _ _ _ _ x _ _
        (@Transfer.Prog.models_push _ _ _ q4 _ B _ _ q61 (Rep.reidx q39 q54)) (@Rep.reidx _ _ _ x q35 q36 q54)) q69) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ (fun i => q5 (q12.run (q18.run (q27.run (q34.run
        (q54.run i)))))) q60 (Rep.reidx q39 q54) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ C _ (fun i => q7 (q12.run (q18.run (q27.run (q34.run (q54.run i)))))) q77 (Rep.reidx q37 q54) :);
        have q79 := (@Transfer.Prog.models_push q54.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S B) q48 (hpSub x y) (fun i => ⟨⟨⟨PUnit.unit, q29 (q34.run (q54.run i))⟩, q5 (q12.run (q18.run
        (q27.run (q34.run (q54.run i)))))⟩, q7 (q12.run (q18.run (q27.run (q34.run (q54.run i)))))⟩) (fun i => Port.sub (q35 (q54.run i)) (q13 (q18.run (q27.run (q34.run (q54.run i)))))) q78 q76 :); have q80 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ C _ (fun i => q7 (q12.run (q18.run (q27.run (q34.run (q54.run i)))))) q61 (Rep.reidx q37 q54) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S A) _ x _ (fun i => q35
        (q54.run i)) q80 (Rep.reidx q36 q54) :); have q82 := (Rep.reidx (@Rep.reidx _ _ _ z _ (@Rep.reidx _ _ _ z q19 q20 q27) q34) q54 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP A C) _ z _ (fun i => q19
        (q27.run (q34.run (q54.run i)))) q81 q82 :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpSub._proof_1 S A C x z) _ q83 :); have q85 := (@Transfer.Prog.models_push q54.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Port ρ.1.1.2 ρ.1.2) (fun ρ => Port ρ.1.1.1.2 ρ.1.2) (HP S C) q51 (hpSub x z) (fun i => ⟨⟨⟨⟨PUnit.unit, q29 (q34.run (q54.run i))⟩, q5 (q12.run (q18.run (q27.run (q34.run
        (q54.run i)))))⟩, q7 (q12.run (q18.run (q27.run (q34.run (q54.run i)))))⟩, Port.sub (q35 (q54.run i)) (q13 (q18.run (q27.run (q34.run (q54.run i)))))⟩) (fun i => Port.sub (q35 (q54.run i)) (q19 (q27.run (q34.run
        (q54.run i))))) q79 q84 :); have q86 := (@Transfer.Prog.models_assumeProof q54.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Port ρ.1.1.2 ρ.1.2) × Port ρ.1.1.1.2 ρ.1.2) (fun ρ => Port.Orth ρ.1.2 ρ.2) (hpOrth
        (hpSub x y) (hpSub x z)) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Port ρ.1.1.2 ρ.1.2) (fun ρ => Port ρ.1.1.1.2 ρ.1.2) (HP S C) q51 (hpSub x z)) (@hpOrth.inside _ _ _ S _ _ h x) (fun i =>
        ⟨⟨⟨⟨⟨PUnit.unit, q29 (q34.run (q54.run i))⟩, q5 (q12.run (q18.run (q27.run (q34.run (q54.run i)))))⟩, q7 (q12.run (q18.run (q27.run (q34.run (q54.run i)))))⟩, Port.sub (q35 (q54.run i)) (q13 (q18.run (q27.run (q34.run
        (q54.run i)))))⟩, Port.sub (q35 (q54.run i)) (q19 (q27.run (q34.run (q54.run i))))⟩) q55 q85 :); have q88 := (Transfer.tr_eq _ _ (hpSub x (hpPair y z h)) (hpPair (hpSub x y) (hpSub x z) q87) _ _
        (Transfer.Prog.rep_read _ _ _ _ _ q56 _ q74) (Transfer.Prog.rep_read _ _ _ _ _ q75 _ q86) :); have q90 := (fun (q89 : ShelfModel.Sample) => q0 _ _ (q28 (q34.run (q54.run q89))) _ (q55 q89) :); (Transfer.doneBase q54.stage _
        (Transfer.finish _ _ q88 q90) :) :); (Transfer.dischargeProof _ _ _ (id (@hpOrth.inside _ _ _ S _ _ h x)) _ q53 q92 :) :); (Transfer.discharge _ _ (HP S A) _ _ q33 q94 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q27.stage (Type 1) Type) q95 :) :); (Transfer.dischargeProof _ _ _ h _ q26 q97 :) :); (Transfer.discharge _ _ (HP A C) _ _ q17 q98 :) :); (Transfer.discharge _ _ (HP A B) _ _ q11 q99 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q100 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q102 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q104 :)
      exact Transfer.doneClose _ _ q106); clear S A B C x y z h; intro A B C y z h S x capture)
  refine Port.ext (fun _ => rfl) ?_
  intro s p
  simp [Port.sub_put,Port.pair_put]

lemma both_inside (i : u.Index) : ∃ p, W.both i = hpSub W.port p := by
  refine ⟨hpPair (hpSub hpFst (Pool.port _ _ _ i)) hpSnd (hpFst_orth_snd.sub_left _), ?_⟩
  simp only [hpSub_pair, ← hpSub_assoc]
  rfl

lemma testO_onPort : OnPort W.port (W.testO J l i β) := by
  obtain ⟨p, hp⟩ := W.both_inside (some i)
  rw [testO, hp, Op.inflate_subport]
  exact ⟨_, rfl⟩

end O

end Jets.Workshop
end OAI.NumberTheory.ShaFiniteness
