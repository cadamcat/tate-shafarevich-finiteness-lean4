-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.ShaFiniteness.Op.Rat
public import OAI.NumberTheory.ShaFiniteness.FS.RankOp
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.More

/-!
# Spectator rank formula on invariant cuts

If an action satisfies the spectator-matrix rank formula, this remains true
on invariant cuts. For binary diagonal masks this follows by equidecomposition,
and then in general by selecting minors. Used in passing to bins in reconstruction
(`ops`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.RankCircuits NSA

namespace Op
section Matrix
open Matrix Classical
variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]


private theorem mask_cols (A : Matrix I I K) :
    ∃ f : I → Prop, let M : Matrix I I K := diagonal (fun i => if f i then 1 else 0)
    M.rank = A.rank ∧ (A * M).rank = A.rank := by
  obtain ⟨κ, c, hci, hcsp, hcli⟩ := exists_linearIndependent' K A.col
  let := Fintype.ofInjective c hci
  refine ⟨(· ∈ Set.range c), ?_, ?_⟩
  · rw [A.rank_eq_finrank_span_cols, ← hcsp, finrank_span_eq_card hcli, rank_diagonal]
    simp
    exact Fintype.card_congr (Equiv.ofInjective c hci).symm
  · apply le_antisymm (rank_mul_le_left ..)
    rw [A.rank_eq_finrank_span_cols, ← hcsp, rank_eq_finrank_span_cols]
    apply Submodule.finrank_mono
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    refine ⟨c i, ?_⟩
    funext j
    simp [Matrix.col]
    rfl

private theorem mask_rows (A : Matrix I I K) :
    ∃ f : I → Prop, let M : Matrix I I K := diagonal (fun i => if f i then 1 else 0)
    M.rank = A.rank ∧ (M * A).rank = A.rank := by
  obtain ⟨f, hm, hr⟩ := mask_cols Aᵀ
  rw [rank_transpose] at hm hr
  refine ⟨f, hm, ?_⟩
  rw [← rank_transpose, transpose_mul, diagonal_transpose, hr]

end Matrix


variable {S : NSA.Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]

theorem exists_mul_mask (A : Op S K G) :
    ∃ f : IPred S, (mask f : Op S K G).rank = A.rank ∧ (A * mask f).rank = A.rank := by
  suffices ∃ f : IPred S,
      (mask f : Op S K G).rawRank = A.rawRank ∧ (A * mask f).rawRank = A.rawRank by
    obtain ⟨f,h₁,h₂⟩ := this
    exact ⟨f, by unfold rank; rw [h₁], by unfold rank; rw [h₂]⟩
  (suffices q0 : ∀ {x8 : Type}, ∀ (capture : Fintype x8), ∀ (x10 : DecidableEq x8), ∀ (x11 : Matrix x8 x8 (MonoidAlgebra K G)), @Exists (x8 → Prop) (fun (f : x8 → Prop) => @And (@Eq ℕ (@Matrix.rank x8 x8 K _ _ (@Matrix.map x8 x8
     (MonoidAlgebra K G) K (@Matrix.diagonal x8 (MonoidAlgebra K G) _ _ (fun (i : x8) => @ite (MonoidAlgebra K G) (f i) (Classical.propDecidable (f i)) 1 0)) (fun a => DFunLike.coe a.coeff 1))) (Matrix.rank (Matrix.map x11 fun a =>
     DFunLike.coe a.coeff 1))) (@Eq ℕ (@Matrix.rank x8 x8 K _ _ (@Matrix.map x8 x8 (MonoidAlgebra K G) K (@HMul.hMul (Matrix x8 x8 (MonoidAlgebra K G)) (Matrix x8 x8 (MonoidAlgebra K G)) (Matrix x8 x8 (MonoidAlgebra K G))
     (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x8 x8 x8 (MonoidAlgebra K G) _ (@Distrib.toMul (MonoidAlgebra K G) (@instDistribOfSemiring (MonoidAlgebra K G) (@Ring.toSemiring (MonoidAlgebra K G) _))) (@Semiring.toAddCommMonoid
     (MonoidAlgebra K G) (@Ring.toSemiring (MonoidAlgebra K G) _))) x11 (@Matrix.diagonal x8 (MonoidAlgebra K G) _ _ (fun (i : x8) => @ite (MonoidAlgebra K G) (f i) (Classical.propDecidable (f i)) 1 0))) (fun a => DFunLike.coe a.coeff 1)))
     (Matrix.rank (Matrix.map x11 fun a => DFunLike.coe a.coeff 1)))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3
      let q4 := GermKit.U.standard Type
      let q39 := HMatrix S S (MonoidAlgebra K G)
      have q57 := fun (q1 : ShelfModel.Stage) => have q55 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q53 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Fintype (q2 (q5.run i))) (q7 : Rep q5.stage
        (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q5.run i))) idxFin q6) => have q51 := (fun (q8 : Reidx q5.stage) (q9 : (i : ShelfModel.Sample) → DecidableEq (q2 (q5.run (q8.run i)))) (q10 : Rep q8.stage
        (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q5.run (q8.run i)))) idxDec q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q8.run i)))
        (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q5) q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q8.run i))) q11 (Rep.reidx (Rep.reidx q3 q5) q8) :);
        have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q12 :); have q50 := (fun (q14 : Reidx q8.stage) (q15 : (i : ShelfModel.Sample) → Matrix (q2 (q5.run (q8.run (q14.run i)))) (q2 (q5.run
        (q8.run (q14.run i)))) (MonoidAlgebra K G)) (q16 : Rep q14.stage A q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q8.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage)
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q17 (@Transfer.tr_std q14.stage Type Prop) :);
        have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :); have q44 := (fun (q20 : Obj.El (IPred S)) (q21 : Reidx q14.stage) (q22 : (i : ShelfModel.Sample) → q2 (q5.run (q8.run (q14.run (q21.run i)))) → Prop)
        (q23 : Rep q21.stage q20 q22) => have q24 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q14) q21 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q8.run (q14.run (q21.run i)))))
        (@Transfer.Prog.models_empty q21.stage) q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj S) _ idxFin _ (fun i => q6 (q8.run (q14.run (q21.run i)))) q25 (Rep.reidx (Rep.reidx
        (Rep.reidx q7 q8) q14) q21) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ (fun i => q9 (q14.run (q21.run i))) q25 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q9 q10 q14) q21) :);
        have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred S) _ q20 _ q22 q27 q23 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@mask._proof_1 S K G qi1 qi2 qi3 q20) _ q28 :);
        have q30 := (@Transfer.Prog.models_push q21.stage ((ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (opObj S K G) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Fintype ρ.2)
        (FintObj S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) idxFin) (mask q20) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q8.run (q14.run (q21.run i))))⟩, q6 (q8.run (q14.run (q21.run i)))⟩) (fun
        (i : ShelfModel.Sample) => @Matrix.diagonal (q2 (q5.run (q8.run (q14.run (q21.run i))))) (MonoidAlgebra K G) _ _ (fun (x39 : q2 (q5.run (q8.run (q14.run (q21.run i))))) => @ite (MonoidAlgebra K G) (q22 i x39)
        (Classical.propDecidable (q22 i x39)) 1 0)) q26 q29 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@rawRank._proof_1 S K G qi1 qi2 qi3 (mask q20)) _ q30 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _
        (@rawRank._proof_1 S K G qi1 qi2 qi3 A) _ (@Transfer.Prog.models_push _ _ _ _ _ A _ _ q26 (@Rep.reidx _ _ _ A q15 q16 q21)) :); have q33 := (Transfer.tr_eq _ _ (rawRank (K := K) (G := G) (mask q20)) (rawRank A) _ _ q31 q32 :);
        have q34 := (@rawRank._proof_1 S K G qi1 qi2 qi3 (A * mask q20) :); have q35 := (@HMatrix.mul._proof_1 S S S (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring qi3 A (mask q20) :); have q36 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ S _ (fun i => q2 (q5.run (q8.run (q14.run (q21.run i))))) q25 q24 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q8.run (q14.run (q21.run i))))) q36 q24 :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj S) _ idxFin _ (fun i => q6 (q8.run (q14.run (q21.run i)))) q37 (Rep.reidx (Rep.reidx (Rep.reidx q7 q8) q14) q21) :); have q40 := (Transfer.Prog.models_push _
        (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) q39 _ A _ (fun i => q15 (q21.run i)) q38 (Rep.reidx q16 q21) :); have q41 := (@Transfer.Prog.models_push q21.stage
        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) q39 (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) q39 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2)
        (FintObj S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty S) S) S) idxFin) A) (mask q20) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q8.run (q14.run (q21.run i))))⟩, q2 (q5.run (q8.run (q14.run (q21.run i))))⟩, q2 (q5.run (q8.run (q14.run (q21.run i))))⟩, q6 (q8.run
        (q14.run (q21.run i)))⟩, q15 (q21.run i)⟩) (fun (i : ShelfModel.Sample) => @Matrix.diagonal (q2 (q5.run (q8.run (q14.run (q21.run i))))) (MonoidAlgebra K G) _ _ (fun (x39 : q2 (q5.run (q8.run (q14.run (q21.run i))))) => @ite
        (MonoidAlgebra K G) (q22 i x39) (Classical.propDecidable (q22 i x39)) 1 0)) q40 q29 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (opObj S K G) _ (A * mask q20) _ (fun
        (i : ShelfModel.Sample) => @HMul.hMul (Matrix (q2 (q5.run (q8.run (q14.run (q21.run i))))) (q2 (q5.run (q8.run (q14.run (q21.run i))))) (MonoidAlgebra K G)) (Matrix (q2 (q5.run (q8.run (q14.run (q21.run i))))) (q2 (q5.run (q8.run
        (q14.run (q21.run i))))) (MonoidAlgebra K G)) (Matrix (q2 (q5.run (q8.run (q14.run (q21.run i))))) (q2 (q5.run (q8.run (q14.run (q21.run i))))) (MonoidAlgebra K G)) _ (q15 (q21.run i)) (@Matrix.diagonal (q2 (q5.run (q8.run (q14.run
        (q21.run i))))) (MonoidAlgebra K G) _ _ (fun (x51 : q2 (q5.run (q8.run (q14.run (q21.run i))))) => @ite (MonoidAlgebra K G) (q22 i x51) (Classical.propDecidable (q22 i x51)) 1 0))) q26
        (Transfer.Prog.rep_read _ _ _ _ _ q35 _ q41) :); have q43 := (Transfer.tr_eq _ _ (rawRank (A * mask q20)) (rawRank A) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q34 _ q42) q32 :); (Transfer.tr_and _ _ _ _ q33 q43 :) :);
        have q45 := (@Transfer.tr_ex q14.stage (IPred S) (fun i => q2 (q5.run (q8.run (q14.run i))) → Prop) (fun (f : Obj.El (IPred S)) => rawRank (K := K) (G := G) (mask f) = rawRank A ∧ rawRank (A * mask f) = rawRank A) (fun
        (i : ShelfModel.Sample) => fun (f : q2 (q5.run (q8.run (q14.run i))) → Prop) => @And (@Eq ℕ (@Matrix.rank (q2 (q5.run (q8.run (q14.run i)))) (q2 (q5.run (q8.run (q14.run i)))) K _ _ (@Matrix.map (q2 (q5.run (q8.run (q14.run i))))
        (q2 (q5.run (q8.run (q14.run i)))) (MonoidAlgebra K G) K (@Matrix.diagonal (q2 (q5.run (q8.run (q14.run i)))) (MonoidAlgebra K G) _ _ (fun (x32 : q2 (q5.run (q8.run (q14.run i)))) => @ite (MonoidAlgebra K G) (f x32)
        (Classical.propDecidable (f x32)) 1 0)) (fun a => DFunLike.coe a.coeff 1))) (Matrix.rank (Matrix.map (q15 i) fun a => DFunLike.coe a.coeff 1))) (@Eq ℕ (@Matrix.rank (q2 (q5.run (q8.run (q14.run i)))) (q2 (q5.run (q8.run
        (q14.run i)))) K _ _ (@Matrix.map (q2 (q5.run (q8.run (q14.run i)))) (q2 (q5.run (q8.run (q14.run i)))) (MonoidAlgebra K G) K (@HMul.hMul (Matrix (q2 (q5.run (q8.run (q14.run i)))) (q2 (q5.run (q8.run (q14.run i))))
        (MonoidAlgebra K G)) (Matrix (q2 (q5.run (q8.run (q14.run i)))) (q2 (q5.run (q8.run (q14.run i)))) (MonoidAlgebra K G)) (Matrix (q2 (q5.run (q8.run (q14.run i)))) (q2 (q5.run (q8.run (q14.run i)))) (MonoidAlgebra K G)) _ (q15 i)
        (@Matrix.diagonal (q2 (q5.run (q8.run (q14.run i)))) (MonoidAlgebra K G) _ _ (fun (x32 : q2 (q5.run (q8.run (q14.run i)))) => @ite (MonoidAlgebra K G) (f x32) (Classical.propDecidable (f x32)) 1 0))) (fun a =>
        DFunLike.coe a.coeff 1))) (Matrix.rank (Matrix.map (q15 i) fun a => DFunLike.coe a.coeff 1)))) q19 q44 :); have q48 := (fun (q46 : ShelfModel.Sample) => @q0 (q2 (q5.run (q8.run (q14.run q46)))) (q6 (q8.run (q14.run q46))) (q9
        (q14.run q46)) (q15 q46) :); (Transfer.doneBase q14.stage _ (Transfer.finish _ _ q45 q48) :) :); (Transfer.discharge _ _ (opObj S K G) _ _ q13 q50 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ S q2 q3 q5))) q51 :) :); (Transfer.discharge _ _ (FintObj S) _ _
        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q55 :)
      exact Transfer.doneClose _ _ q57); rename_i qc0; clear S qc0 exists_mul_mask A; intro S capture capture A)
  classical
  obtain ⟨f,h₁,h₂⟩ := mask_cols (A.map (fun a => a.coeff 1))
  refine ⟨f, ?_, ?_⟩
  · rw [← h₁]
    congr 1
    ext i j
    simp [Matrix.diagonal_apply]
    split_ifs <;> simp [MonoidAlgebra.one_def]
  · refine Eq.trans ?_ h₂
    congr 1
    ext i j
    simp
    split_ifs <;> simp

theorem exists_mask_mul (A : Op S K G) :
    ∃ f : IPred S, (mask f : Op S K G).rank = A.rank ∧ (mask f * A).rank = A.rank := by
  suffices ∃ f : IPred S,
      (mask f : Op S K G).rawRank = A.rawRank ∧ (mask f * A).rawRank = A.rawRank by
    obtain ⟨f,h₁,h₂⟩ := this
    exact ⟨f, by unfold rank; rw [h₁], by unfold rank; rw [h₂]⟩
  (suffices q0 : ∀ {x8 : Type}, ∀ (capture : Fintype x8), ∀ (x10 : DecidableEq x8), ∀ (x11 : Matrix x8 x8 (MonoidAlgebra K G)), @Exists (x8 → Prop) (fun (f : x8 → Prop) => @And (@Eq ℕ (@Matrix.rank x8 x8 K _ _ (@Matrix.map x8 x8
     (MonoidAlgebra K G) K (@Matrix.diagonal x8 (MonoidAlgebra K G) _ _ (fun (i : x8) => @ite (MonoidAlgebra K G) (f i) (Classical.propDecidable (f i)) 1 0)) (fun a => DFunLike.coe a.coeff 1))) (Matrix.rank (Matrix.map x11 fun a =>
     DFunLike.coe a.coeff 1))) (@Eq ℕ (@Matrix.rank x8 x8 K _ _ (@Matrix.map x8 x8 (MonoidAlgebra K G) K (@HMul.hMul (Matrix x8 x8 (MonoidAlgebra K G)) (Matrix x8 x8 (MonoidAlgebra K G)) (Matrix x8 x8 (MonoidAlgebra K G))
     (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x8 x8 x8 (MonoidAlgebra K G) _ (@Distrib.toMul (MonoidAlgebra K G) (@instDistribOfSemiring (MonoidAlgebra K G) (@Ring.toSemiring (MonoidAlgebra K G) _))) (@Semiring.toAddCommMonoid
     (MonoidAlgebra K G) (@Ring.toSemiring (MonoidAlgebra K G) _))) (@Matrix.diagonal x8 (MonoidAlgebra K G) _ _ (fun (i : x8) => @ite (MonoidAlgebra K G) (f i) (Classical.propDecidable (f i)) 1 0)) x11) (fun a => DFunLike.coe a.coeff 1)))
     (Matrix.rank (Matrix.map x11 fun a => DFunLike.coe a.coeff 1)))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3
      let q4 := GermKit.U.standard Type
      have q56 := fun (q1 : ShelfModel.Stage) => have q54 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q52 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Fintype (q2 (q5.run i))) (q7 : Rep q5.stage
        (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q5.run i))) idxFin q6) => have q50 := (fun (q8 : Reidx q5.stage) (q9 : (i : ShelfModel.Sample) → DecidableEq (q2 (q5.run (q8.run i)))) (q10 : Rep q8.stage
        (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q5.run (q8.run i)))) idxDec q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q8.run i)))
        (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q5) q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q8.run i))) q11 (Rep.reidx (Rep.reidx q3 q5) q8) :);
        have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q12 :); have q49 := (fun (q14 : Reidx q8.stage) (q15 : (i : ShelfModel.Sample) → Matrix (q2 (q5.run (q8.run (q14.run i)))) (q2 (q5.run
        (q8.run (q14.run i)))) (MonoidAlgebra K G)) (q16 : Rep q14.stage A q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q8.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage)
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q17 (@Transfer.tr_std q14.stage Type Prop) :);
        have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :); have q43 := (fun (q20 : Obj.El (IPred S)) (q21 : Reidx q14.stage) (q22 : (i : ShelfModel.Sample) → q2 (q5.run (q8.run (q14.run (q21.run i)))) → Prop)
        (q23 : Rep q21.stage q20 q22) => have q24 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q14) q21 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q8.run (q14.run (q21.run i)))))
        (@Transfer.Prog.models_empty q21.stage) q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj S) _ idxFin _ (fun i => q6 (q8.run (q14.run (q21.run i)))) q25 (Rep.reidx (Rep.reidx
        (Rep.reidx q7 q8) q14) q21) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ (fun i => q9 (q14.run (q21.run i))) q25 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q9 q10 q14) q21) :);
        have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred S) _ q20 _ q22 q27 q23 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@mask._proof_1 S K G qi1 qi2 qi3 q20) _ q28 :);
        have q30 := (@Transfer.Prog.models_push q21.stage ((ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (opObj S K G) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Fintype ρ.2)
        (FintObj S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) idxFin) (mask q20) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q8.run (q14.run (q21.run i))))⟩, q6 (q8.run (q14.run (q21.run i)))⟩) (fun
        (i : ShelfModel.Sample) => @Matrix.diagonal (q2 (q5.run (q8.run (q14.run (q21.run i))))) (MonoidAlgebra K G) _ _ (fun (x39 : q2 (q5.run (q8.run (q14.run (q21.run i))))) => @ite (MonoidAlgebra K G) (q22 i x39)
        (Classical.propDecidable (q22 i x39)) 1 0)) q26 q29 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@rawRank._proof_1 S K G qi1 qi2 qi3 (mask q20)) _ q30 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _
        (@rawRank._proof_1 S K G qi1 qi2 qi3 A) _ (@Transfer.Prog.models_push _ _ _ _ _ A _ _ q26 (@Rep.reidx _ _ _ A q15 q16 q21)) :); have q33 := (Transfer.tr_eq _ _ (rawRank (K := K) (G := G) (mask q20)) (rawRank A) _ _ q31 q32 :);
        have q34 := (@rawRank._proof_1 S K G qi1 qi2 qi3 (mask q20 * A) :); have q35 := (@HMatrix.mul._proof_1 S S S (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring qi3 (mask q20) A :); have q36 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ S _ (fun i => q2 (q5.run (q8.run (q14.run (q21.run i))))) q25 q24 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q8.run (q14.run (q21.run i))))) q36 q24 :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj S) _ idxFin _ (fun i => q6 (q8.run (q14.run (q21.run i)))) q37 (Rep.reidx (Rep.reidx (Rep.reidx q7 q8) q14) q21) :);
        have q39 := (@Transfer.Prog.models_push q21.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (HMatrix S S (MonoidAlgebra K G)) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) S) S) idxFin) (mask q20) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q8.run (q14.run (q21.run i))))⟩, q2 (q5.run (q8.run (q14.run (q21.run i))))⟩, q2 (q5.run (q8.run
        (q14.run (q21.run i))))⟩, q6 (q8.run (q14.run (q21.run i)))⟩) (fun (i : ShelfModel.Sample) => @Matrix.diagonal (q2 (q5.run (q8.run (q14.run (q21.run i))))) (MonoidAlgebra K G) _ _ (fun (x39 : q2 (q5.run (q8.run (q14.run
        (q21.run i))))) => @ite (MonoidAlgebra K G) (q22 i x39) (Classical.propDecidable (q22 i x39)) 1 0)) q38 q29 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (HMatrix S S
        (MonoidAlgebra K G)) _ A _ (fun i => q15 (q21.run i)) q39 (@Rep.reidx _ _ _ A q15 q16 q21) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (opObj S K G) _ (mask q20 * A) _ (fun
        (i : ShelfModel.Sample) => @HMul.hMul (Matrix (q2 (q5.run (q8.run (q14.run (q21.run i))))) (q2 (q5.run (q8.run (q14.run (q21.run i))))) (MonoidAlgebra K G)) (Matrix (q2 (q5.run (q8.run (q14.run (q21.run i))))) (q2 (q5.run (q8.run
        (q14.run (q21.run i))))) (MonoidAlgebra K G)) (Matrix (q2 (q5.run (q8.run (q14.run (q21.run i))))) (q2 (q5.run (q8.run (q14.run (q21.run i))))) (MonoidAlgebra K G)) _ (@Matrix.diagonal (q2 (q5.run (q8.run (q14.run (q21.run i)))))
        (MonoidAlgebra K G) _ _ (fun (x50 : q2 (q5.run (q8.run (q14.run (q21.run i))))) => @ite (MonoidAlgebra K G) (q22 i x50) (Classical.propDecidable (q22 i x50)) 1 0)) (q15 (q21.run i))) q26
        (Transfer.Prog.rep_read _ _ _ _ _ q35 _ q40) :); have q42 := (Transfer.tr_eq _ _ (rawRank (mask q20 * A)) (rawRank A) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q34 _ q41) q32 :); (Transfer.tr_and _ _ _ _ q33 q42 :) :);
        have q44 := (@Transfer.tr_ex q14.stage (IPred S) (fun i => q2 (q5.run (q8.run (q14.run i))) → Prop) (fun (f : Obj.El (IPred S)) => rawRank (K := K) (G := G) (mask f) = rawRank A ∧ rawRank (mask f * A) = rawRank A) (fun
        (i : ShelfModel.Sample) => fun (f : q2 (q5.run (q8.run (q14.run i))) → Prop) => @And (@Eq ℕ (@Matrix.rank (q2 (q5.run (q8.run (q14.run i)))) (q2 (q5.run (q8.run (q14.run i)))) K _ _ (@Matrix.map (q2 (q5.run (q8.run (q14.run i))))
        (q2 (q5.run (q8.run (q14.run i)))) (MonoidAlgebra K G) K (@Matrix.diagonal (q2 (q5.run (q8.run (q14.run i)))) (MonoidAlgebra K G) _ _ (fun (x31 : q2 (q5.run (q8.run (q14.run i)))) => @ite (MonoidAlgebra K G) (f x31)
        (Classical.propDecidable (f x31)) 1 0)) (fun a => DFunLike.coe a.coeff 1))) (Matrix.rank (Matrix.map (q15 i) fun a => DFunLike.coe a.coeff 1))) (@Eq ℕ (@Matrix.rank (q2 (q5.run (q8.run (q14.run i)))) (q2 (q5.run (q8.run
        (q14.run i)))) K _ _ (@Matrix.map (q2 (q5.run (q8.run (q14.run i)))) (q2 (q5.run (q8.run (q14.run i)))) (MonoidAlgebra K G) K (@HMul.hMul (Matrix (q2 (q5.run (q8.run (q14.run i)))) (q2 (q5.run (q8.run (q14.run i))))
        (MonoidAlgebra K G)) (Matrix (q2 (q5.run (q8.run (q14.run i)))) (q2 (q5.run (q8.run (q14.run i)))) (MonoidAlgebra K G)) (Matrix (q2 (q5.run (q8.run (q14.run i)))) (q2 (q5.run (q8.run (q14.run i)))) (MonoidAlgebra K G)) _
        (@Matrix.diagonal (q2 (q5.run (q8.run (q14.run i)))) (MonoidAlgebra K G) _ _ (fun (x31 : q2 (q5.run (q8.run (q14.run i)))) => @ite (MonoidAlgebra K G) (f x31) (Classical.propDecidable (f x31)) 1 0)) (q15 i)) (fun a =>
        DFunLike.coe a.coeff 1))) (Matrix.rank (Matrix.map (q15 i) fun a => DFunLike.coe a.coeff 1)))) q19 q43 :); have q47 := (fun (q45 : ShelfModel.Sample) => @q0 (q2 (q5.run (q8.run (q14.run q45)))) (q6 (q8.run (q14.run q45))) (q9
        (q14.run q45)) (q15 q45) :); (Transfer.doneBase q14.stage _ (Transfer.finish _ _ q44 q47) :) :); (Transfer.discharge _ _ (opObj S K G) _ _ q13 q49 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ S q2 q3 q5))) q50 :) :); (Transfer.discharge _ _ (FintObj S) _ _
        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q54 :)
      exact Transfer.doneClose _ _ q56); rename_i qc0; clear S qc0 exists_mask_mul A; intro S capture capture A)
  classical
  obtain ⟨f,h₁,h₂⟩ := mask_rows (A.map (fun a => a.coeff 1))
  refine ⟨f, ?_, ?_⟩
  · rw [← h₁]
    congr 1
    ext i j
    simp [Matrix.diagonal_apply]
    split_ifs <;> simp [MonoidAlgebra.one_def]
  · refine Eq.trans ?_ h₂
    congr 1
    ext i j
    simp
    split_ifs <;> simp



private theorem disj_perm {I : Type} [Finite I] (f : I → Prop)
    (h : Nonempty ({i // f i} ↪ {i // ¬ f i})) :
    ∃ e : Equiv.Perm I, ∀ i, f i → ¬ f (e i) := by
  obtain ⟨u⟩ := h
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair Subtype.val (Subtype.val ∘ u)
    Subtype.val_injective (Subtype.val_injective.comp u.injective)
  exact ⟨e, fun i hi ↦ show ¬ f (e (Subtype.val ⟨i,hi⟩)) by
    rw [he]
    exact (u ⟨i,hi⟩).2⟩

private theorem disj_perm' {I : Type} [Fintype I] (f : I → Prop) :
    ∃ (f' : I → Prop) (e : Equiv.Perm I),
      (f' = f ∨ f' = (¬ f ·)) ∧ ∀ i, f' i → ¬ f' (e i) := by
  classical
  rcases le_total (Fintype.card {i // f i}) (Fintype.card {i // ¬ f i}) with h|h
  · obtain ⟨e,he⟩ := disj_perm f (Function.Embedding.nonempty_of_card_le h)
    exact ⟨_, e, .inl rfl, he⟩
  · obtain ⟨e,he⟩ := disj_perm (¬ f ·)
      (Function.Embedding.nonempty_of_card_le (by simpa using h))
    exact ⟨_, e, .inr rfl, he⟩


set_option maxHeartbeats 4000000 in
theorem mask_double (f : IPred S) :
    ∃ f' g r, (f' = f ∨ f' = ((Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → Prop)) (fun ρ => (delta% (delta% ρ.1).2) → Prop) (fun ρ i => ¬(delta% ρ.2) i) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
      (delta% ρ.2) → Prop) (IPred S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) f) (IPred S) (by
                                  (set_option backward.isDefEq.respectTransparency false in
                                   have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
                                     (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q4 (@Transfer.tr_std q1 Type Prop) :);
                                     have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q15 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → Prop) (q9 : Rep q7.stage f q8) =>
                                     have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :);
                                     have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q10 (@Transfer.tr_std q7.stage Type Prop) :); have q12 := (Transfer.Prog.rep_readType _
                                     (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred S) _ f _ q8 q10 q9 :); have q14 := (@Transfer.Prog.fits q7.stage
                                     ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (fun ρ i => ¬ρ.2 i) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred S)
                                     (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) f) (IPred S) (fun i => ⟨⟨PUnit.unit, q2 (q7.run i)⟩, q8 i⟩) q13 q12 :);
                                     (Transfer.doneBase q7.stage _ q14 :) :); (Transfer.discharge _ _ (IPred S) _ _ q6 q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q16 :)
                                   exact Transfer.doneClose _ _ q18))) : IPred S)) ∧
      mask r = mask f' + (mask g : Op S K G) ∧
      mask f' * (mask g : Op S K G) = 0 ∧
      ∃ P Q : Op S K G, P.Pure ∧ P.Binary ∧ Q.Pure ∧ Q.Binary ∧
        mask g = P * mask f' * Q ∧ mask f' = Q * mask g * P := by
  (suffices q0 : ∀ {x8 : Type}, ∀ (x9 : x8 → Prop), ∀ (capture : DecidableEq x8), ∀ (x11 : Fintype x8), @Exists (x8 → Prop) (fun (f' : x8 → Prop) => @Exists (x8 → Prop) (fun (g : x8 → Prop) => @Exists (x8 → Prop) (fun (r : x8 → Prop) =>
     @And (f' = x9 ∨ f' = fun i => ¬x9 i) (@And (@Eq (Matrix x8 x8 (MonoidAlgebra K G)) (@Matrix.diagonal x8 (MonoidAlgebra K G) _ _ (fun (i : x8) => @ite (MonoidAlgebra K G) (r i) (Classical.propDecidable (r i)) 1 0)) (@HAdd.hAdd
     (Matrix x8 x8 (MonoidAlgebra K G)) (Matrix x8 x8 (MonoidAlgebra K G)) (Matrix x8 x8 (MonoidAlgebra K G)) (@instHAdd (Matrix x8 x8 (MonoidAlgebra K G)) (@Matrix.add x8 x8 (MonoidAlgebra K G) (@AddCommMagma.toAdd (MonoidAlgebra K G)
     (@AddCommSemigroup.toAddCommMagma (MonoidAlgebra K G) (@AddCommMonoid.toAddCommSemigroup (MonoidAlgebra K G) MonoidAlgebra.ring.toAddCommMonoid))))) (@Matrix.diagonal x8 (MonoidAlgebra K G) _ _ (fun (i : x8) => @ite (MonoidAlgebra K G)
     (f' i) (Classical.propDecidable (f' i)) 1 0)) (@Matrix.diagonal x8 (MonoidAlgebra K G) _ _ (fun (i : x8) => @ite (MonoidAlgebra K G) (g i) (Classical.propDecidable (g i)) 1 0)))) (@And (@Eq (Matrix x8 x8 (MonoidAlgebra K G))
     (@HMul.hMul (Matrix x8 x8 (MonoidAlgebra K G)) (Matrix x8 x8 (MonoidAlgebra K G)) (Matrix x8 x8 (MonoidAlgebra K G)) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x8 x8 x8 (MonoidAlgebra K G) _ (@Distrib.toMul (MonoidAlgebra K G)
     (@instDistribOfSemiring (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring)) MonoidAlgebra.ring.toAddCommMonoid) (@Matrix.diagonal x8 (MonoidAlgebra K G) _ _ (fun (i : x8) => @ite (MonoidAlgebra K G) (f' i) (Classical.propDecidable
     (f' i)) 1 0)) (@Matrix.diagonal x8 (MonoidAlgebra K G) _ _ (fun (i : x8) => @ite (MonoidAlgebra K G) (g i) (Classical.propDecidable (g i)) 1 0))) (@OfNat.ofNat (Matrix x8 x8 (MonoidAlgebra K G)) (nat_lit 0) (@Zero.toOfNat0
     (Matrix x8 x8 (MonoidAlgebra K G)) (@Matrix.zero x8 x8 (MonoidAlgebra K G) (@AddZero.toZero (MonoidAlgebra K G) (@AddZeroClass.toAddZero (MonoidAlgebra K G) (@AddMonoid.toAddZeroClass
     (MonoidAlgebra K G) MonoidAlgebra.ring.toAddMonoid))))))) (@Exists (Matrix x8 x8 (MonoidAlgebra K G)) (fun (P : Matrix x8 x8 (MonoidAlgebra K G)) => @Exists (Matrix x8 x8 (MonoidAlgebra K G)) (fun (Q : Matrix x8 x8
     (MonoidAlgebra K G)) => @And (∀ (i : x8), ∀ (j : x8), ∀ (x19 : G), (DFunLike.coe (P i j).coeff x19 ≠ 0) → @Membership.mem G (Set G) _ ({1}) x19) (@And (∀ (i j : x8) (g : G), DFunLike.coe (P i j).coeff g = 0 ∨ DFunLike.coe
     (P i j).coeff g = 1) (@And (∀ (i : x8), ∀ (j : x8), ∀ (x19 : G), (DFunLike.coe (Q i j).coeff x19 ≠ 0) → @Membership.mem G (Set G) _ ({1}) x19) (@And (∀ (i j : x8) (g : G), DFunLike.coe (Q i j).coeff g = 0 ∨ DFunLike.coe
     (Q i j).coeff g = 1) (@And (@Eq (Matrix x8 x8 (MonoidAlgebra K G)) (@Matrix.diagonal x8 (MonoidAlgebra K G) _ _ (fun (i : x8) => @ite (MonoidAlgebra K G) (g i) (Classical.propDecidable (g i)) 1 0)) (@HMul.hMul (Matrix x8 x8
     (MonoidAlgebra K G)) (Matrix x8 x8 (MonoidAlgebra K G)) (Matrix x8 x8 (MonoidAlgebra K G)) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x8 x8 x8 (MonoidAlgebra K G) _ (@Distrib.toMul (MonoidAlgebra K G) (@instDistribOfSemiring
     (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring)) MonoidAlgebra.ring.toAddCommMonoid) (@HMul.hMul (Matrix x8 x8 (MonoidAlgebra K G)) (Matrix x8 x8 (MonoidAlgebra K G)) (Matrix x8 x8 (MonoidAlgebra K G))
     (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x8 x8 x8 (MonoidAlgebra K G) _ (@Distrib.toMul (MonoidAlgebra K G) (@instDistribOfSemiring (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring)) MonoidAlgebra.ring.toAddCommMonoid) P
     (@Matrix.diagonal x8 (MonoidAlgebra K G) _ _ (fun (i : x8) => @ite (MonoidAlgebra K G) (f' i) (Classical.propDecidable (f' i)) 1 0))) Q)) (@Eq (Matrix x8 x8 (MonoidAlgebra K G)) (@Matrix.diagonal x8 (MonoidAlgebra K G) _ _ (fun
     (i : x8) => @ite (MonoidAlgebra K G) (f' i) (Classical.propDecidable (f' i)) 1 0)) (@HMul.hMul (Matrix x8 x8 (MonoidAlgebra K G)) (Matrix x8 x8 (MonoidAlgebra K G)) (Matrix x8 x8 (MonoidAlgebra K G))
     (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x8 x8 x8 (MonoidAlgebra K G) _ (@Distrib.toMul (MonoidAlgebra K G) (@instDistribOfSemiring (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring)) MonoidAlgebra.ring.toAddCommMonoid)
     (@HMul.hMul (Matrix x8 x8 (MonoidAlgebra K G)) (Matrix x8 x8 (MonoidAlgebra K G)) (Matrix x8 x8 (MonoidAlgebra K G)) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x8 x8 x8 (MonoidAlgebra K G) _ (@Distrib.toMul (MonoidAlgebra K G)
     (@instDistribOfSemiring (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring)) MonoidAlgebra.ring.toAddCommMonoid) Q (@Matrix.diagonal x8 (MonoidAlgebra K G) _ _ (fun (i : x8) => @ite (MonoidAlgebra K G) (g i) (Classical.propDecidable
     (g i)) 1 0))) P)))))))))))))) from (by
      rename_i qi1 qi2 qi3
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      have q60 := fun (q43 : ShelfModel.Stage) => have q58 := (fun (q44 : ShelfModel.Sample → Type) (q45 : Rep q43 S q44) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q44 (@Transfer.Prog.models_empty q43) q45 :);
        have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q46 (@Transfer.tr_std q43 Type Prop) :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q47 :); have q57 := (fun
        (q49 : Reidx q43) (q50 : (i : ShelfModel.Sample) → q44 (q49.run i) → Prop) (q51 : Rep q49.stage f q50) => have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q44 (q49.run i))
        (@Transfer.Prog.models_empty q49.stage) (Rep.reidx q45 q49) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q52 (@Transfer.tr_std q49.stage Type Prop) :);
        have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred S) _ f _ q50 q52 q51 :); have q56 := (@Transfer.Prog.fits q49.stage
        ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (fun ρ i => ¬ρ.2 i) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred S) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty S) f) (IPred S) (fun i => ⟨⟨PUnit.unit, q44 (q49.run i)⟩, q50 i⟩) q55 q54 :); (Transfer.doneBase q49.stage _ q56 :) :); (Transfer.discharge _ _ (IPred S) _ _ q48 q57 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q43 (Type 1) Type) q58 :)
      let q71 := HMatrix S S (MonoidAlgebra K G)
      have q83 := @HMatrix.instZeroEl._proof_1 S S (MonoidAlgebra K G) MonoidAlgebra.ring.toAddZeroClass.toZero
      let q84 := opObj S K G
      have q187 := Transfer.doneClose _ _ q60
      have q203 := fun (q1 : ShelfModel.Stage) => have q201 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q5 (@Transfer.tr_std q1 Type Prop) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q200 := (fun
        (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → Prop) (q10 : Rep q8.stage f q9) => have q198 := (fun (q11 : Reidx q8.stage) (q12 : (i : ShelfModel.Sample) → DecidableEq (q2 (q8.run (q11.run i)))) (q13 : Rep q11.stage
        (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q8.run (q11.run i)))) idxDec q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q11.run i)))
        (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q8) q11) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Fintype ρ.2) _ _ q14 :); have q197 := (fun (q16 : Reidx q11.stage)
        (q17 : (i : ShelfModel.Sample) → Fintype (q2 (q8.run (q11.run (q16.run i))))) (q18 : Rep q16.stage (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q8.run (q11.run (q16.run i))))) idxFin q17) =>
        have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q11.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q11) q16) :);
        have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q19 (@Transfer.tr_std q16.stage Type Prop) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :);
        have q191 := (fun (q22 : Obj.El (IPred S)) (q23 : Reidx q16.stage) (q24 : (i : ShelfModel.Sample) → q2 (q8.run (q11.run (q16.run (q23.run i)))) → Prop) (q25 : Rep q23.stage q22 q24) => have q26 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q8) q11) q16) q23 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q11.run (q16.run (q23.run i))))) (@Transfer.Prog.models_empty q23.stage) q26 :);
        have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q27 (@Transfer.tr_std q23.stage Type Prop) :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q28 :);
        have q189 := (fun (q30 : Obj.El (IPred S)) (q31 : Reidx q23.stage) (q32 : (i : ShelfModel.Sample) → q2 (q8.run (q11.run (q16.run (q23.run (q31.run i))))) → Prop) (q33 : Rep q31.stage q30 q32) =>
        have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (@Transfer.Prog.models_empty q31.stage) (@Rep.reidx _ q4 _ S _ q26 q31) :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q34 (@Transfer.tr_std q31.stage Type Prop) :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q35 :);
        have q41 := (Rep.reidx (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q9 q10 q11) q16) q23) q31 :); have q69 := (@HMatrix.instAddEl._proof_1 S S
        (MonoidAlgebra K G) MonoidAlgebra.ring.toAddCommSemigroup.toAddCommMagma.toAdd (mask q22) (mask q30) :); have q77 := (@HMatrix.mul._proof_1 S S S (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring qi3 (mask q22) (mask q30) :);
        have q186 := (fun (q37 : Obj.El (IPred S)) (q38 : Reidx q31.stage) (q39 : (i : ShelfModel.Sample) → q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i)))))) → Prop) (q40 : Rep q38.stage q37 q39) =>
        have q42 := (Transfer.tr_eq _ _ _ _ _ _ (@Rep.reidx _ _ _ q22 _ (@Rep.reidx _ _ _ q22 q24 q25 q31) q38) (Rep.reidx q41 q38) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q11.run (q16.run
        (q23.run (q31.run (q38.run i))))))) (@Transfer.Prog.models_empty q38.stage) (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ q26 q31) q38) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred S) _ f _ (fun i => q9
        (q11.run (q16.run (q23.run (q31.run (q38.run i)))))) q61 (Rep.reidx q41 q38) :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q60) _ q62 :); have q64 := (Transfer.tr_eq _ _ _ _ _ _ (@Rep.reidx _ _ _ q22 _
        (@Rep.reidx _ _ _ q22 q24 q25 q31) q38) q63 :); have q65 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q12 q13 q16) q23) q31) q38 :); have q66 := (Transfer.Prog.models_push _ (fun ρ =>
        DecidableEq ρ.2) (DecEqObj S) _ idxDec _ (fun i => q12 (q16.run (q23.run (q31.run (q38.run i))))) q61 q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred S) _ q37 _ q39 q66 q40 :);
        have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (@mask._proof_1 S K G qi1 qi2 qi3 q37) _ q67 :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (@mask._proof_1 S K G qi1 qi2 qi3 q22) _ (@Transfer.Prog.models_push _ _ _ _ _ q22 _ _ q66
        (@Rep.reidx _ _ _ q22 _ (@Rep.reidx _ _ _ q22 q24 q25 q31) q38)) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))) q61
        (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ q26 q31) q38) :); have q73 := (@Transfer.Prog.models_push q38.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) q71 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) S) (mask q22) (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))⟩, q2 (q8.run
        (q11.run (q16.run (q23.run (q31.run (q38.run i))))))⟩) (fun (i : ShelfModel.Sample) => @Matrix.diagonal (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))) (MonoidAlgebra K G) _ _ (fun (x64 : q2 (q8.run (q11.run
        (q16.run (q23.run (q31.run (q38.run i))))))) => @ite (MonoidAlgebra K G) (q24 (q31.run (q38.run i)) x64) (Classical.propDecidable (q24 (q31.run (q38.run i)) x64)) 1 0)) q72 q70 :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _
        (@mask._proof_1 S K G qi1 qi2 qi3 q30) _ (@Transfer.Prog.models_push _ _ _ _ _ q30 _ _ q66 (@Rep.reidx _ _ _ q30 q32 q33 q38)) :); have q75 := (@Transfer.Prog.models_push q38.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 (MonoidAlgebra K G)) q71 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) q71 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) S) (mask q22)) (mask q30) (fun (i : ShelfModel.Sample) => @Sigma.mk
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) (⟨⟨PUnit.unit, q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))⟩, q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))⟩)
        (@Matrix.diagonal (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))) (MonoidAlgebra K G) _ _ (fun (x67 : q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))) => @ite (MonoidAlgebra K G) (q24 (q31.run
        (q38.run i)) x67) (Classical.propDecidable (q24 (q31.run (q38.run i)) x67)) 1 0))) (fun (i : ShelfModel.Sample) => @Matrix.diagonal (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))) (MonoidAlgebra K G) _ _ (fun
        (x67 : q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))) => @ite (MonoidAlgebra K G) (q32 (q38.run i) x67) (Classical.propDecidable (q32 (q38.run i) x67)) 1 0)) q73 q74 :); have q76 := (Transfer.tr_eq _ _
        (mask q37) _ _ _ q68 (Transfer.Prog.rep_read _ _ _ _ _ q69 _ q75) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))) q72
        (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ q26 q31) q38) :); have q79 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q17 q18 q23) q31) q38 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2)
        (FintObj S) _ idxFin _ (fun i => q17 (q23.run (q31.run (q38.run i)))) q78 q79 :); have q81 := (@Transfer.Prog.models_push q38.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ =>
        Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) q71 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
        Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) S) S) idxFin) (mask q22) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q8.run (q11.run (q16.run
        (q23.run (q31.run (q38.run i))))))⟩, q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))⟩, q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))⟩, q17 (q23.run (q31.run (q38.run i)))⟩) (fun
        (i : ShelfModel.Sample) => @Matrix.diagonal (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))) (MonoidAlgebra K G) _ _ (fun (x64 : q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))) => @ite
        (MonoidAlgebra K G) (q24 (q31.run (q38.run i)) x64) (Classical.propDecidable (q24 (q31.run (q38.run i)) x64)) 1 0)) q80 q70 :); have q82 := (@Transfer.Prog.models_push q38.stage
        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) q71 (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) q71 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2)
        (FintObj S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty S) S) S) idxFin) (mask q22)) (mask q30) (fun (i : ShelfModel.Sample) => @Sigma.mk ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2
        (MonoidAlgebra K G)) (⟨⟨⟨⟨PUnit.unit, q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))⟩, q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))⟩, q2 (q8.run (q11.run (q16.run (q23.run (q31.run
        (q38.run i))))))⟩, q17 (q23.run (q31.run (q38.run i)))⟩) (@Matrix.diagonal (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))) (MonoidAlgebra K G) _ _ (fun (x74 : q2 (q8.run (q11.run (q16.run (q23.run (q31.run
        (q38.run i))))))) => @ite (MonoidAlgebra K G) (q24 (q31.run (q38.run i)) x74) (Classical.propDecidable (q24 (q31.run (q38.run i)) x74)) 1 0))) (fun (i : ShelfModel.Sample) => @Matrix.diagonal (q2 (q8.run (q11.run (q16.run (q23.run
        (q31.run (q38.run i))))))) (MonoidAlgebra K G) _ _ (fun (x67 : q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))) => @ite (MonoidAlgebra K G) (q32 (q38.run i) x67) (Classical.propDecidable (q32
        (q38.run i) x67)) 1 0)) q81 q74 :); have q85 := (Transfer.tr_eq q84 _ (mask q22 * mask q30) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q77 _ q82) (Transfer.Prog.rep_read _ _ _ _ _ q83 _ q72) :); have q182 := (fun (q86 : Op S K G)
        (q87 : Reidx q38.stage) (q88 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run i)))))))) (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run i))))))))
        (MonoidAlgebra K G)) (q89 : Rep q87.stage q86 q88) => have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run i))))))))
        (@Transfer.Prog.models_empty q87.stage) (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ q26 q31) q38) q87) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q11.run
        (q16.run (q23.run (q31.run (q38.run (q87.run i)))))))) q90 (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ q26 q31) q38) q87) :); have q92 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q91 :); have q159 := (@HMatrix.mul._proof_1 S S S (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring qi3 q86 (mask q22) :); have q180 := (fun (q93 : Op S K G) (q94 : Reidx q87.stage)
        (q95 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run (q94.run i))))))))) (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run (q94.run i))))))))) (MonoidAlgebra K G))
        (q96 : Rep q94.stage q93 q95) => have q97 := (Rep.reidx (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ q26 q31) q38) q87) q94 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2
        (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run (q94.run i))))))))) (@Transfer.Prog.models_empty q94.stage) q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q84 _ q86 _
        (fun i => q88 (q94.run i)) q98 (@Rep.reidx _ q84 _ q86 q88 q89 q94) :); have q100 := (Transfer.Prog.tr_readProp _ (fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) => ∀ (i j : ρ.1.2) (g : G), DFunLike.coe
        (F := G →₀ K) (β := fun (x : G) => K) (MonoidAlgebra.coeff (ρ.2 i j)) g ≠ OfNat.ofNat (nat_lit 0) → Membership.mem (γ := Set G) {OfNat.ofNat (nat_lit 1)} g) _ _ q99 :); have q126 := (fun (q101 : Obj.El S) (q102 : Reidx q94.stage)
        (q103 : (i : ShelfModel.Sample) → q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run (q94.run (q102.run i)))))))))) (q104 : Rep q102.stage q101 q103) => have q124 := (fun (q105 : Obj.El S) (q106 : Reidx q102.stage)
        (q107 : (i : ShelfModel.Sample) → q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run (q94.run (q102.run (q106.run i))))))))))) (q108 : Rep q106.stage q105 q107) => have q122 := (fun (q109 : Hy G)
        (q110 : Reidx q106.stage) (q111 : ShelfModel.Sample → G) (q112 : Rep q110.stage q109 q111) => have q113 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run
        (q87.run (q94.run (q102.run (q106.run (q110.run i)))))))))))) (@Transfer.Prog.models_empty q110.stage) (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ q97 q102) q106) q110) :); have q114 := (Rep.reidx
        (@Rep.reidx _ q84 _ q86 _ (@Rep.reidx _ q84 _ q86 _ (@Rep.reidx _ q84 _ q86 q88 q89 q94) q102) q106) q110 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q84 _ q86 _ (fun i => q88 (q94.run
        (q102.run (q106.run (q110.run i))))) q113 q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ q101 _ (fun i => q103 (q106.run (q110.run i))) q115 (@Rep.reidx _ S _ q101 _
        (@Rep.reidx _ S _ q101 q103 q104 q106) q110) :); have q117 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q105 _ (fun i => q107 (q110.run i)) q116 (@Rep.reidx _ S _ q105 q107 q108 q110) :);
        have q118 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ q109 _ q111 q117 q112 :); have q119 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 q86 q101 q105 q109) _ q118 :); have q120 := (Transfer.tr_eq _ _
        (coeff q86 q101 q105 q109) _ _ _ q119 (@Transfer.tr_std q110.stage K 0) :); have q121 := (Transfer.tr_eq _ _ (coeff q86 q101 q105 q109) _ _ _ q119 (@Transfer.tr_std q110.stage K 1) :); (Transfer.tr_or _ _ _ _ q120 q121 :) :);
        (Transfer.tr_all _ _ (fun g => coeff q86 q101 q105 g = 0 ∨ coeff q86 q101 q105 g = 1) (fun i g => DFunLike.coe (q88 (q94.run (q102.run (q106.run i))) (q103 (q106.run i)) (q107 i)).coeff g = 0 ∨ DFunLike.coe (q88 (q94.run (q102.run
        (q106.run i))) (q103 (q106.run i)) (q107 i)).coeff g = 1) (@Transfer.tr_std q106.stage Type G) q122 :) :); (Transfer.tr_all _ _ (fun j => ∀ (g : Hy G), coeff q86 q101 j g = 0 ∨ coeff q86 q101 j g = 1) (fun i j =>
        ∀ (g : G), DFunLike.coe (q88 (q94.run (q102.run i)) (q103 i) j).coeff g = 0 ∨ DFunLike.coe (q88 (q94.run (q102.run i)) (q103 i) j).coeff g = 1) (@Rep.reidx _ q4 _ S _ q97 q102) q124 :) :); have q127 := (Transfer.tr_all _ _ (fun i =>
        ∀ (j : Obj.El S) (g : Hy G), coeff q86 i j g = 0 ∨ coeff q86 i j g = 1) (fun i i_1 => ∀ (j : q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run (q94.run i))))))))) (g : G), DFunLike.coe (q88
        (q94.run i) i_1 j).coeff g = 0 ∨ DFunLike.coe (q88 (q94.run i) i_1 j).coeff g = 1) q97 q126 :); have q152 := (fun (q128 : Obj.El S) (q129 : Reidx q94.stage) (q130 : (i : ShelfModel.Sample) → q2 (q8.run (q11.run (q16.run (q23.run
        (q31.run (q38.run (q87.run (q94.run (q129.run i)))))))))) (q131 : Rep q129.stage q128 q130) => have q150 := (fun (q132 : Obj.El S) (q133 : Reidx q129.stage) (q134 : (i : ShelfModel.Sample) → q2 (q8.run (q11.run (q16.run (q23.run
        (q31.run (q38.run (q87.run (q94.run (q129.run (q133.run i))))))))))) (q135 : Rep q133.stage q132 q134) => have q148 := (fun (q136 : Hy G) (q137 : Reidx q133.stage) (q138 : ShelfModel.Sample → G) (q139 : Rep q137.stage q136 q138) =>
        have q140 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run (q94.run (q129.run (q133.run (q137.run i))))))))))))
        (@Transfer.Prog.models_empty q137.stage) (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ q97 q129) q133) q137) :); have q141 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2
        (MonoidAlgebra K G)) q84 _ q93 _ (fun i => q95 (q129.run (q133.run (q137.run i)))) q140 (@Rep.reidx _ q84 _ q93 _ (@Rep.reidx _ q84 _ q93 _ (@Rep.reidx _ q84 _ q93 q95 q96 q129) q133) q137) :);
        have q142 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ q128 _ (fun i => q130 (q133.run (q137.run i))) q141 (@Rep.reidx _ S _ q128 _ (@Rep.reidx _ S _ q128 q130 q131 q133) q137) :); have q143 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) S _ q132 _ (fun i => q134 (q137.run i)) q142 (@Rep.reidx _ S _ q132 q134 q135 q137) :); have q144 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ q136 _ q138 q143 q139 :);
        have q145 := (Transfer.Prog.rep_read _ _ _ _ _ (@coeff._proof_1 S K G qi1 q93 q128 q132 q136) _ q144 :); have q146 := (Transfer.tr_eq _ _ (coeff q93 q128 q132 q136) _ _ _ q145 (@Transfer.tr_std q137.stage K 0) :);
        have q147 := (Transfer.tr_eq _ _ (coeff q93 q128 q132 q136) _ _ _ q145 (@Transfer.tr_std q137.stage K 1) :); (Transfer.tr_or _ _ _ _ q146 q147 :) :); (Transfer.tr_all _ _ (fun g =>
        coeff q93 q128 q132 g = 0 ∨ coeff q93 q128 q132 g = 1) (fun i g => DFunLike.coe (q95 (q129.run (q133.run i)) (q130 (q133.run i)) (q134 i)).coeff g = 0 ∨ DFunLike.coe (q95 (q129.run (q133.run i)) (q130 (q133.run i))
        (q134 i)).coeff g = 1) (@Transfer.tr_std q133.stage Type G) q148 :) :); (Transfer.tr_all _ _ (fun j => ∀ (g : Hy G), coeff q93 q128 j g = 0 ∨ coeff q93 q128 j g = 1) (fun i j => ∀ (g : G), DFunLike.coe (q95 (q129.run i)
        (q130 i) j).coeff g = 0 ∨ DFunLike.coe (q95 (q129.run i) (q130 i) j).coeff g = 1) (@Rep.reidx _ q4 _ S _ q97 q129) q150 :) :); have q153 := (Transfer.tr_all _ _ (fun i => ∀ (j : Obj.El S)
        (g : Hy G), coeff q93 i j g = 0 ∨ coeff q93 i j g = 1) (fun i i_1 => ∀ (j : q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run (q94.run i))))))))) (g : G), DFunLike.coe (q95 i i_1 j).coeff g = 0 ∨ DFunLike.coe
        (q95 i i_1 j).coeff g = 1) q97 q152 :); have q154 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ (fun i => q12 (q16.run (q23.run (q31.run (q38.run (q87.run (q94.run i))))))) q98
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q65 q87) q94) :); have q155 := (Rep.reidx (@Rep.reidx _ _ _ q30 _ (@Rep.reidx _ _ _ q30 q32 q33 q38) q87) q94 :); have q156 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop)
        (IPred S) _ q30 _ (fun i => q32 (q38.run (q87.run (q94.run i)))) q154 q155 :); have q157 := (Transfer.Prog.rep_read _ _ _ _ _ (@mask._proof_1 S K G qi1 qi2 qi3 q30) _ q156 :); have q158 := (@HMatrix.mul._proof_1 S S S
        (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring qi3 (q86 * mask q22) q93 :); have q160 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run
        (q94.run i))))))))) q98 q97 :); have q161 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run (q94.run i))))))))) q160 q97 :);
        have q162 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj S) _ idxFin _ (fun i => q17 (q23.run (q31.run (q38.run (q87.run (q94.run i)))))) q161 (Rep.reidx (@Rep.reidx _ _ _ _ _ q79 q87) q94) :);
        have q163 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) q71 _ q86 _ (fun i => q88 (q94.run i)) q162 (Rep.reidx q89 q94) :); have q164 := (Rep.reidx (@Rep.reidx _ _ _ q22 _
        (@Rep.reidx _ _ _ q22 _ (@Rep.reidx _ _ _ q22 q24 q25 q31) q38) q87) q94 :); have q165 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred S) _ q22 _ (fun i => q24 (q31.run (q38.run (q87.run (q94.run i))))) q154 q164 :);
        have q166 := (Transfer.Prog.rep_read _ _ _ _ _ (@mask._proof_1 S K G qi1 qi2 qi3 q22) _ q165 :); have q167 := (@Transfer.Prog.models_push q94.stage
        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) q71 (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) q71 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2)
        (FintObj S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty S) S) S) idxFin) q86) (mask q22) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run (q94.run i))))))))⟩, q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run
        (q87.run (q94.run i))))))))⟩, q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run (q94.run i))))))))⟩, q17 (q23.run (q31.run (q38.run (q87.run (q94.run i)))))⟩, q88 (q94.run i)⟩) (fun (i : ShelfModel.Sample) =>
        @Matrix.diagonal (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run (q94.run i))))))))) (MonoidAlgebra K G) _ _ (fun (x110 : q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run (q94.run i))))))))) => @ite
        (MonoidAlgebra K G) (q24 (q31.run (q38.run (q87.run (q94.run i)))) x110) (Classical.propDecidable (q24 (q31.run (q38.run (q87.run (q94.run i)))) x110)) 1 0)) q163 q166 :); have q168 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) q71 _ (q86 * mask q22) _ (fun (i : ShelfModel.Sample) => @HMul.hMul (Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run (q94.run i))))))))) (q2 (q8.run (q11.run
        (q16.run (q23.run (q31.run (q38.run (q87.run (q94.run i))))))))) (MonoidAlgebra K G)) (Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run (q94.run i))))))))) (q2 (q8.run (q11.run (q16.run (q23.run (q31.run
        (q38.run (q87.run (q94.run i))))))))) (MonoidAlgebra K G)) (Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run (q94.run i))))))))) (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run
        (q94.run i))))))))) (MonoidAlgebra K G)) _ (q88 (q94.run i)) (@Matrix.diagonal (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run (q94.run i))))))))) (MonoidAlgebra K G) _ _ (fun (x111 : q2 (q8.run (q11.run (q16.run
        (q23.run (q31.run (q38.run (q87.run (q94.run i))))))))) => @ite (MonoidAlgebra K G) (q24 (q31.run (q38.run (q87.run (q94.run i)))) x111) (Classical.propDecidable (q24 (q31.run (q38.run (q87.run (q94.run i)))) x111)) 1 0))) q162
        (Transfer.Prog.rep_read _ _ _ _ _ q159 _ q167) :); have q169 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) q71 _ q93 _ q95 q168 q96 :); have q170 := (Transfer.tr_eq _ _ (mask q30)
        (q86 * mask q22 * q93) _ _ q157 (Transfer.Prog.rep_read _ _ _ _ _ q158 _ q169) :); have q171 := (@HMatrix.mul._proof_1 S S S (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring qi3 (q93 * mask q30) q86 :);
        have q172 := (@HMatrix.mul._proof_1 S S S (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring qi3 q93 (mask q30) :); have q173 := (Transfer.Prog.rep_read _ _ _ _ _ q172 _ (@Transfer.Prog.models_push _ _ _ q71 _ _ _ _
        (@Transfer.Prog.models_push _ _ _ q71 _ q93 _ q95 q162 q96) q157) :); have q174 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) q71 _ (q93 * mask q30) _ (fun (i : ShelfModel.Sample) =>
        @HMul.hMul (Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run (q94.run i))))))))) (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run (q94.run i))))))))) (MonoidAlgebra K G)) (Matrix (q2 (q8.run
        (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run (q94.run i))))))))) (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run (q94.run i))))))))) (MonoidAlgebra K G)) (Matrix (q2 (q8.run (q11.run (q16.run (q23.run
        (q31.run (q38.run (q87.run (q94.run i))))))))) (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run (q94.run i))))))))) (MonoidAlgebra K G)) _ (q95 i) (@Matrix.diagonal (q2 (q8.run (q11.run (q16.run (q23.run (q31.run
        (q38.run (q87.run (q94.run i))))))))) (MonoidAlgebra K G) _ _ (fun (x117 : q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run (q94.run i))))))))) => @ite (MonoidAlgebra K G) (q32 (q38.run (q87.run (q94.run i))) x117)
        (Classical.propDecidable (q32 (q38.run (q87.run (q94.run i))) x117)) 1 0))) q162 q173 :); have q175 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) q71 _ q86 _ (fun i => q88 (q94.run i)) q174
        (Rep.reidx q89 q94) :); have q176 := (Transfer.tr_eq _ _ (mask q22) (q93 * mask q30 * q86) _ _ q166 (Transfer.Prog.rep_read _ _ _ _ _ q171 _ q175) :); have q177 := (Transfer.tr_and (Binary q93) _ _ _ q153
        (Transfer.tr_and _ _ _ _ q170 q176) :); have q178 := (Transfer.tr_and (Pure q93) _ _ _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q84 _ q93 _ q95 q98 q96)) q177 :); (Transfer.tr_and (Pure q86) _ _ _ q100
        (Transfer.tr_and (Binary q86) _ _ _ q127 q178) :) :); (Transfer.tr_ex q84 _ (fun Q => Pure q86 ∧ Binary q86 ∧ Pure Q ∧ Binary Q ∧ mask q30 = q86 * mask q22 * Q ∧ mask q22 = Q * mask q30 * q86) (fun (i : ShelfModel.Sample) => fun
        (Q : Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run i)))))))) (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run i)))))))) (MonoidAlgebra K G)) => @And (∀ (x88 : q2 (q8.run (q11.run (q16.run
        (q23.run (q31.run (q38.run (q87.run i)))))))), ∀ (j : q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run i)))))))), ∀ (g : G), (DFunLike.coe (q88 i x88 j).coeff g ≠ 0) → @Membership.mem G (Set G) _ ({1}) g) (@And
        (∀ (i_1 j : q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run i)))))))) (g : G), DFunLike.coe (q88 i i_1 j).coeff g = 0 ∨ DFunLike.coe (q88 i i_1 j).coeff g = 1) (@And (∀ (x88 : q2 (q8.run (q11.run (q16.run (q23.run
        (q31.run (q38.run (q87.run i)))))))), ∀ (j : q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run i)))))))), ∀ (g : G), (DFunLike.coe (Q x88 j).coeff g ≠ 0) → @Membership.mem G (Set G) _ ({1}) g) (@And (∀ (i_1 j : q2
        (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run i)))))))) (g : G), DFunLike.coe (Q i_1 j).coeff g = 0 ∨ DFunLike.coe (Q i_1 j).coeff g = 1) (@And (@Eq (Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run
        (q87.run i)))))))) (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run i)))))))) (MonoidAlgebra K G)) (@Matrix.diagonal (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run i))))))))
        (MonoidAlgebra K G) _ _ (fun (x88 : q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run i)))))))) => @ite (MonoidAlgebra K G) (q32 (q38.run (q87.run i)) x88) (Classical.propDecidable (q32 (q38.run
        (q87.run i)) x88)) 1 0)) (@HMul.hMul (Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run i)))))))) (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run i)))))))) (MonoidAlgebra K G)) (Matrix (q2
        (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run i)))))))) (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run i)))))))) (MonoidAlgebra K G)) (Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run
        (q38.run (q87.run i)))))))) (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run i)))))))) (MonoidAlgebra K G)) _ (@HMul.hMul (Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run i)))))))) (q2
        (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run i)))))))) (MonoidAlgebra K G)) (Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run i)))))))) (q2 (q8.run (q11.run (q16.run (q23.run (q31.run
        (q38.run (q87.run i)))))))) (MonoidAlgebra K G)) (Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run i)))))))) (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run i)))))))) (MonoidAlgebra K G)) _
        (q88 i) (@Matrix.diagonal (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run i)))))))) (MonoidAlgebra K G) _ _ (fun (x88 : q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run i)))))))) => @ite
        (MonoidAlgebra K G) (q24 (q31.run (q38.run (q87.run i))) x88) (Classical.propDecidable (q24 (q31.run (q38.run (q87.run i))) x88)) 1 0))) Q)) (@Eq (Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run i))))))))
        (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run i)))))))) (MonoidAlgebra K G)) (@Matrix.diagonal (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run i)))))))) (MonoidAlgebra K G) _ _ (fun (x88 : q2
        (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run i)))))))) => @ite (MonoidAlgebra K G) (q24 (q31.run (q38.run (q87.run i))) x88) (Classical.propDecidable (q24 (q31.run (q38.run (q87.run i))) x88)) 1 0)) (@HMul.hMul
        (Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run i)))))))) (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run i)))))))) (MonoidAlgebra K G)) (Matrix (q2 (q8.run (q11.run (q16.run (q23.run
        (q31.run (q38.run (q87.run i)))))))) (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run i)))))))) (MonoidAlgebra K G)) (Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run i)))))))) (q2 (q8.run
        (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run i)))))))) (MonoidAlgebra K G)) _ (@HMul.hMul (Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run i)))))))) (q2 (q8.run (q11.run (q16.run (q23.run (q31.run
        (q38.run (q87.run i)))))))) (MonoidAlgebra K G)) (Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run i)))))))) (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run i)))))))) (MonoidAlgebra K G))
        (Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run i)))))))) (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run i)))))))) (MonoidAlgebra K G)) _ Q (@Matrix.diagonal (q2 (q8.run (q11.run (q16.run
        (q23.run (q31.run (q38.run (q87.run i)))))))) (MonoidAlgebra K G) _ _ (fun (x88 : q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run (q87.run i)))))))) => @ite (MonoidAlgebra K G) (q32 (q38.run (q87.run i)) x88)
        (Classical.propDecidable (q32 (q38.run (q87.run i)) x88)) 1 0))) (q88 i)))))))) q92 q180 :) :); have q183 := (@Transfer.tr_ex q38.stage q84 (fun i => Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))) (q2
        (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))) (MonoidAlgebra K G)) (fun P => ∃ Q, Pure P ∧ Binary P ∧ Pure Q ∧ Binary Q ∧ mask q30 = P * mask q22 * Q ∧ mask q22 = Q * mask q30 * P) (fun (i : ShelfModel.Sample) => fun
        (P : Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))) (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))) (MonoidAlgebra K G)) => @Exists (Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run
        (q38.run i))))))) (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))) (MonoidAlgebra K G)) (fun (Q : Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))) (q2 (q8.run (q11.run (q16.run (q23.run
        (q31.run (q38.run i))))))) (MonoidAlgebra K G)) => @And (∀ (x81 : q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))), ∀ (j : q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))), ∀ (g : G), (DFunLike.coe
        (P x81 j).coeff g ≠ 0) → @Membership.mem G (Set G) _ ({1}) g) (@And (∀ (i_1 j : q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))) (g : G), DFunLike.coe (P i_1 j).coeff g = 0 ∨ DFunLike.coe (P i_1 j).coeff g = 1) (@And
        (∀ (x81 : q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))), ∀ (j : q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))), ∀ (g : G), (DFunLike.coe (Q x81 j).coeff g ≠ 0) → @Membership.mem G (Set G) _
        ({1}) g) (@And (∀ (i_1 j : q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))) (g : G), DFunLike.coe (Q i_1 j).coeff g = 0 ∨ DFunLike.coe (Q i_1 j).coeff g = 1) (@And (@Eq (Matrix (q2 (q8.run (q11.run (q16.run (q23.run
        (q31.run (q38.run i))))))) (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))) (MonoidAlgebra K G)) (@Matrix.diagonal (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))) (MonoidAlgebra K G) _ _ (fun
        (x81 : q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))) => @ite (MonoidAlgebra K G) (q32 (q38.run i) x81) (Classical.propDecidable (q32 (q38.run i) x81)) 1 0)) (@HMul.hMul (Matrix (q2 (q8.run (q11.run (q16.run
        (q23.run (q31.run (q38.run i))))))) (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))) (MonoidAlgebra K G)) (Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))) (q2 (q8.run (q11.run (q16.run
        (q23.run (q31.run (q38.run i))))))) (MonoidAlgebra K G)) (Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))) (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))) (MonoidAlgebra K G)) _ (@HMul.hMul
        (Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))) (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))) (MonoidAlgebra K G)) (Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run
        (q38.run i))))))) (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))) (MonoidAlgebra K G)) (Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))) (q2 (q8.run (q11.run (q16.run (q23.run (q31.run
        (q38.run i))))))) (MonoidAlgebra K G)) _ P (@Matrix.diagonal (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))) (MonoidAlgebra K G) _ _ (fun (x81 : q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))) =>
        @ite (MonoidAlgebra K G) (q24 (q31.run (q38.run i)) x81) (Classical.propDecidable (q24 (q31.run (q38.run i)) x81)) 1 0))) Q)) (@Eq (Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))) (q2 (q8.run (q11.run
        (q16.run (q23.run (q31.run (q38.run i))))))) (MonoidAlgebra K G)) (@Matrix.diagonal (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))) (MonoidAlgebra K G) _ _ (fun (x81 : q2 (q8.run (q11.run (q16.run (q23.run (q31.run
        (q38.run i))))))) => @ite (MonoidAlgebra K G) (q24 (q31.run (q38.run i)) x81) (Classical.propDecidable (q24 (q31.run (q38.run i)) x81)) 1 0)) (@HMul.hMul (Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))) (q2
        (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))) (MonoidAlgebra K G)) (Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))) (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i)))))))
        (MonoidAlgebra K G)) (Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))) (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))) (MonoidAlgebra K G)) _ (@HMul.hMul (Matrix (q2 (q8.run (q11.run
        (q16.run (q23.run (q31.run (q38.run i))))))) (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))) (MonoidAlgebra K G)) (Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))) (q2 (q8.run (q11.run
        (q16.run (q23.run (q31.run (q38.run i))))))) (MonoidAlgebra K G)) (Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))) (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))) (MonoidAlgebra K G)) _ Q
        (@Matrix.diagonal (q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))) (MonoidAlgebra K G) _ _ (fun (x81 : q2 (q8.run (q11.run (q16.run (q23.run (q31.run (q38.run i))))))) => @ite (MonoidAlgebra K G) (q32
        (q38.run i) x81) (Classical.propDecidable (q32 (q38.run i) x81)) 1 0))) P)))))))) (@Transfer.Prog.rep_readType _ _ _ _ _ q72) q182 :); have q184 := (Transfer.tr_and _ _ _ _ q76 (Transfer.tr_and _ _ _ _ q85 q183) :);
        (Transfer.tr_and _ _ _ _ (Transfer.tr_or _ _ _ _ q42 q64) q184 :) :); (@Transfer.tr_ex q31.stage (IPred S) (fun i => q2 (q8.run (q11.run (q16.run (q23.run (q31.run i))))) → Prop) (fun (r : Obj.El (IPred S)) =>
        (q22 = f ∨ q22 = Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) => ρ.1.2 → Prop) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (i : ρ.1.2) => ¬ρ.2 i)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => ρ.2 → Prop) (IPred S) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q4 Transfer.Prog.empty S) f) (IPred S) q187) ∧ mask r = HAdd.hAdd
        (α := Op S K G) (mask q22) (mask q30) ∧ HMul.hMul (α := Op S K G) (mask q22) (mask q30) = OfNat.ofNat (nat_lit 0) ∧ ∃ (P : Op S K G)
        (Q : Op S K G), Pure P ∧ Binary P ∧ Pure Q ∧ Binary Q ∧ mask q30 = P * mask q22 * Q ∧ mask q22 = Q * mask q30 * P) (fun (i : ShelfModel.Sample) => fun (r : q2 (q8.run (q11.run (q16.run (q23.run (q31.run i))))) → Prop) => @And (q24
        (q31.run i) = q9 (q11.run (q16.run (q23.run (q31.run i)))) ∨ q24 (q31.run i) = fun i_1 => ¬q9 (q11.run (q16.run (q23.run (q31.run i)))) i_1) (@And (@Eq (Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (q2 (q8.run
        (q11.run (q16.run (q23.run (q31.run i)))))) (MonoidAlgebra K G)) (@Matrix.diagonal (q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (MonoidAlgebra K G) _ _ (fun (x56 : q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) =>
        @ite (MonoidAlgebra K G) (r x56) (Classical.propDecidable (r x56)) 1 0)) (@HAdd.hAdd (Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (MonoidAlgebra K G))
        (Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (MonoidAlgebra K G)) (Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (q2 (q8.run (q11.run
        (q16.run (q23.run (q31.run i)))))) (MonoidAlgebra K G)) _ (@Matrix.diagonal (q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (MonoidAlgebra K G) _ _ (fun (x56 : q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) => @ite
        (MonoidAlgebra K G) (q24 (q31.run i) x56) (Classical.propDecidable (q24 (q31.run i) x56)) 1 0)) (@Matrix.diagonal (q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (MonoidAlgebra K G) _ _ (fun (x56 : q2 (q8.run (q11.run
        (q16.run (q23.run (q31.run i)))))) => @ite (MonoidAlgebra K G) (q32 i x56) (Classical.propDecidable (q32 i x56)) 1 0)))) (@And (@Eq (Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (q2 (q8.run (q11.run (q16.run
        (q23.run (q31.run i)))))) (MonoidAlgebra K G)) (@HMul.hMul (Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (MonoidAlgebra K G)) (Matrix (q2 (q8.run (q11.run
        (q16.run (q23.run (q31.run i)))))) (q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (MonoidAlgebra K G)) (Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (q2 (q8.run (q11.run (q16.run (q23.run (q31.run i))))))
        (MonoidAlgebra K G)) _ (@Matrix.diagonal (q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (MonoidAlgebra K G) _ _ (fun (x56 : q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) => @ite (MonoidAlgebra K G) (q24
        (q31.run i) x56) (Classical.propDecidable (q24 (q31.run i) x56)) 1 0)) (@Matrix.diagonal (q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (MonoidAlgebra K G) _ _ (fun (x56 : q2 (q8.run (q11.run (q16.run (q23.run
        (q31.run i)))))) => @ite (MonoidAlgebra K G) (q32 i x56) (Classical.propDecidable (q32 i x56)) 1 0))) 0) (@Exists (Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (q2 (q8.run (q11.run (q16.run (q23.run
        (q31.run i)))))) (MonoidAlgebra K G)) (fun (P : Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (MonoidAlgebra K G)) => @Exists (Matrix (q2 (q8.run (q11.run
        (q16.run (q23.run (q31.run i)))))) (q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (MonoidAlgebra K G)) (fun (Q : Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (q2 (q8.run (q11.run (q16.run (q23.run
        (q31.run i)))))) (MonoidAlgebra K G)) => @And (∀ (x58 : q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))), ∀ (j : q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))), ∀ (g : G), (DFunLike.coe
        (P x58 j).coeff g ≠ 0) → @Membership.mem G (Set G) _ ({1}) g) (@And (∀ (i_1 j : q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (g : G), DFunLike.coe (P i_1 j).coeff g = 0 ∨ DFunLike.coe (P i_1 j).coeff g = 1) (@And
        (∀ (x58 : q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))), ∀ (j : q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))), ∀ (g : G), (DFunLike.coe (Q x58 j).coeff g ≠ 0) → @Membership.mem G (Set G) _ ({1}) g) (@And
        (∀ (i_1 j : q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (g : G), DFunLike.coe (Q i_1 j).coeff g = 0 ∨ DFunLike.coe (Q i_1 j).coeff g = 1) (@And (@Eq (Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (q2
        (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (MonoidAlgebra K G)) (@Matrix.diagonal (q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (MonoidAlgebra K G) _ _ (fun (x58 : q2 (q8.run (q11.run (q16.run (q23.run
        (q31.run i)))))) => @ite (MonoidAlgebra K G) (q32 i x58) (Classical.propDecidable (q32 i x58)) 1 0)) (@HMul.hMul (Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (q2 (q8.run (q11.run (q16.run (q23.run (q31.run i))))))
        (MonoidAlgebra K G)) (Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (MonoidAlgebra K G)) (Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (q2
        (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (MonoidAlgebra K G)) _ (@HMul.hMul (Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (MonoidAlgebra K G))
        (Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (MonoidAlgebra K G)) (Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (q2 (q8.run (q11.run
        (q16.run (q23.run (q31.run i)))))) (MonoidAlgebra K G)) _ P (@Matrix.diagonal (q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (MonoidAlgebra K G) _ _ (fun (x58 : q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) => @ite
        (MonoidAlgebra K G) (q24 (q31.run i) x58) (Classical.propDecidable (q24 (q31.run i) x58)) 1 0))) Q)) (@Eq (Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (q2 (q8.run (q11.run (q16.run (q23.run (q31.run i))))))
        (MonoidAlgebra K G)) (@Matrix.diagonal (q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (MonoidAlgebra K G) _ _ (fun (x58 : q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) => @ite (MonoidAlgebra K G) (q24
        (q31.run i) x58) (Classical.propDecidable (q24 (q31.run i) x58)) 1 0)) (@HMul.hMul (Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (MonoidAlgebra K G)) (Matrix
        (q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (MonoidAlgebra K G)) (Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (q2 (q8.run (q11.run (q16.run
        (q23.run (q31.run i)))))) (MonoidAlgebra K G)) _ (@HMul.hMul (Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (MonoidAlgebra K G)) (Matrix (q2 (q8.run (q11.run
        (q16.run (q23.run (q31.run i)))))) (q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (MonoidAlgebra K G)) (Matrix (q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (q2 (q8.run (q11.run (q16.run (q23.run (q31.run i))))))
        (MonoidAlgebra K G)) _ Q (@Matrix.diagonal (q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) (MonoidAlgebra K G) _ _ (fun (x58 : q2 (q8.run (q11.run (q16.run (q23.run (q31.run i)))))) => @ite (MonoidAlgebra K G) (q32 i x58)
        (Classical.propDecidable (q32 i x58)) 1 0))) P)))))))))))) q36 q186 :) :); (@Transfer.tr_ex q23.stage (IPred S) (fun i => q2 (q8.run (q11.run (q16.run (q23.run i)))) → Prop) (fun (g : Obj.El (IPred S)) => ∃ (r : Obj.El
        (IPred S)), (q22 = f ∨ q22 = Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) => ρ.1.2 → Prop) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop))
        (i : ρ.1.2) => ¬ρ.2 i) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => ρ.2 → Prop) (IPred S) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q4 Transfer.Prog.empty S) f)
        (IPred S) q187) ∧ mask r = HAdd.hAdd (α := Op S K G) (mask q22) (mask g) ∧ HMul.hMul (α := Op S K G) (mask q22) (mask g) = OfNat.ofNat (nat_lit 0) ∧ ∃ (P : Op S K G)
        (Q : Op S K G), Pure P ∧ Binary P ∧ Pure Q ∧ Binary Q ∧ mask g = P * mask q22 * Q ∧ mask q22 = Q * mask g * P) (fun (i : ShelfModel.Sample) => fun (g : q2 (q8.run (q11.run (q16.run (q23.run i)))) → Prop) => @Exists (q2 (q8.run
        (q11.run (q16.run (q23.run i)))) → Prop) (fun (r : q2 (q8.run (q11.run (q16.run (q23.run i)))) → Prop) => @And (q24 i = q9 (q11.run (q16.run (q23.run i))) ∨ q24 i = fun i_1 => ¬q9 (q11.run (q16.run (q23.run i))) i_1) (@And (@Eq
        (Matrix (q2 (q8.run (q11.run (q16.run (q23.run i))))) (q2 (q8.run (q11.run (q16.run (q23.run i))))) (MonoidAlgebra K G)) (@Matrix.diagonal (q2 (q8.run (q11.run (q16.run (q23.run i))))) (MonoidAlgebra K G) _ _ (fun (x47 : q2 (q8.run
        (q11.run (q16.run (q23.run i))))) => @ite (MonoidAlgebra K G) (r x47) (Classical.propDecidable (r x47)) 1 0)) (@HAdd.hAdd (Matrix (q2 (q8.run (q11.run (q16.run (q23.run i))))) (q2 (q8.run (q11.run (q16.run (q23.run i)))))
        (MonoidAlgebra K G)) (Matrix (q2 (q8.run (q11.run (q16.run (q23.run i))))) (q2 (q8.run (q11.run (q16.run (q23.run i))))) (MonoidAlgebra K G)) (Matrix (q2 (q8.run (q11.run (q16.run (q23.run i))))) (q2 (q8.run (q11.run (q16.run
        (q23.run i))))) (MonoidAlgebra K G)) _ (@Matrix.diagonal (q2 (q8.run (q11.run (q16.run (q23.run i))))) (MonoidAlgebra K G) _ _ (fun (x47 : q2 (q8.run (q11.run (q16.run (q23.run i))))) => @ite (MonoidAlgebra K G) (q24 i x47)
        (Classical.propDecidable (q24 i x47)) 1 0)) (@Matrix.diagonal (q2 (q8.run (q11.run (q16.run (q23.run i))))) (MonoidAlgebra K G) _ _ (fun (x47 : q2 (q8.run (q11.run (q16.run (q23.run i))))) => @ite (MonoidAlgebra K G) (g x47)
        (Classical.propDecidable (g x47)) 1 0)))) (@And (@Eq (Matrix (q2 (q8.run (q11.run (q16.run (q23.run i))))) (q2 (q8.run (q11.run (q16.run (q23.run i))))) (MonoidAlgebra K G)) (@HMul.hMul (Matrix (q2 (q8.run (q11.run (q16.run
        (q23.run i))))) (q2 (q8.run (q11.run (q16.run (q23.run i))))) (MonoidAlgebra K G)) (Matrix (q2 (q8.run (q11.run (q16.run (q23.run i))))) (q2 (q8.run (q11.run (q16.run (q23.run i))))) (MonoidAlgebra K G)) (Matrix (q2 (q8.run (q11.run
        (q16.run (q23.run i))))) (q2 (q8.run (q11.run (q16.run (q23.run i))))) (MonoidAlgebra K G)) _ (@Matrix.diagonal (q2 (q8.run (q11.run (q16.run (q23.run i))))) (MonoidAlgebra K G) _ _ (fun (x47 : q2 (q8.run (q11.run (q16.run
        (q23.run i))))) => @ite (MonoidAlgebra K G) (q24 i x47) (Classical.propDecidable (q24 i x47)) 1 0)) (@Matrix.diagonal (q2 (q8.run (q11.run (q16.run (q23.run i))))) (MonoidAlgebra K G) _ _ (fun (x47 : q2 (q8.run (q11.run (q16.run
        (q23.run i))))) => @ite (MonoidAlgebra K G) (g x47) (Classical.propDecidable (g x47)) 1 0))) 0) (@Exists (Matrix (q2 (q8.run (q11.run (q16.run (q23.run i))))) (q2 (q8.run (q11.run (q16.run (q23.run i))))) (MonoidAlgebra K G)) (fun
        (P : Matrix (q2 (q8.run (q11.run (q16.run (q23.run i))))) (q2 (q8.run (q11.run (q16.run (q23.run i))))) (MonoidAlgebra K G)) => @Exists (Matrix (q2 (q8.run (q11.run (q16.run (q23.run i))))) (q2 (q8.run (q11.run (q16.run
        (q23.run i))))) (MonoidAlgebra K G)) (fun (Q : Matrix (q2 (q8.run (q11.run (q16.run (q23.run i))))) (q2 (q8.run (q11.run (q16.run (q23.run i))))) (MonoidAlgebra K G)) => @And (∀ (x49 : q2 (q8.run (q11.run (q16.run
        (q23.run i))))), ∀ (j : q2 (q8.run (q11.run (q16.run (q23.run i))))), ∀ (x51 : G), (DFunLike.coe (P x49 j).coeff x51 ≠ 0) → @Membership.mem G (Set G) _ ({1}) x51) (@And (∀ (i_1 j : q2 (q8.run (q11.run (q16.run (q23.run i)))))
        (g : G), DFunLike.coe (P i_1 j).coeff g = 0 ∨ DFunLike.coe (P i_1 j).coeff g = 1) (@And (∀ (x49 : q2 (q8.run (q11.run (q16.run (q23.run i))))), ∀ (j : q2 (q8.run (q11.run (q16.run (q23.run i))))), ∀ (x51 : G), (DFunLike.coe
        (Q x49 j).coeff x51 ≠ 0) → @Membership.mem G (Set G) _ ({1}) x51) (@And (∀ (i_1 j : q2 (q8.run (q11.run (q16.run (q23.run i))))) (g : G), DFunLike.coe (Q i_1 j).coeff g = 0 ∨ DFunLike.coe (Q i_1 j).coeff g = 1) (@And (@Eq (Matrix
        (q2 (q8.run (q11.run (q16.run (q23.run i))))) (q2 (q8.run (q11.run (q16.run (q23.run i))))) (MonoidAlgebra K G)) (@Matrix.diagonal (q2 (q8.run (q11.run (q16.run (q23.run i))))) (MonoidAlgebra K G) _ _ (fun (x49 : q2 (q8.run (q11.run
        (q16.run (q23.run i))))) => @ite (MonoidAlgebra K G) (g x49) (Classical.propDecidable (g x49)) 1 0)) (@HMul.hMul (Matrix (q2 (q8.run (q11.run (q16.run (q23.run i))))) (q2 (q8.run (q11.run (q16.run (q23.run i)))))
        (MonoidAlgebra K G)) (Matrix (q2 (q8.run (q11.run (q16.run (q23.run i))))) (q2 (q8.run (q11.run (q16.run (q23.run i))))) (MonoidAlgebra K G)) (Matrix (q2 (q8.run (q11.run (q16.run (q23.run i))))) (q2 (q8.run (q11.run (q16.run
        (q23.run i))))) (MonoidAlgebra K G)) _ (@HMul.hMul (Matrix (q2 (q8.run (q11.run (q16.run (q23.run i))))) (q2 (q8.run (q11.run (q16.run (q23.run i))))) (MonoidAlgebra K G)) (Matrix (q2 (q8.run (q11.run (q16.run (q23.run i))))) (q2
        (q8.run (q11.run (q16.run (q23.run i))))) (MonoidAlgebra K G)) (Matrix (q2 (q8.run (q11.run (q16.run (q23.run i))))) (q2 (q8.run (q11.run (q16.run (q23.run i))))) (MonoidAlgebra K G)) _ P (@Matrix.diagonal (q2 (q8.run (q11.run
        (q16.run (q23.run i))))) (MonoidAlgebra K G) _ _ (fun (x49 : q2 (q8.run (q11.run (q16.run (q23.run i))))) => @ite (MonoidAlgebra K G) (q24 i x49) (Classical.propDecidable (q24 i x49)) 1 0))) Q)) (@Eq (Matrix (q2 (q8.run (q11.run
        (q16.run (q23.run i))))) (q2 (q8.run (q11.run (q16.run (q23.run i))))) (MonoidAlgebra K G)) (@Matrix.diagonal (q2 (q8.run (q11.run (q16.run (q23.run i))))) (MonoidAlgebra K G) _ _ (fun (x49 : q2 (q8.run (q11.run (q16.run
        (q23.run i))))) => @ite (MonoidAlgebra K G) (q24 i x49) (Classical.propDecidable (q24 i x49)) 1 0)) (@HMul.hMul (Matrix (q2 (q8.run (q11.run (q16.run (q23.run i))))) (q2 (q8.run (q11.run (q16.run (q23.run i))))) (MonoidAlgebra K G))
        (Matrix (q2 (q8.run (q11.run (q16.run (q23.run i))))) (q2 (q8.run (q11.run (q16.run (q23.run i))))) (MonoidAlgebra K G)) (Matrix (q2 (q8.run (q11.run (q16.run (q23.run i))))) (q2 (q8.run (q11.run (q16.run (q23.run i)))))
        (MonoidAlgebra K G)) _ (@HMul.hMul (Matrix (q2 (q8.run (q11.run (q16.run (q23.run i))))) (q2 (q8.run (q11.run (q16.run (q23.run i))))) (MonoidAlgebra K G)) (Matrix (q2 (q8.run (q11.run (q16.run (q23.run i))))) (q2 (q8.run (q11.run
        (q16.run (q23.run i))))) (MonoidAlgebra K G)) (Matrix (q2 (q8.run (q11.run (q16.run (q23.run i))))) (q2 (q8.run (q11.run (q16.run (q23.run i))))) (MonoidAlgebra K G)) _ Q (@Matrix.diagonal (q2 (q8.run (q11.run (q16.run
        (q23.run i))))) (MonoidAlgebra K G) _ _ (fun (x49 : q2 (q8.run (q11.run (q16.run (q23.run i))))) => @ite (MonoidAlgebra K G) (g x49) (Classical.propDecidable (g x49)) 1 0))) P))))))))))))) q29 q189 :) :);
        have q192 := (@Transfer.tr_ex q16.stage (IPred S) (fun i => q2 (q8.run (q11.run (q16.run i))) → Prop) (fun (f' : Obj.El (IPred S)) => ∃ (g : Obj.El (IPred S)) (r : Obj.El (IPred S)), (f' = f ∨ f' = Transfer.Prog.read
        ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) => ρ.1.2 → Prop) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (i : ρ.1.2) => ¬ρ.2 i) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => ρ.2 → Prop) (IPred S) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q4 Transfer.Prog.empty S) f) (IPred S) q187) ∧ mask r = HAdd.hAdd (α := Op S K G)
        (mask f') (mask g) ∧ HMul.hMul (α := Op S K G) (mask f') (mask g) = OfNat.ofNat (nat_lit 0) ∧ ∃ (P : Op S K G) (Q : Op S K G), Pure P ∧ Binary P ∧ Pure Q ∧ Binary Q ∧ mask g = P * mask f' * Q ∧ mask f' = Q * mask g * P) (fun
        (i : ShelfModel.Sample) => fun (f' : q2 (q8.run (q11.run (q16.run i))) → Prop) => @Exists (q2 (q8.run (q11.run (q16.run i))) → Prop) (fun (g : q2 (q8.run (q11.run (q16.run i))) → Prop) => @Exists (q2 (q8.run (q11.run
        (q16.run i))) → Prop) (fun (r : q2 (q8.run (q11.run (q16.run i))) → Prop) => @And (f' = q9 (q11.run (q16.run i)) ∨ f' = fun i_1 => ¬q9 (q11.run (q16.run i)) i_1) (@And (@Eq (Matrix (q2 (q8.run (q11.run (q16.run i)))) (q2 (q8.run
        (q11.run (q16.run i)))) (MonoidAlgebra K G)) (@Matrix.diagonal (q2 (q8.run (q11.run (q16.run i)))) (MonoidAlgebra K G) _ _ (fun (x40 : q2 (q8.run (q11.run (q16.run i)))) => @ite (MonoidAlgebra K G) (r x40) (Classical.propDecidable
        (r x40)) 1 0)) (@HAdd.hAdd (Matrix (q2 (q8.run (q11.run (q16.run i)))) (q2 (q8.run (q11.run (q16.run i)))) (MonoidAlgebra K G)) (Matrix (q2 (q8.run (q11.run (q16.run i)))) (q2 (q8.run (q11.run (q16.run i)))) (MonoidAlgebra K G))
        (Matrix (q2 (q8.run (q11.run (q16.run i)))) (q2 (q8.run (q11.run (q16.run i)))) (MonoidAlgebra K G)) _ (@Matrix.diagonal (q2 (q8.run (q11.run (q16.run i)))) (MonoidAlgebra K G) _ _ (fun (x40 : q2 (q8.run (q11.run (q16.run i)))) =>
        @ite (MonoidAlgebra K G) (f' x40) (Classical.propDecidable (f' x40)) 1 0)) (@Matrix.diagonal (q2 (q8.run (q11.run (q16.run i)))) (MonoidAlgebra K G) _ _ (fun (x40 : q2 (q8.run (q11.run (q16.run i)))) => @ite (MonoidAlgebra K G)
        (g x40) (Classical.propDecidable (g x40)) 1 0)))) (@And (@Eq (Matrix (q2 (q8.run (q11.run (q16.run i)))) (q2 (q8.run (q11.run (q16.run i)))) (MonoidAlgebra K G)) (@HMul.hMul (Matrix (q2 (q8.run (q11.run (q16.run i)))) (q2 (q8.run
        (q11.run (q16.run i)))) (MonoidAlgebra K G)) (Matrix (q2 (q8.run (q11.run (q16.run i)))) (q2 (q8.run (q11.run (q16.run i)))) (MonoidAlgebra K G)) (Matrix (q2 (q8.run (q11.run (q16.run i)))) (q2 (q8.run (q11.run (q16.run i))))
        (MonoidAlgebra K G)) _ (@Matrix.diagonal (q2 (q8.run (q11.run (q16.run i)))) (MonoidAlgebra K G) _ _ (fun (x40 : q2 (q8.run (q11.run (q16.run i)))) => @ite (MonoidAlgebra K G) (f' x40) (Classical.propDecidable (f' x40)) 1 0))
        (@Matrix.diagonal (q2 (q8.run (q11.run (q16.run i)))) (MonoidAlgebra K G) _ _ (fun (x40 : q2 (q8.run (q11.run (q16.run i)))) => @ite (MonoidAlgebra K G) (g x40) (Classical.propDecidable (g x40)) 1 0))) 0) (@Exists (Matrix (q2
        (q8.run (q11.run (q16.run i)))) (q2 (q8.run (q11.run (q16.run i)))) (MonoidAlgebra K G)) (fun (P : Matrix (q2 (q8.run (q11.run (q16.run i)))) (q2 (q8.run (q11.run (q16.run i)))) (MonoidAlgebra K G)) => @Exists (Matrix (q2 (q8.run
        (q11.run (q16.run i)))) (q2 (q8.run (q11.run (q16.run i)))) (MonoidAlgebra K G)) (fun (Q : Matrix (q2 (q8.run (q11.run (q16.run i)))) (q2 (q8.run (q11.run (q16.run i)))) (MonoidAlgebra K G)) => @And (∀ (x42 : q2 (q8.run (q11.run
        (q16.run i)))), ∀ (j : q2 (q8.run (q11.run (q16.run i)))), ∀ (x44 : G), (DFunLike.coe (P x42 j).coeff x44 ≠ 0) → @Membership.mem G (Set G) _ ({1}) x44) (@And (∀ (i_1 j : q2 (q8.run (q11.run (q16.run i)))) (g : G), DFunLike.coe
        (P i_1 j).coeff g = 0 ∨ DFunLike.coe (P i_1 j).coeff g = 1) (@And (∀ (x42 : q2 (q8.run (q11.run (q16.run i)))), ∀ (j : q2 (q8.run (q11.run (q16.run i)))), ∀ (x44 : G), (DFunLike.coe (Q x42 j).coeff x44 ≠ 0) → @Membership.mem G
        (Set G) _ ({1}) x44) (@And (∀ (i_1 j : q2 (q8.run (q11.run (q16.run i)))) (g : G), DFunLike.coe (Q i_1 j).coeff g = 0 ∨ DFunLike.coe (Q i_1 j).coeff g = 1) (@And (@Eq (Matrix (q2 (q8.run (q11.run (q16.run i)))) (q2 (q8.run (q11.run
        (q16.run i)))) (MonoidAlgebra K G)) (@Matrix.diagonal (q2 (q8.run (q11.run (q16.run i)))) (MonoidAlgebra K G) _ _ (fun (x42 : q2 (q8.run (q11.run (q16.run i)))) => @ite (MonoidAlgebra K G) (g x42) (Classical.propDecidable
        (g x42)) 1 0)) (@HMul.hMul (Matrix (q2 (q8.run (q11.run (q16.run i)))) (q2 (q8.run (q11.run (q16.run i)))) (MonoidAlgebra K G)) (Matrix (q2 (q8.run (q11.run (q16.run i)))) (q2 (q8.run (q11.run (q16.run i)))) (MonoidAlgebra K G))
        (Matrix (q2 (q8.run (q11.run (q16.run i)))) (q2 (q8.run (q11.run (q16.run i)))) (MonoidAlgebra K G)) _ (@HMul.hMul (Matrix (q2 (q8.run (q11.run (q16.run i)))) (q2 (q8.run (q11.run (q16.run i)))) (MonoidAlgebra K G)) (Matrix (q2
        (q8.run (q11.run (q16.run i)))) (q2 (q8.run (q11.run (q16.run i)))) (MonoidAlgebra K G)) (Matrix (q2 (q8.run (q11.run (q16.run i)))) (q2 (q8.run (q11.run (q16.run i)))) (MonoidAlgebra K G)) _ P (@Matrix.diagonal (q2 (q8.run (q11.run
        (q16.run i)))) (MonoidAlgebra K G) _ _ (fun (x42 : q2 (q8.run (q11.run (q16.run i)))) => @ite (MonoidAlgebra K G) (f' x42) (Classical.propDecidable (f' x42)) 1 0))) Q)) (@Eq (Matrix (q2 (q8.run (q11.run (q16.run i)))) (q2 (q8.run
        (q11.run (q16.run i)))) (MonoidAlgebra K G)) (@Matrix.diagonal (q2 (q8.run (q11.run (q16.run i)))) (MonoidAlgebra K G) _ _ (fun (x42 : q2 (q8.run (q11.run (q16.run i)))) => @ite (MonoidAlgebra K G) (f' x42) (Classical.propDecidable
        (f' x42)) 1 0)) (@HMul.hMul (Matrix (q2 (q8.run (q11.run (q16.run i)))) (q2 (q8.run (q11.run (q16.run i)))) (MonoidAlgebra K G)) (Matrix (q2 (q8.run (q11.run (q16.run i)))) (q2 (q8.run (q11.run (q16.run i)))) (MonoidAlgebra K G))
        (Matrix (q2 (q8.run (q11.run (q16.run i)))) (q2 (q8.run (q11.run (q16.run i)))) (MonoidAlgebra K G)) _ (@HMul.hMul (Matrix (q2 (q8.run (q11.run (q16.run i)))) (q2 (q8.run (q11.run (q16.run i)))) (MonoidAlgebra K G)) (Matrix (q2
        (q8.run (q11.run (q16.run i)))) (q2 (q8.run (q11.run (q16.run i)))) (MonoidAlgebra K G)) (Matrix (q2 (q8.run (q11.run (q16.run i)))) (q2 (q8.run (q11.run (q16.run i)))) (MonoidAlgebra K G)) _ Q (@Matrix.diagonal (q2 (q8.run (q11.run
        (q16.run i)))) (MonoidAlgebra K G) _ _ (fun (x42 : q2 (q8.run (q11.run (q16.run i)))) => @ite (MonoidAlgebra K G) (g x42) (Classical.propDecidable (g x42)) 1 0))) P)))))))))))))) q21 q191 :); have q195 := (fun
        (q193 : ShelfModel.Sample) => @q0 (q2 (q8.run (q11.run (q16.run q193)))) (q9 (q11.run (q16.run q193))) (q12 (q16.run q193)) (q17 q193) :); (Transfer.doneBase q16.stage _ (Transfer.finish _ _ q192 q195) :) :); (Transfer.discharge _ _
        (FintObj S) _ _ q15 q197 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q1 q4 _ S q2 q3 q8))) q198 :) :); (Transfer.discharge _ _ (IPred S) _ _ q7 q200 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q201 :)
      exact Transfer.doneClose _ _ q203); rename_i qi3; clear S qi3 mask_double f; intro S f capture capture)
  classical
  obtain ⟨f', e, h0, h⟩ := disj_perm' f
  let P : Matrix _ _ (MonoidAlgebra K G) := .of fun i j => if e i = j then 1 else 0
  let Q : Matrix _ _ (MonoidAlgebra K G) := .of fun i j => if e.symm i = j then 1 else 0
  refine ⟨f', f' ∘ e, fun i => f' i ∨ f' (e i), h0, ?_, ?_, P, Q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.diagonal_add]
    congr 1; funext i
    by_cases hi : f' i <;> simp [hi, h i]
  · rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
    congr 1; funext i
    by_cases hi : f' i <;> simp [hi, h i]
  · intro i j g
    by_cases hg : g = 1
    · simp [hg]
    simp [P]
    split_ifs <;> simp [MonoidAlgebra.one_def, Ne.symm hg]
  · intro i j g
    simp [P]
    split_ifs <;> simp [MonoidAlgebra.one_def, Finsupp.single_apply]
    exact (Classical.em _).symm

  · intro i j g
    by_cases hg : g = 1
    · simp [hg]
    simp [Q]
    split_ifs <;> simp [MonoidAlgebra.one_def, Ne.symm hg]
  · intro i j g
    simp [Q]
    split_ifs <;> simp [MonoidAlgebra.one_def, Finsupp.single_apply]
    exact (Classical.em _).symm
  · rw [mul_assoc]
    ext i j : 1
    rw [Matrix.mul_apply]
    simp only [P,Q,Matrix.of_apply,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    simp [Matrix.diagonal_apply]
  · rw [mul_assoc]
    ext i j : 1
    rw [Matrix.mul_apply]
    simp only [P,Q,Matrix.of_apply,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    simp [Matrix.diagonal_apply]


end Op

open Op OAI.NumberTheory.HeckeWeil.AR Stage Obj
variable {S : NSA.Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]
variable {C : Stage} {V : C.Obj}

structure SpecAction (n : ℕˢ) (act : Op S K G → (V ⟶ₒ V)) : Prop where
  add {A B} : A.Rat n → B.Rat n → act (A+B) = act A + act B
  mul {A B} : A.Rat n → B.Rat n → act (A*B) = act A * act B
  one : act 1 = 1

/-- Spectator rank formula. -/
structure SpecRank (n : ℕˢ) (act : Op S K G → (V ⟶ₒ V)) : Prop extends SpecAction n act where
  range {A} : A.Rat n → A.Pure → len (act A).range = V.vol * A.rank

namespace SpecAction

def Stable (n : ℕˢ) (act : Op S K G → (V ⟶ₒ V)) (X : V.Cut) : Prop :=
  ∀ ⦃A⦄, A.Rat n → A.Pure → (act A).map X ≤ X

variable {n : ℕˢ} {act : Op S K G → (V ⟶ₒ V)} (h : SpecAction n act)


variable [NumberField K]
include h

theorem zero : act 0 = 0 := by
  have e := h.add rat_zero rat_zero
  simpa using e.symm

variable {X : V.Cut} (hx : Stable n act X)
include hx

private theorem len_mask_add (f g : IPred S) (hfg : mask f * (mask g : Op S K G) = 0) :
    len ((act (mask f + mask g)).map X) =
      len ((act (mask f)).map X) + len ((act (mask g)).map X) := by
  have hf : (mask f : Op S K G).Rat n := (good_mask f).rat
  have hg : (mask g : Op S K G).Rat n := (good_mask g).rat
  rw [h.add hf hg]
  apply Hom.len_add_map
  · rw [← h.mul hf hf, mask_idem]
  · rw [← h.mul hf hg, hfg, h.zero]
  · rw [← h.mul hg hf, (mask_commute g f).eq, hfg, h.zero]
  · exact hx hf (pure_mask f)

variable [Fits S n]

private theorem sandwich {A P Q : Op S K G}
    (ha : A.Rat n) (hp : P.Rat n) (hq : Q.Rat n) (hq' : Q.Pure) :
    len ((act (P*A*Q)).map X) ≤ len ((act A).map X) := by
  rw [h.mul (hp.mul ha) hq, h.mul hp ha, Hom.mul_map, Hom.mul_map]
  exact (Hom.len_map_le ..).trans (len_mono ((act A).map_mono (hx hq hq')))



variable [Nonempty S]

private theorem discrepancy_double (f : IPred S) :
    let d (A : Op S K G) := len ((act A).map X) - len X * A.rank
    ∃ r : IPred S, |d (mask r)| = |d (mask f)| * 2 := by
  intro d
  have hadd (f g : IPred S) (hfg : mask f * (mask g : Op S K G) = 0) :
      d (mask f + mask g) = d (mask f) + d (mask g) := by
    unfold d
    rw [h.len_mask_add hx f g hfg, mask_rank_add _ _ hfg]
    ring
  obtain ⟨f', g, r, he, hr, hfg, P,Q,hp',hpb,hq',hqb,hg,hf'⟩ := mask_double (K:=K) (G:=G) f
  have hp : P.Rat n := (hpb.good hp'.supp).rat
  have hq : Q.Rat n := (hqb.good hq'.supp).rat

  have hsame : d (mask g) = d (mask f') := by
    unfold d
    congr 1
    · apply le_antisymm
      · rw [hg]
        exact h.sandwich hx (good_mask _).rat hp hq hq'
      · rw [hf']
        exact h.sandwich hx (good_mask _).rat hq hp hp'
    congr 1
    apply le_antisymm
    · rw [hg]
      exact ((hp'.mul (pure_mask _)).rank_mul_le_left hq').trans
        (hp'.rank_mul_le_right (pure_mask _))
    · rw [hf']
      exact ((hq'.mul (pure_mask _)).rank_mul_le_left hp').trans
        (hq'.rank_mul_le_right (pure_mask _))
  have hcompl : |d (mask f')| = |d (mask f)| := by
    rcases he with rfl|he
    · rfl
    have hcompl : mask f * (mask f' : Op S K G) = 0 := by
      rw [he, mask_mul, ← mask_false]
      congr 1; (suffices q0 : ∀ {S : Type} (f : S → Prop), (fun i => f i ∧ (fun i => ¬f i) i) = fun x => False from (by
                   set_option backward.isDefEq.respectTransparency false in
                   let q4 := GermKit.U.standard Type
                   let q26 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) f
                   have q44 := fun (q27 : ShelfModel.Stage) => have q42 := (fun (q28 : ShelfModel.Sample → Type) (q29 : Rep q27 S q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q28
                     (@Transfer.Prog.models_empty q27) q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q30 (@Transfer.tr_std q27 Type Prop) :); have q32 := (Transfer.Prog.rep_readType _
                     (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :); have q41 := (fun (q33 : Reidx q27) (q34 : (i : ShelfModel.Sample) → q28 (q33.run i) → Prop) (q35 : Rep q33.stage f q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ =>
                     Type) q4 _ S _ (fun i => q28 (q33.run i)) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx q29 q33) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q36
                     (@Transfer.tr_std q33.stage Type Prop) :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred S) _ f _ q34 q36 q35 :);
                     have q40 := (@Transfer.Prog.fits q33.stage ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (fun ρ i => ¬ρ.2 i) q26 (IPred S) (fun i => ⟨⟨PUnit.unit, q28 (q33.run i)⟩, q34 i⟩) q39 q38 :);
                     (Transfer.doneBase q33.stage _ q40 :) :); (Transfer.discharge _ _ (IPred S) _ _ q32 q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27 (Type 1) Type) q42 :)
                   have q45 := Transfer.doneClose _ _ q44
                   let q46 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (fun ρ i => ¬ρ.2 i) q26 (IPred S) q45
                   have q57 := fun (q11 : ShelfModel.Stage) => have q55 := (fun (q12 : ShelfModel.Sample → Type) (q13 : Rep q11 S q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q12
                     (@Transfer.Prog.models_empty q11) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q14 (@Transfer.tr_std q11 Type Prop) :); have q16 := (Transfer.Prog.rep_readType _
                     (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q54 := (fun (q17 : Reidx q11) (q18 : (i : ShelfModel.Sample) → q12 (q17.run i) → Prop) (q19 : Rep q17.stage f q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ =>
                     Type) q4 _ S _ (fun i => q12 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q13 q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q20
                     (@Transfer.tr_std q17.stage Type Prop) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q53 := (fun (q23 : Reidx q17.stage) (q24 : (i : ShelfModel.Sample) → q12 (q17.run
                     (q23.run i)) → Prop) (q25 : Rep q23.stage q46 q24) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q12 (q17.run (q23.run i))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx
                     (Rep.reidx q13 q17) q23) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred S) _ f _ (fun i => q18 (q23.run i)) q47 (Rep.reidx q19 q23) :); have q49 := (Transfer.Prog.models_push _ (fun ρ =>
                     ρ.1.2 → Prop) (IPred S) _ q46 _ q24 q48 q25 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q47 (@Transfer.tr_std q23.stage Type Prop) :);
                     have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q50 :); have q52 := (@Transfer.Prog.fits q23.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 → Prop)
                     (fun ρ i => ρ.1.2 i ∧ ρ.2 i) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (IPred S) q26 q46) (IPred S) (fun i => ⟨⟨⟨PUnit.unit, q12 (q17.run (q23.run i))⟩, q18
                     (q23.run i)⟩, q24 i⟩) q49 q51 :); (Transfer.doneBase q23.stage _ q52 :) :); (Transfer.discharge _ _ (IPred S) _ _ q22 q53 :) :); (Transfer.discharge _ _ (IPred S) _ _ q16 q54 :) :);
                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 (Type 1) Type) q55 :)
                   have q72 := fun (q63 : ShelfModel.Stage) => have q70 := (fun (q64 : ShelfModel.Sample → Type) (q65 : Rep q63 S q64) => have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q64
                     (@Transfer.Prog.models_empty q63) q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q66 (@Transfer.tr_std q63 Type Prop) :); have q68 := (Transfer.Prog.rep_readType _
                     (fun ρ => ρ.1.2 → ρ.2) _ _ q67 :); have q69 := (@Transfer.Prog.fits q63 ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (fun ρ x => False) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) (IPred S)
                     (fun i => ⟨PUnit.unit, q64 i⟩) q66 q68 :); (Transfer.doneBase q63 _ q69 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q63 (Type 1) Type) q70 :)
                   have q80 := fun (q1 : ShelfModel.Stage) => have q78 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                     have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q5 (@Transfer.tr_std q1 Type Prop) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :);
                     have q77 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → Prop) (q10 : Rep q8.stage f q9) => have q58 := (Transfer.Prog.rep_read _ _ _ _ _ q45 _ (@Transfer.Prog.models_push _ _ _ _ _ f _ q9
                     (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ S q2 q3 q8)) q10) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q8.run i))
                     (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred S) _ f _ q9 q59 q10 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop)
                     (IPred S) _ q46 _ (fun i i_1 => ¬q9 i i_1) q60 q58 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q57) _ q61 :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _
                     (Transfer.doneClose _ _ q72) _ q59 :); have q75 := (fun (q74 : ShelfModel.Sample) => @q0 (q2 (q8.run q74)) (q9 q74) :); have q76 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q62 q73) q75 :);
                     (Transfer.doneBase q8.stage _ q76 :) :); (Transfer.discharge _ _ (IPred S) _ _ q7 q77 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q78 :)
                   exact Transfer.doneClose _ _ q80); rename_i qc3 _ qc1 qc0; clear S qc3 act h hx qc1 qc0 discrepancy_double f d hadd f' g r hr hfg P Q hp' hpb hq' hqb hg hf' hp hq hsame he; intro S f); simp
    have hone : (1 : Op S K G) = mask f + mask f' := by
      rw [← mask_true, he]
      (suffices q0 : ∀ {x39 : Type}, ∀ (capture : DecidableEq x39), ∀ (x41 : x39 → Prop), @Eq (Matrix x39 x39 (MonoidAlgebra K G)) (@Matrix.diagonal x39 (MonoidAlgebra K G) _ _ (fun (i : x39) => @ite (MonoidAlgebra K G) ((fun x => True) i)
         (Classical.propDecidable ((fun x => True) i)) 1 0)) (@HAdd.hAdd (Matrix x39 x39 (MonoidAlgebra K G)) (Matrix x39 x39 (MonoidAlgebra K G)) (Matrix x39 x39 (MonoidAlgebra K G)) (@instHAdd (Matrix x39 x39 (MonoidAlgebra K G))
         (@Matrix.add x39 x39 (MonoidAlgebra K G) (@AddCommMagma.toAdd (MonoidAlgebra K G) (@AddCommSemigroup.toAddCommMagma (MonoidAlgebra K G) (@AddCommMonoid.toAddCommSemigroup (MonoidAlgebra K G) (@Semiring.toAddCommMonoid
         (MonoidAlgebra K G) (@Ring.toSemiring (MonoidAlgebra K G) _))))))) (@Matrix.diagonal x39 (MonoidAlgebra K G) _ _ (fun (i : x39) => @ite (MonoidAlgebra K G) (x41 i) (Classical.propDecidable (x41 i)) 1 0)) (@Matrix.diagonal x39
         (MonoidAlgebra K G) _ _ (fun (i : x39) => @ite (MonoidAlgebra K G) ((fun i => ¬x41 i) i) (Classical.propDecidable ((fun i => ¬x41 i) i)) 1 0))) from (by
          set_option backward.isDefEq.respectTransparency false in
          rename_i qi1 qi2 qi3 _ _ _
          let q4 := GermKit.U.standard Type
          let q14 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S
          have q24 := fun (q15 : ShelfModel.Stage) => have q22 := (fun (q16 : ShelfModel.Sample → Type) (q17 : Rep q15 S q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q16 (@Transfer.Prog.models_empty q15) q17 :);
            have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q18 (@Transfer.tr_std q15 Type Prop) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :);
            have q21 := (@Transfer.Prog.fits q15 ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (fun ρ x => True) q14 (IPred S) (fun i => ⟨PUnit.unit, q16 i⟩) q18 q20 :); (Transfer.doneBase q15 _ q21 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 (Type 1) Type) q22 :)
          have q25 := Transfer.doneClose _ _ q24
          let q26 := Transfer.Prog.read ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (fun ρ x => True) q14 (IPred S) q25
          let q31 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred S) q14 f
          have q49 := fun (q32 : ShelfModel.Stage) => have q47 := (fun (q33 : ShelfModel.Sample → Type) (q34 : Rep q32 S q33) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q33 (@Transfer.Prog.models_empty q32) q34 :);
            have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q35 (@Transfer.tr_std q32 Type Prop) :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q36 :); have q46 := (fun
            (q38 : Reidx q32) (q39 : (i : ShelfModel.Sample) → q33 (q38.run i) → Prop) (q40 : Rep q38.stage f q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q33 (q38.run i))
            (@Transfer.Prog.models_empty q38.stage) (Rep.reidx q34 q38) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred S) _ f _ q39 q41 q40 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
            (fixed Prop) _ (fun i => Prop) q41 (@Transfer.tr_std q38.stage Type Prop) :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q43 :); have q45 := (@Transfer.Prog.fits q38.stage
            ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (fun ρ i => ¬ρ.2 i) q31 (IPred S) (fun i => ⟨⟨PUnit.unit, q33 (q38.run i)⟩, q39 i⟩) q42 q44 :); (Transfer.doneBase q38.stage _ q45 :) :);
            (Transfer.discharge _ _ (IPred S) _ _ q37 q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 (Type 1) Type) q47 :)
          have q50 := Transfer.doneClose _ _ q49
          let q51 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (fun ρ i => ¬ρ.2 i) q31 (IPred S) q50
          let q52 : (Op S K G) := mask q51
          have q53 := @HMatrix.instAddEl._proof_1 S S (MonoidAlgebra K G) MonoidAlgebra.ring.toAddCommSemigroup.toAddCommMagma.toAdd (mask f) q52
          let q56 := HMatrix S S (MonoidAlgebra K G)
          let q57 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 q14 S
          have q71 := fun (q1 : ShelfModel.Stage) => have q69 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q67 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → DecidableEq (q2 (q5.run i))) (q7 : Rep q5.stage
            (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q5.run i))) idxDec q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage)
            (Rep.reidx q3 q5) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q8 (@Transfer.tr_std q5.stage Type Prop) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ =>
            ρ.1.2 → ρ.2) _ _ q9 :); have q66 := (fun (q11 : Reidx q5.stage) (q12 : (i : ShelfModel.Sample) → q2 (q5.run (q11.run i)) → Prop) (q13 : Rep q11.stage f q12) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _
            (fun i => q2 (q5.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q5) q11) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ (fun i => q6
            (q11.run i)) q27 (Rep.reidx q7 q11) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred S) _ q26 _ (fun i x => True) q28 (Transfer.Prog.rep_read _ _ _ _ _ q25 _ q27) :);
            have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@mask._proof_1 S K G qi1 qi2 qi3 q26) _ q29 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@mask._proof_1 S K G qi1 qi2 qi3 f) _
            (@Transfer.Prog.models_push _ _ _ _ _ f _ q12 q28 q13) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q11.run i))) q27 (Rep.reidx (Rep.reidx q3 q5) q11) :);
            have q58 := (@Transfer.Prog.models_push q11.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) q56 q57 (mask f) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q11.run i))⟩, q2 (q5.run (q11.run i))⟩)
            (fun (i : ShelfModel.Sample) => @Matrix.diagonal (q2 (q5.run (q11.run i))) (MonoidAlgebra K G) _ _ (fun (x72 : q2 (q5.run (q11.run i))) => @ite (MonoidAlgebra K G) (q12 i x72) (Classical.propDecidable
            (q12 i x72)) 1 0)) q55 q54 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (@mask._proof_1 S K G qi1 qi2 qi3 q51) _ (@Transfer.Prog.models_push _ _ _ _ _ q51 _ _ q28 (@Transfer.Prog.rep_read _ _ _ _ q31 _ q50 _
            (@Transfer.Prog.models_push _ _ _ _ q14 f _ q12 q27 q13))) :); have q60 := (@Transfer.Prog.models_push q11.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.2 ρ.1.2
            (MonoidAlgebra K G)) q56 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) q56 q57 (mask f)) q52 (fun (i : ShelfModel.Sample) => @Sigma.mk
            ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) (⟨⟨PUnit.unit, q2 (q5.run (q11.run i))⟩, q2 (q5.run (q11.run i))⟩) (@Matrix.diagonal (q2 (q5.run (q11.run i))) (MonoidAlgebra K G) _ _ (fun
            (x74 : q2 (q5.run (q11.run i))) => @ite (MonoidAlgebra K G) (q12 i x74) (Classical.propDecidable (q12 i x74)) 1 0))) (fun (i : ShelfModel.Sample) => @Matrix.diagonal (q2 (q5.run (q11.run i))) (MonoidAlgebra K G) _ _ (fun
            (x74 : q2 (q5.run (q11.run i))) => @ite (MonoidAlgebra K G) (¬q12 i x74) (Classical.propDecidable ¬q12 i x74) 1 0)) q58 q59 :); have q61 := (Transfer.tr_eq _ _ (mask q26) _ _ _ q30
            (Transfer.Prog.rep_read _ _ _ _ _ q53 _ q60) :); have q64 := (fun (q62 : ShelfModel.Sample) => @q0 (q2 (q5.run (q11.run q62))) (q6 (q11.run q62)) (q12 q62) :); (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q61 q64) :) :);
            (Transfer.discharge _ _ (IPred S) _ _ q10 q66 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ S _ q2
            (@Transfer.Prog.models_empty q1) q3)) q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q69 :)
          exact Transfer.doneClose _ _ q71); rename_i qc3 _ qc1 qc0; clear S qc3 act h hx qc1 qc0 discrepancy_double f d hadd f' g r hr hfg P Q hp' hpb hq' hqb hg hf' hp hq hsame he hcompl; intro S capture f)
      rw [Matrix.diagonal_add]
      congr 1; funext i; by_cases hi : f i <;> simp [hi]
    have hd : d (mask f') = - d (mask f) := by
      rw [eq_neg_iff_add_eq_zero, add_comm, ← hadd f f' hcompl, ← hone]
      simp [d,h.one]
    rw [hd, abs_neg]
  use r
  rw [hr, hadd _ _ hfg, hsame, ← mul_two, abs_mul, hcompl,
    abs_of_pos (by norm_num : (0:ℝ)<2)]


theorem mask_formula (f : IPred S) :
    len ((act (mask f)).map X) = len X * (mask f : Op S K G).rank := by
  let d (f : IPred S) := |len ((act (mask f)).map X) - len X * (mask f : Op S K G).rank|
  have hbd : BddAbove (Set.range d) := by
    use len X
    rintro _ ⟨g,rfl⟩
    unfold d
    apply abs_sub_le_iff.mpr
    constructor
    · exact (sub_le_self _ (mul_nonneg X.len_nonneg (rank_nonneg _))).trans
        (Hom.len_map_le ..)
    · exact (sub_le_self _ (Cut.len_nonneg _)).trans
        (mul_le_of_le_one_right X.len_nonneg (rank_le_one _))
  let : Nonempty (IPred S).El := ⟨f⟩
  have hhalf : iSup d ≤ iSup d / 2 := by
    refine ciSup_le fun g => ?_
    obtain ⟨r, hr : d r = d g * 2⟩ := h.discrepancy_double hx g
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2), ← hr]
    exact le_ciSup hbd r
  have hz : d f ≤ 0 := (le_ciSup hbd f).trans (by linarith only [hhalf])
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hz)

end SpecAction

namespace SpecRank

variable [NumberField K] [Nonempty S] {n : ℕˢ} [Fits S n] {act : Op S K G → (V ⟶ₒ V)}
  (h : SpecRank n act) {X : V.Cut} (hx : SpecAction.Stable n act X)
include h hx

/-- Rank formula inside any invariant cut. -/
theorem len_map {T : Op S K G} (ht : T.Rat n) (ht' : T.Pure) :
    len ((act T).map X) = len X * T.rank ∧
      len (X ⊓ (act T).range) = len X * T.rank := by
  have lower : len X * T.rank ≤ len ((act T).map X) := by
    obtain ⟨f,hf,hf'⟩ := exists_mul_mask T
    have hfm : (mask f : Op S K G).Rat n := (good_mask f).rat
    have inj : len ((act T).map (act (mask f)).range) = len (act (mask f)).range := by
      rw [← Hom.map_top, ← Hom.mul_map, ← h.mul ht hfm, Hom.map_top, Hom.map_top,
        h.range (ht.mul hfm) (ht'.mul (pure_mask _)), h.range hfm (pure_mask _), hf', hf]

    rw [← hf, ← h.mask_formula hx,
      ← Hom.len_map_eq_of_le inj ((act (mask f)).map_le_range X)]
    exact len_mono ((act T).map_mono (hx hfm (pure_mask _)))
  have upper : len (X ⊓ (act T).range) ≤ len X * T.rank := by
    obtain ⟨f,hf,hf'⟩ := exists_mask_mul T
    have hfm : (mask f : Op S K G).Rat n := (good_mask f).rat
    have inj : len ((act (mask f)).map (act T).range) = len (act T).range := by
      rw [← Hom.map_top, ← Hom.mul_map, ← h.mul hfm ht, Hom.map_top, Hom.map_top,
        h.range (hfm.mul ht) ((pure_mask _).mul ht'), h.range ht ht', hf']
    rw [← Hom.len_map_eq_of_le inj inf_le_right, ← hf, ← h.mask_formula hx]
    exact len_mono ((act _).map_mono inf_le_left)
  have mid : len ((act T).map X) ≤ len (X ⊓ (act T).range) :=
    len_mono (le_inf (hx ht ht') ((act T).map_le_range _))
  exact ⟨le_antisymm (mid.trans upper) lower, le_antisymm upper (lower.trans mid)⟩

theorem map_eq_inf [C.Strict] {T : Op S K G} (ht : T.Rat n) (ht' : T.Pure) :
    (act T).map X = X ⊓ (act T).range :=
  eq_of_len_eq (le_inf (hx ht ht') ((act T).map_le_range _))
    ((h.len_map hx ht ht').1.trans (h.len_map hx ht ht').2.symm)

end SpecRank
end OAI.NumberTheory.ShaFiniteness
