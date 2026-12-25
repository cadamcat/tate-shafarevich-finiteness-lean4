-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Gauge.Basic
public import OAI.NumberTheory.ShaFiniteness.Op.Cost

/-!
# Integrality, height and inversion for the gauge matrix
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Gauge

open OAI.NumberTheory.RankCircuits NSA Growth
open Polynomial Finset

section finite

variable {K : Type} [Field K]

lemma binomial_sum {J : ℕ} (i j : Fin J) :
    (∑ b : Fin J, (-1 : K)^(b.val-j.val) * b.val.choose j.val * i.val.choose b.val) =
      if i = j then 1 else 0 := by
  have t : (X : K[X]) ^ i.val =
      ∑ b : Fin J, (X + C (-1 : K)) ^ b.val * C (i.val.choose b.val : K) := by
    rw [Fin.sum_univ_eq_sum_range
      (fun b ↦ (X + C (-1 : K)) ^ b * C (i.val.choose b : K))]
    calc
      (X : K[X]) ^ i.val = ((X + C (-1 : K)) + 1) ^ i.val := by simp
      _ = ∑ b ∈ range (i.val+1), (X + C (-1 : K)) ^ b * C (i.val.choose b : K) := by
        rw [add_pow]
        simp
      _ = _ := by
        refine sum_subset (range_mono i.isLt) ?_
        intro b _ hb
        rw [mem_range, not_lt] at hb
        simp [Nat.choose_eq_zero_of_lt (show i.val < b from hb)]
  have h := congrArg (fun p : K[X] ↦ p.coeff j.val) t.symm
  simpa only [finsetSum_coeff, coeff_mul_C, coeff_X_add_C_pow, coeff_X_pow,
    Fin.val_inj, eq_comm (a := j)] using h

lemma rows_mul_inv {x : K} (hx : x ≠ 0) (J : ℕ) :
    rows x J 0 * inv x J = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  calc
    _ = (∑ b : Fin J, (-1 : K)^(b.val-j.val) * b.val.choose j.val * i.val.choose b.val) *
        (x ^ i.val * x⁻¹ ^ j.val) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro b _
      simp only [rows, inv, Matrix.of_apply, zero_mul, add_zero]
      ring
    _ = _ := by
      rw [binomial_sum]
      split
      · subst j
        rw [← mul_pow, mul_inv_cancel₀ hx, one_pow, one_mul]
      · rw [zero_mul]

lemma norm_choose (m i : ℕ) :
    ‖(m.choose i : ℂ)‖ ≤ Real.exp m := by
  rw [Complex.norm_natCast]
  calc
    _ ≤ 2^m := by exact_mod_cast Nat.choose_le_two_pow m i
    _ ≤ Real.exp 1 ^ m := pow_le_pow_left₀ (by norm_num) (by
      linarith [Real.add_one_le_exp (1 : ℝ)]) _
    _ = _ := by rw [← Real.exp_nat_mul, mul_one]
lemma rows_bound {x : K} (v : Arch K) (hx : ‖v x‖ ≤ Real.exp 1)
    (J r : ℕ) (i j : Fin J) :
    ‖v (rows x J r i j)‖ ≤ Real.exp ((2 * (1+r)) * J) := by
  simp only [rows, Matrix.of_apply, map_mul, map_pow, map_natCast, norm_mul, norm_pow]
  refine le_trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx _)
    (norm_choose ..) (norm_nonneg _) (by positivity)) ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  push_cast
  linarith [show (i.val : ℝ) < J by exact_mod_cast i.isLt]

lemma inv_bound {x : K} {C : ℝ} (v : Arch K) (hc : 0 ≤ C)
    (hx : ‖v x⁻¹‖ ≤ Real.exp C) (J : ℕ) (i j : Fin J) :
    ‖v (inv x J i j)‖ ≤ Real.exp ((1+C) * J) := by
  simp only [inv, Matrix.of_apply, map_mul, map_pow, map_natCast, map_neg, map_one,
    norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  refine le_trans (mul_le_mul (norm_choose ..)
    (pow_le_pow_left₀ (norm_nonneg _) hx _) (by positivity) (by positivity)) ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  have hi : (i.val : ℝ) < J := by exact_mod_cast i.isLt
  have hj : (j.val : ℝ) < J := by exact_mod_cast j.isLt
  linarith [mul_le_mul_of_nonneg_left hj.le hc]

end finite

variable {D : Script} (g : Gauge D)

lemma h_unit (σ : D.Br) (q : Nat.Primes) (v : FinEmb D.K q) : ‖v (g.h σ)‖ = 1 :=
  g.unit q (v.comp (σ⁻¹ : D.Br))

lemma h_ne_zero (σ : D.Br) : g.h σ ≠ 0 := by
  intro he
  have h := g.h_unit σ ⟨2, Nat.prime_two⟩ (Classical.arbitrary _)
  simp [he] at h

lemma h_arch (σ : D.Br) (v : Arch D.K) : ‖v (g.h σ)‖ ≤ Real.exp 1 :=
  g.arch (v.comp (σ⁻¹ : D.Br))

lemma h_integral (σ : D.Br) : IsIntegral ℤ (g.h σ) :=
  integral_of_fin fun q v ↦ (g.h_unit σ q v).le

lemma h_integral_inv (σ : D.Br) : IsIntegral ℤ (g.h σ)⁻¹ := by
  apply integral_of_fin
  intro q v
  rw [map_inv₀, norm_inv, g.h_unit, inv_one]

lemma GB : g.G 0 * g.B = 1 := by
  funext σ
  simp only [G,B,Pi.mul_apply,Pi.one_apply]
  rw [← Op.inflate_mul, ← Op.inflate_one g.port]
  unfold Gmat Bmat
  rw [← Op.ofMatrix_mul, ← Op.ofMatrix_one]
  congr 2
  (suffices q0 : ∀ (capture : ℕ), rows (h g σ) capture 0 * inv (h g σ) capture = 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := HFin g.J
      let q5 := std (h g σ)
      let q6 := Transfer.Prog.push ((_ : PUnit.{1}) × D.K) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => D.K) (fixed D.K) Transfer.Prog.empty q5) g.J
      let q7 := HMatrix q4 q4 D.K
      have q8 := @Gmat._proof_1 D.K D.field g.J q5 (std 0)
      let q9 := Transfer.Prog.read ((_ : (_ : (_ : PUnit.{1}) × D.K) × ℕ) × ℕ) (fun ρ => Matrix (Fin ρ.1.2) (Fin ρ.1.2) D.K) (fun ρ => rows ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × D.K) × ℕ) (fun ρ => ℕ) (fixed ℕ) q6
        (std 0)) q7 q8
      have q10 := @Bmat._proof_1 D.K D.field g.J q5
      let q11 := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × D.K) × ℕ) (fun ρ => Matrix (Fin ρ.2) (Fin ρ.2) D.K) (fun ρ => inv ρ.1.2 ρ.2) q6 q7 q10
      have q12 := @HMatrix.mul._proof_1 q4 q4 q4 D.K Field.toSemifield.toDivisionSemiring.toSemiring (instHIdxHFin g.J) q9 q11
      have q25 := @HMatrix.instOneElOfZero._proof_1 q4 D.K (instHIdxHFin g.J) instMulZeroClassOfSemiring.toZero D.field.toDivisionRing.toAddGroupWithOne.toOne
      have q33 := fun (q1 : ShelfModel.Stage) => have q20 := (Transfer.Prog.models_push _ (fun ρ => D.K) (fixed D.K) _ q5 _ (fun i => h g σ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 D.K (h g σ)) :); have q31 := (fun
        (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 g.J q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q4 _ (fun i => Fin (q2 i)) q15 q14 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => Fin (q2 i)) q16 q14 :);
        have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_1 g.J) _ q13 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q4) _ idxFin _ (fun i => inferInstance) q17 q18 :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ q2 q20 q3 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std 0) _ (fun i => 0) q21 (@Transfer.tr_std q1 ℕ 0) :);
        have q23 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 D.K) q7 _ q9 _ (fun i => rows (h g σ) (q2 i) 0) q19 (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q22) :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.1.1.2 ρ.1.1.2 D.K) q7 _ q11 _ (fun i => inv (h g σ) (q2 i)) q23 (@Transfer.Prog.rep_read q1 _ _ _ q6 q7 q10 _ q21) :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_2 g.J) _ q13 :);
        have q27 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj q4) _ idxDec _ (fun i => inferInstance) q15 q26 :); have q28 := (Transfer.tr_eq _ _ (q9 * q11) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q12 _ q24)
        (Transfer.Prog.rep_read _ _ _ _ _ q25 _ q27) :); have q30 := (Transfer.finish _ _ q28 (fun (q29 : ShelfModel.Sample) => q0 (q2 q29)) :); (Transfer.doneBase q1 _ q30 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q31 :)
      exact Transfer.doneClose _ _ q33); intro capture)
  exact rows_mul_inv (g.h_ne_zero σ) _

lemma BG : g.B * g.G 0 = 1 := by
  funext σ
  simp only [G,B,Pi.mul_apply,Pi.one_apply]
  rw [← Op.inflate_mul, ← Op.inflate_one g.port]
  unfold Gmat Bmat
  rw [← Op.ofMatrix_mul, ← Op.ofMatrix_one]
  congr 2
  (suffices q0 : ∀ (capture : ℕ), inv (h g σ) capture * rows (h g σ) capture 0 = 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := HFin g.J
      let q5 := std (h g σ)
      let q6 := Transfer.Prog.push ((_ : PUnit.{1}) × D.K) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => D.K) (fixed D.K) Transfer.Prog.empty q5) g.J
      let q7 := HMatrix q4 q4 D.K
      have q8 := @Bmat._proof_1 D.K D.field g.J q5
      let q9 := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × D.K) × ℕ) (fun ρ => Matrix (Fin ρ.2) (Fin ρ.2) D.K) (fun ρ => inv ρ.1.2 ρ.2) q6 q7 q8
      have q10 := @Gmat._proof_1 D.K D.field g.J q5 (std 0)
      let q11 := Transfer.Prog.read ((_ : (_ : (_ : PUnit.{1}) × D.K) × ℕ) × ℕ) (fun ρ => Matrix (Fin ρ.1.2) (Fin ρ.1.2) D.K) (fun ρ => rows ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × D.K) × ℕ) (fun ρ => ℕ) (fixed ℕ) q6
        (std 0)) q7 q10
      have q12 := @HMatrix.mul._proof_1 q4 q4 q4 D.K Field.toSemifield.toDivisionSemiring.toSemiring (instHIdxHFin g.J) q9 q11
      have q26 := @HMatrix.instOneElOfZero._proof_1 q4 D.K (instHIdxHFin g.J) instMulZeroClassOfSemiring.toZero D.field.toDivisionRing.toAddGroupWithOne.toOne
      have q34 := fun (q1 : ShelfModel.Stage) => have q22 := (Transfer.Prog.models_push _ (fun ρ => D.K) (fixed D.K) _ q5 _ (fun i => h g σ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 D.K (h g σ)) :); have q32 := (fun
        (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 g.J q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q4 _ (fun i => Fin (q2 i)) q15 q14 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => Fin (q2 i)) q16 q14 :);
        have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_1 g.J) _ q13 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q4) _ idxFin _ (fun i => inferInstance) q17 q18 :);
        have q20 := (Transfer.Prog.rep_read _ _ _ _ _ q8 _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ q5 _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ _)) q3) :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 D.K) q7 _ q9 _ (fun i => inv (h g σ) (q2 i)) q19 q20 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ q2 q22 q3 :);
        have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std 0) _ (fun i => 0) q23 (@Transfer.tr_std q1 ℕ 0) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 D.K) q7 _ q11 _ (fun i => rows
        (h g σ) (q2 i) 0) q21 (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q24) :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_2 g.J) _ q13 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2)
        (DecEqObj q4) _ idxDec _ (fun i => inferInstance) q15 q27 :); have q29 := (Transfer.tr_eq _ _ (q9 * q11) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q12 _ q25) (Transfer.Prog.rep_read _ _ _ _ _ q26 _ q28) :);
        have q31 := (Transfer.finish _ _ q29 (fun (q30 : ShelfModel.Sample) => q0 (q2 q30)) :); (Transfer.doneBase q1 _ q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q32 :)
      exact Transfer.doneClose _ _ q34); intro capture)
  exact mul_eq_one_comm.mpr (rows_mul_inv (g.h_ne_zero σ) _)

lemma Gpure (r : ℕ) : (g.G r).Pure := by
  intro σ
  simp [G, Gmat]

lemma Bpure : g.B.Pure := by
  intro σ
  simp [B, Bmat]

lemma Gintegral (r : ℕ) (σ : D.Br) : (g.G r σ).Integral := by
  rw [G, Op.inflate_integral]
  (suffices q0 : ∀ (capture : ℕ) (i j : Fin capture) (g_1 : Gate), IsIntegral ℤ (DFunLike.coe (Matrix.map (rows (h g σ) capture r) (MonoidAlgebra.single 1) i j).coeff g_1) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := HFin g.J
      let q8 := std (h g σ)
      have q9 := @Gmat._proof_1 D.K D.field g.J q8 (std r)
      let q10 := Transfer.Prog.read ((_ : (_ : (_ : PUnit.{1}) × D.K) × ℕ) × ℕ) (fun ρ => Matrix (Fin ρ.1.2) (Fin ρ.1.2) D.K) (fun ρ => rows ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × D.K) × ℕ) (fun ρ => ℕ) (fixed ℕ)
        (Transfer.Prog.push ((_ : PUnit.{1}) × D.K) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => D.K) (fixed D.K) Transfer.Prog.empty q8) g.J) (std r)) (HMatrix q4 q4 D.K) q9
      have q11 := @Op.ofMatrix._proof_1 q4 D.K Gate D.field Gate.instGroup q10
      have q22 := fun (q1 : ShelfModel.Stage) => have q12 := (Transfer.Prog.models_push _ (fun ρ => D.K) (fixed D.K) _ q8 _ (fun i => h g σ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 D.K (h g σ)) :); have q20 := (fun
        (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 g.J q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q6 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ g.J _ q2 q12 q3 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std r) _ (fun i => r) q13 (@Transfer.tr_std q1 ℕ r) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 D.K)
        (HMatrix q4 q4 D.K) _ q10 _ (fun i => rows (h g σ) (q2 i) r) q7 (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q14) :); have q16 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate))
        (opObj q4 D.K Gate) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q4) (Gmat g.J q8 (std r)) (fun i => ⟨PUnit.unit, Fin (q2 i)⟩) (fun i => Matrix.map (rows (h g σ) (q2 i) r)
        (MonoidAlgebra.single 1)) q7 (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q15) :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.2) (g : Gate), IsIntegral ℤ (DFunLike.coe (ρ.2 i j).coeff g)) _ _ q16 :);
        have q19 := (Transfer.finish (Op.Integral (Gmat g.J q8 (std r))) _ q17 (fun (q18 : ShelfModel.Sample) => q0 (q2 q18)) :); (Transfer.doneBase q1 _ q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q20 :)
      exact Transfer.doneClose _ _ q22); intro capture)
  classical
  intro i j a
  simp only [Matrix.map_apply, MonoidAlgebra.coeff_single]
  rw [Finsupp.single_apply]
  split
  · exact ((g.h_integral σ).pow _).mul (isIntegral_natCast _)
  · exact isIntegral_zero

lemma Bintegral (σ : D.Br) : (g.B σ).Integral := by
  rw [B, Op.inflate_integral]
  (suffices q0 : ∀ (capture : ℕ) (i j : Fin capture) (g_1 : Gate), IsIntegral ℤ (DFunLike.coe (Matrix.map (inv (h g σ) capture) (MonoidAlgebra.single 1) i j).coeff g_1) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := HFin g.J
      let q8 := std (h g σ)
      have q9 := @Bmat._proof_1 D.K D.field g.J q8
      let q10 := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × D.K) × ℕ) (fun ρ => Matrix (Fin ρ.2) (Fin ρ.2) D.K) (fun ρ => inv ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × D.K) (fun ρ => ℕ) (fixed ℕ)
        (Transfer.Prog.push PUnit.{1} (fun ρ => D.K) (fixed D.K) Transfer.Prog.empty q8) g.J) (HMatrix q4 q4 D.K) q9
      have q11 := @Op.ofMatrix._proof_1 q4 D.K Gate D.field Gate.instGroup q10
      have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 g.J q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q6 :);
        have q12 := (Transfer.Prog.rep_read _ _ _ _ _ q9 _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ q8 _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ _)) q3) :);
        have q13 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 D.K) (HMatrix q4 q4 D.K) _ q10 _ (fun i => inv (h g σ) (q2 i)) q7 q12 :); have q14 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2
        (MonoidAlgebra D.K Gate)) (opObj q4 D.K Gate) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q4) (Bmat g.J q8) (fun i => ⟨PUnit.unit, Fin (q2 i)⟩) (fun i => Matrix.map (inv (h g σ)
        (q2 i)) (MonoidAlgebra.single 1)) q7 (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q13) :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.2) (g : Gate), IsIntegral ℤ (DFunLike.coe (ρ.2 i j).coeff g)) _ _ q14 :);
        have q17 := (Transfer.finish (Op.Integral (Bmat g.J q8)) _ q15 (fun (q16 : ShelfModel.Sample) => q0 (q2 q16)) :); (Transfer.doneBase q1 _ q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q18 :)
      exact Transfer.doneClose _ _ q20); intro capture)
  classical
  intro i j a
  simp only [Matrix.map_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  split
  · exact ((isIntegral_one.neg.pow _).mul (isIntegral_natCast _)).mul
      ((g.h_integral_inv σ).pow _)
  · exact isIntegral_zero

lemma Gbdd (r : ℕ) (σ : D.Br) :
    (g.G r σ).Bdd (std (2 * (1+(r : ℝ))) * g.J) := by
  rw [G, Op.inflate_bdd]
  (suffices q0 : ∀ (capture : ℕ) (i j : Fin capture) (g_1 : Gate) (v : Arch D.K), ‖DFunLike.coe v (DFunLike.coe (Matrix.map (rows (h g σ) capture r) (MonoidAlgebra.single 1) i j).coeff g_1)‖ ≤ Real.exp
     (2 * (1 + Nat.cast r) * Nat.cast capture) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := HFin g.J
      let q8 := std (h g σ)
      have q9 := @Gmat._proof_1 D.K D.field g.J q8 (std r)
      let q10 := Transfer.Prog.read ((_ : (_ : (_ : PUnit.{1}) × D.K) × ℕ) × ℕ) (fun ρ => Matrix (Fin ρ.1.2) (Fin ρ.1.2) D.K) (fun ρ => rows ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × D.K) × ℕ) (fun ρ => ℕ) (fixed ℕ)
        (Transfer.Prog.push ((_ : PUnit.{1}) × D.K) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => D.K) (fixed D.K) Transfer.Prog.empty q8) g.J) (std r)) (HMatrix q4 q4 D.K) q9
      have q11 := @Op.ofMatrix._proof_1 q4 D.K Gate D.field Gate.instGroup q10
      have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q18 := @instMulHy._proof_1 ℝ Real.instMul (std (2 * (1 + Nat.cast r))) (hnatCast g.J)
      let q22 : (Hy ℝ) := std (2 * (1 + Nat.cast r)) * hnatCast g.J
      have q29 := fun (q1 : ShelfModel.Stage) => have q12 := (Transfer.Prog.models_push _ (fun ρ => D.K) (fixed D.K) _ q8 _ (fun i => h g σ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 D.K (h g σ)) :);
        have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std (2 * (1 + Nat.cast r))) _ (fun i => 2 * (1 + Nat.cast r)) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ (2 * (1 + Nat.cast r))) :); have q27 := (fun
        (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 g.J q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q6 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ g.J _ q2 q12 q3 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std r) _ (fun i => r) q13 (@Transfer.tr_std q1 ℕ r) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 D.K)
        (HMatrix q4 q4 D.K) _ q10 _ (fun i => rows (h g σ) (q2 i) r) q7 (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q14) :); have q16 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate))
        (opObj q4 D.K Gate) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q4) (Gmat g.J q8 (std r)) (fun i => ⟨PUnit.unit, Fin (q2 i)⟩) (fun i => Matrix.map (rows (h g σ) (q2 i) r)
        (MonoidAlgebra.single 1)) q7 (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q15) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast g.J) _ q5 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ (hnatCast g.J) _ (fun i => Nat.cast (q2 i)) q20 q19 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q22 _ (fun i => 2 * (1 + Nat.cast r) * Nat.cast (q2 i)) q16
        (Transfer.Prog.rep_read _ _ _ _ _ q18 _ q21) :); have q24 := (@Transfer.Prog.tr_readProp q1 ((_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) × ℝ) (fun ρ => ∀ (i j : ρ.1.1.2) (g : Gate)
        (v : Arch D.K), ‖DFunLike.coe v (DFunLike.coe (ρ.1.2 i j).coeff g)‖ ≤ Real.exp ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) (opObj q4 D.K Gate) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q4) (Gmat g.J q8 (std r))) q22) (fun i =>
        ⟨⟨⟨PUnit.unit, Fin (q2 i)⟩, Matrix.map (rows (h g σ) (q2 i) r) (MonoidAlgebra.single 1)⟩, 2 * (1 + Nat.cast r) * Nat.cast (q2 i)⟩) q23 :); have q26 := (Transfer.finish (Op.Bdd (Gmat g.J q8 (std r)) q22) _ q24 (fun
        (q25 : ShelfModel.Sample) => q0 (q2 q25)) :); (Transfer.doneBase q1 _ q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q27 :)
      exact Transfer.doneClose _ _ q29); intro capture)
  classical
  intro i j a v
  simp only [Matrix.map_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  split
  · exact rows_bound _ (g.h_arch σ v) ..
  · simp [Real.exp_nonneg]

lemma Bbdd (σ : D.Br) :
    ∃ C : ℝ, 0 ≤ C ∧ (g.B σ).Bdd (std C * g.J) := by
  obtain ⟨c, hc⟩ := (Set.finite_range (fun v : Arch D.K ↦ ‖v (g.h σ)⁻¹‖)).bddAbove
  refine ⟨1 + max c 0, by positivity, ?_⟩
  rw [B, Op.inflate_bdd]
  (suffices q0 : ∀ (capture : ℕ) (i j : Fin capture) (g_1 : Gate) (v : Arch D.K), ‖DFunLike.coe v (DFunLike.coe (Matrix.map (inv (h g σ) capture) (MonoidAlgebra.single 1) i j).coeff g_1)‖ ≤ Real.exp ((1 + max c 0) * Nat.cast capture) from
     (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := HFin g.J
      let q8 := std (h g σ)
      have q9 := @Bmat._proof_1 D.K D.field g.J q8
      let q10 := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × D.K) × ℕ) (fun ρ => Matrix (Fin ρ.2) (Fin ρ.2) D.K) (fun ρ => inv ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × D.K) (fun ρ => ℕ) (fixed ℕ)
        (Transfer.Prog.push PUnit.{1} (fun ρ => D.K) (fixed D.K) Transfer.Prog.empty q8) g.J) (HMatrix q4 q4 D.K) q9
      have q11 := @Op.ofMatrix._proof_1 q4 D.K Gate D.field Gate.instGroup q10
      let q15 := std (1 + max c 0)
      have q16 := @instMulHy._proof_1 ℝ Real.instMul q15 (hnatCast g.J)
      let q20 := q15 * hnatCast g.J
      have q27 := fun (q1 : ShelfModel.Stage) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q15 _ (fun i => 1 + max c 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ (1 + max c 0)) :); have q25 := (fun
        (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 g.J q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q6 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ q9 _
        (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ q8 _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ _)) q3) :); have q13 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.2 ρ.2 D.K) (HMatrix q4 q4 D.K) _ q10 _ (fun i => inv (h g σ) (q2 i)) q7 q12 :); have q14 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) (opObj q4 D.K Gate)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q4) (Bmat g.J q8) (fun i => ⟨PUnit.unit, Fin (q2 i)⟩) (fun i => Matrix.map (inv (h g σ) (q2 i)) (MonoidAlgebra.single 1)) q7
        (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q13) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast g.J) _ q5 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast g.J) _
        (fun i => Nat.cast (q2 i)) q17 q18 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q20 _ (fun i => (1 + max c 0) * Nat.cast (q2 i)) q14 (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q19) :);
        have q22 := (@Transfer.Prog.tr_readProp q1 ((_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) × ℝ) (fun ρ => ∀ (i j : ρ.1.1.2) (g : Gate) (v : Arch D.K), ‖DFunLike.coe v (DFunLike.coe
        (ρ.1.2 i j).coeff g)‖ ≤ Real.exp ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2
        (MonoidAlgebra D.K Gate)) (opObj q4 D.K Gate) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q4) (Bmat g.J q8)) q20) (fun i => ⟨⟨⟨PUnit.unit, Fin (q2 i)⟩, Matrix.map (inv (h g σ) (q2 i))
        (MonoidAlgebra.single 1)⟩, (1 + max c 0) * Nat.cast (q2 i)⟩) q21 :); have q24 := (Transfer.finish (Op.Bdd (Bmat g.J q8) q20) _ q22 (fun (q23 : ShelfModel.Sample) => q0 (q2 q23)) :); (Transfer.doneBase q1 _ q24 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q25 :)
      exact Transfer.doneClose _ _ q27); intro capture)
  classical
  intro i j a v
  simp only [Matrix.map_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  split
  · exact inv_bound v (le_max_right c 0)
      ((hc (Set.mem_range_self v)).trans ((le_max_left c 0).trans (by
        linarith [Real.add_one_le_exp (max c 0)]))) _ _ _
  · simp [Real.exp_nonneg]

lemma good_of (X : D.R) {c : ℝ} (hc : 0 ≤ c)
    (hb : X.Bdd (std c * g.J)) (hi : X.Integral) (hp : X.Pure) :
    X.Good D.n ∧ X.cost D.n ≤ c * sts ((g.J : ℝˢ) / D.n) := by
  have hn : 1 ≺ (D.n : ℝˢ) := Fits.large (S := D.S)
  have h := has_sts (show (g.J : ℝˢ) / (D.n : ℝˢ) ≼ 1 by (set_option backward.isDefEq.respectTransparency false in
                                                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                          let q3 : (Hy ℝ) := hnatCast g.J / hnatCast D.n
                                                          have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                          let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                          let q7 := Tropic.Step.one q6
                                                          have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                                                          let q10 := Tropic.Step.two q6
                                                          have q11 := @Iff.mp _ (¬Tropic.Cmp q6 q10 (hnatCast D.n) q7) (@Iff.refl _) hn
                                                          have q12 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => hnatCast D.n) (Tropic.fork q6 3
                                                            (fun h => Tropic.Op.inv q6 (hnatCast D.n)) fun h => hnatCast g.J)) }) 2 (hnatCast D.n) 11 rfl rfl
                                                          have q13 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => hnatCast D.n) (Tropic.fork q6 3
                                                            (fun h => Tropic.Op.inv q6 (hnatCast D.n)) fun h => hnatCast g.J)) }) 3 (Tropic.Op.inv q6 (hnatCast D.n)) 11 rfl rfl
                                                          have q14 := @Eq.refl (Hy ℝ) (Tropic.Op.inv q6 (hnatCast D.n))
                                                          have q15 := Tropic.Mag.ofInv _ _ _ _ q12 _ _ q13 q14 (Tropic.Step.cmp_z _ _ _ _ q11)
                                                          have q16 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q15)
                                                          have q17 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q7 11 rfl rfl))) _ q16
                                                          have q19 := Tropic.Op.divRow q6 (hnatCast g.J) (hnatCast D.n)
                                                          have q24 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => hnatCast D.n) (Tropic.fork q6 3
                                                            (fun h => Tropic.Op.inv q6 (hnatCast D.n)) fun h => hnatCast g.J)) }) 0 q7 11 rfl rfl
                                                          have q25 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => hnatCast D.n) (Tropic.fork q6 3
                                                            (fun h => Tropic.Op.inv q6 (hnatCast D.n)) fun h => hnatCast g.J)) }) 1 q3 11 rfl rfl
                                                          have q26 := Tropic.checked q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => hnatCast D.n) (Tropic.fork q6 3
                                                            (fun h => Tropic.Op.inv q6 (hnatCast D.n)) fun h => hnatCast g.J)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot
                                                            (Nat.pow 11 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))))) 11 rfl rfl
                                                          have q28 := fun (q1 : ¬Grow 2 q3 1) => have q21 := (fun (q18 : Tropic.Good q6 false false (hnatCast g.J)) => have q20 := (Tropic.Step.prod_left q6 (hnatCast g.J) (Tropic.Op.inv q6
                                                            (hnatCast D.n)) q3 q19 q18 :); (Tropic.Step.cmp_z q6 q10 q3 q7 q1 q20 :) :); have q22 := (Tropic.Mag.weak _ _ _ q10 _ _ (@Tropic.spot_intro q6 _ 4 _ 11 rfl rfl) _ _ q12
                                                            (@fits D g) q21 (Tropic.Mag.rootMark q6 q10) :); have q23 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q10 _ (@Tropic.Mag.ofMul q6 _ _ _
                                                            (@Tropic.spot_intro q6 _ 4 _ 11 rfl rfl) _ _ q13 q3 _ (@Tropic.spot_intro q6 _ 1 q3 11 rfl rfl) (@Tropic.Op.divRow q6 _ _) (@Tropic.Step.cmp_z q6 q10 q3 q7 q1))) _ q22 :);
                                                            have q27 := (Tropic.Mag.forceOut _ _ _ q10 _ _ q24 _ _ q25 q1 q9 _ (Tropic.Mag.plus _ _ _ _ q17 _ q23) q26 :); (Tropic.Mag.finish _ _ q27 :)
                                                          exact Classical.byContradiction q28))
  refine hb.good ⟨_, Set.finite_singleton _, hp⟩ hi ?_ (mul_nonneg hc ?_)
  · rw [mul_div_assoc]
    exact (HasSt.of_std c).mul h
  · exact (HasSt.zero.le h).mpr (by (set_option backward.isDefEq.respectTransparency false in
                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                     let q3 : (Hy ℝ) := hnatCast g.J / hnatCast D.n
                                     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                     let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                     let q6 := 0 - q3
                                     let q7 := Tropic.Step.zero q5
                                     let q8 := max q6 0
                                     let q9 := Tropic.Op.sub q5 q8 q6
                                     let q10 := Tropic.Op.sub q5 q8 q7
                                     let q11 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q3) fun h => q7)) (Tropic.fork q5 3 (fun h => q9) (Tropic.fork q5 4
                                       (fun h => q8) fun h => q10)) }
                                     have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 3 q9 13 rfl rfl) _ _ (Tropic.spot_intro q5 q11 0 q6 13 rfl rfl) _ _ (Tropic.spot_intro q5 q11 4 q8 13 rfl rfl) (Tropic.Op.subRow q5 q8 q6)
                                     have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 5 q10 13 rfl rfl) _ _ (Tropic.spot_intro q5 q11 2 q7 13 rfl rfl) _ _ (Tropic.spot_intro q5 q11 4 q8 13 rfl rfl) (Tropic.Op.subRow q5 q8 q7)
                                     have q14 := Tropic.Lin.rzPlus _ _ _ q12 _ (Tropic.Lin.rzNeg _ _ _ q13)
                                     have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 0 q6 13 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q3 13 rfl rfl) _ _ (Tropic.spot_intro q5 q11 2 q7 13 rfl rfl) (Tropic.Op.subRow q5 q7 q3)
                                     have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ q14
                                     have q17 := Tropic.Op.divRow q5 (hnatCast g.J) (hnatCast D.n)
                                     let q18 := Tropic.Op.inv q5 (hnatCast D.n)
                                     have q19 := Tropic.Step.inv_good q5 (hnatCast D.n) q18 rfl true false
                                     have q20 := Tropic.Step.prod_sign q5 (hnatCast g.J) q18 q3 q17 false false (trop_hnatCast g.J) (Iff.mpr q19 (trop_hnatCast D.n))
                                     have q21 := Tropic.Lin.ofGood _ _ _ q10 false _ _ (Tropic.spot_intro q5 q11 1 q3 13 rfl rfl) q20
                                     let q24 := Tropic.Step.two q5
                                     have q28 := Tropic.Lin.ofGood _ _ false q8 false _ _ (Tropic.spot_intro q5 q11 2 q7 13 rfl rfl) rfl
                                     have q32 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 2)))
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                       (Nat.pow 13 4)) 1))) 13 rfl rfl
                                     have q46 := fun (q1 : ¬AlmostLE 2 0 q3) => have q26 := (fun (q25 : ¬Tropic.Cmp q5 q24 (Tropic.Step.one q5) q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q25) :); have q27 := (Tropic.Step.cmp_link _ _ _ _
                                       (Classical.byContradiction q26) (@Tropic.Step.cmp_z q5 q24 _ _ (@Iff.mp _ _ (@Iff.refl _) h)) :); have q34 := (fun (q23 : ¬Tropic.Cmp q5 q24 q8 q10) =>
                                       have q29 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q11 5 q10 13 rfl rfl) q23 :); have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 2)) q28 (Tropic.Pack.spot
                                       (Nat.pow 13 5)) q29 :); have q31 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q11 _ q8 _ (Tropic.Lin.rzNeg _ _ _ q13)) _ q30 :); (Tropic.Lin.finish q5 q11 false q8 false (Tropic.Pack.spot
                                       (Nat.pow 13 4)) (Tropic.spot_intro q5 q11 4 q8 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 2)))
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 5)))) q31 0 q32 q27 :) :); have q36 := (fun
                                       (q22 : ¬Tropic.Good q5 false false q9) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q27 (Tropic.Op.maxComp q5 q6 q7 q22) :); have q37 := (Tropic.Step.of_zero _ _ true
                                       (Classical.byContradiction q36) :); have q38 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q5 q11 3 q9 13 rfl rfl) q37 :); have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                       (Nat.pow 13 1)) q21 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) q38 :); have q40 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q16) _ q39 :); have q44 := (fun
                                       (q41 : Tropic.Good q5 true true q10) => have q42 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxY q5 q6 q7) q41 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q27 q42 :) :);
                                       (Tropic.Lin.finish q5 q11 true q10 true (Tropic.Pack.spot (Nat.pow 13 5)) (@Tropic.spot_intro _ _ 5 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                          (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 13 3))))) q40 0 (@Tropic.checked q5 q11 _ 13 rfl rfl) q44 :)
                                     exact Classical.byContradiction q46))

lemma Ggood (r : ℕ) : (g.G r).Good := fun σ ↦
  (g.good_of _ (by positivity) (g.Gbdd r σ) (g.Gintegral r σ) (g.Gpure r σ)).1

lemma Bgood : g.B.Good := by
  intro σ
  obtain ⟨C, hc, hb⟩ := g.Bbdd σ
  exact (g.good_of _ hc hb (g.Bintegral σ) (g.Bpure σ)).1

theorem ok : g.OK where
  Ggood := g.Ggood
  Gpure := g.Gpure
  Bgood := g.Bgood
  Bpure := g.Bpure
  extraGood r σ := (g.Ggood r σ).mul (g.Bgood σ)
  extraPure r σ := (g.Gpure r σ).mul (g.Bpure σ)
  GB := g.GB
  BG := g.BG
  cost σ := by
    simpa using (g.good_of _ (by positivity)
      (g.Gbdd 0 σ) (g.Gintegral 0 σ) (g.Gpure 0 σ)).2

end OAI.NumberTheory.ShaFiniteness.Gauge
