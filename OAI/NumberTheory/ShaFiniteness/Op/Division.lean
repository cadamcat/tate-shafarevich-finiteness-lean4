-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Op.Power
public import OAI.NumberTheory.ShaFiniteness.Op.VPlace
public import OAI.NumberTheory.RankCircuits.MW.StdFinite

/-! # Divisibility and division -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.ShaFiniteness.Op
open OAI.NumberTheory.RankCircuits NSA Growth

variable {S : NSA.Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]
variable {A B : Op S K G}

variable [NumberField K] {n : ℕˢ} {p : Nat.Primes} {v w : FinEmb K p} {d e : ℝ}

theorem IntegralAt.congr (h : A.IntegralAt v) (he : VPlace.mk v = VPlace.mk w) :
    A.IntegralAt w := by
  (suffices q0 : ∀ {S : Type} {A : Matrix S S (MonoidAlgebra K G)}, (∀ (i j : S) (g : G), ‖DFunLike.coe v (DFunLike.coe (A i j).coeff g)‖ ≤ 1) → ∀ (i j : S) (g : G), ‖DFunLike.coe w (DFunLike.coe (A i j).coeff g)‖ ≤ 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _ _ _
      have q10 := primeFact p
      have q11 := FinEmb._proof_1 p
      have q12 := FinEmb._proof_2 p
      have q13 := FinEmb._proof_3 p
      have q28 := fun (q1 : ShelfModel.Stage) => have q26 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q5 :); have q25 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) (MonoidAlgebra K G)) (q9 : Rep q7.stage A q8) => have q14 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G))
        (opObj S K G) _ A _ q8 q14 q9 :); have q16 := (@Transfer.Prog.tr_readProp q7.stage ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => ∀ (i j : ρ.1.2) (g : G), ‖DFunLike.coe v (DFunLike.coe
        (ρ.2 i j).coeff g)‖ ≤ 1) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) A)
        (fun i => ⟨⟨PUnit.unit, q2 (q7.run i)⟩, q8 i⟩) q15 :); have q24 := (fun (q17 : Reidx q7.stage) (q18 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q7.run (q17.run i))) (g : G), ‖DFunLike.coe v (DFunLike.coe (q8
        (q17.run i) i_1 j).coeff g)‖ ≤ 1) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx
        (Rep.reidx q3 q7) q17) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ A _ (fun i => q8 (q17.run i)) q19 (@Rep.reidx _ _ _ A q8 q9 q17) :);
        have q21 := (@Transfer.Prog.tr_readProp q17.stage ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => ∀ (i j : ρ.1.2) (g : G), ‖DFunLike.coe w (DFunLike.coe (ρ.2 i j).coeff g)‖ ≤ 1) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) A) (fun i => ⟨⟨PUnit.unit, q2 (q7.run
        (q17.run i))⟩, q8 (q17.run i)⟩) q20 :); have q23 := (Transfer.finish (IntegralAt w A) _ q21 (fun (q22 : ShelfModel.Sample) => q0 (q18 q22)) :); (Transfer.doneBase q17.stage _ q23 :) :);
        (Transfer.dischargeProof _ _ _ h _ q16 q24 :) :); (Transfer.discharge _ _ (opObj S K G) _ _ q6 q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q26 :)
      exact Transfer.doneClose _ _ q28); rename_i qc1 _; clear S qc1 A congr h; intro S A h)
  intro i j g
  rw [← VPlace.mk_eq_mk.mp he]
  exact h ..

theorem DivAt.congr (h : A.DivAt n v d) (he : VPlace.mk v = VPlace.mk w) : A.DivAt n w d :=
  IntegralAt.congr h he

@[simp] theorem divAt_zero : (0 : Op S K G).DivAt n v d := by simp [DivAt]

@[simp] theorem divAt_zero_iff : A.DivAt n v 0 ↔ A.IntegralAt v := by simp [DivAt]

theorem DivAt.add (h : A.DivAt n v d) (k : B.DivAt n v d) : (A+B).DivAt n v d := by
  rw [DivAt, mul_add]; exact IntegralAt.add h k

theorem DivAt.neg (h : A.DivAt n v d) : (-A).DivAt n v d := by
  rw [DivAt, mul_neg]; exact IntegralAt.neg h

theorem DivAt.sub (h : A.DivAt n v d) (k : B.DivAt n v d) : (A-B).DivAt n v d := by
  rw [DivAt, mul_sub]; exact IntegralAt.sub h k

theorem DivAt.mul (h : A.DivAt n v d) (k : B.DivAt n v e) : (A*B).DivAt n v (d+e) := by
  rw [DivAt, neg_add, qpow_add, mul_assoc, (qpow_commute n p _ A).left_comm B, ←mul_assoc]
  exact IntegralAt.mul h k

theorem DivAt.mul_left (h : B.DivAt n v d) (k : A.IntegralAt v) : (A*B).DivAt n v d := by
  simpa using (divAt_zero_iff.mpr k).mul h

theorem DivAt.mul_right (h : A.DivAt n v d) (k : B.IntegralAt v) : (A*B).DivAt n v d := by
  simpa using h.mul (divAt_zero_iff.mpr k)

@[simp] theorem divAt_qpow : (qpow n p d : Op S K G).DivAt n v d := by simp [DivAt]

theorem divAt_qpow_mul : (qpow n p e * A).DivAt n v d ↔ A.DivAt n v (d-e) := by
  rw [DivAt, DivAt, ←mul_assoc, ←qpow_add, neg_sub]; ring_nf

theorem DivAt.mono [Fits S n] (h : A.DivAt n v d) (he : e ≤ d) : A.DivAt n v e := by
  rw [DivAt, show -e = d-e + -d by ring, qpow_add, mul_assoc]
  exact ((integral_qpow n p (sub_nonneg.mpr he)).integralAt v).mul h

theorem DivAt.integralAt [Fits S n] (h : A.DivAt n v d) (hd : 0 ≤ d) : A.IntegralAt v :=
  divAt_zero_iff.mp (h.mono hd)

theorem vn_mul (v : FinEmb K p) (x y : Hy K) : vn v (x*y) = vn v x * vn v y := by
  (suffices q0 : ∀ (x y : K), ‖DFunLike.coe v (x * y)‖ = ‖DFunLike.coe v x‖ * ‖DFunLike.coe v y‖ from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _
      have q6 := @instMulHy._proof_1 K instDistribOfSemiring.toMul x y
      have q11 := @instMulHy._proof_1 ℝ Real.instMul (vn v x) (vn v y)
      have q13 := primeFact p
      have q14 := FinEmb._proof_1 p
      have q15 := FinEmb._proof_2 p
      have q16 := FinEmb._proof_3 p
      have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → K) (q3 : Rep q1 x q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@vn._proof_1 K qi1 p v x) _ q7 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (vn v x) _ (fun i => ‖DFunLike.coe v (q2 i)‖)
        (@Transfer.Prog.models_empty q1) q12 :); have q25 := (fun (q4 : ShelfModel.Sample → K) (q5 : Rep q1 y q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ y _ q4 q7 q5 :); have q9 := (Transfer.Prog.models_push _
        (fun ρ => K) (fixed K) _ (x * y) _ (fun i => q2 i * q4 i) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q8) :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@vn._proof_1 K qi1 p v (x * y)) _ q9 :);
        have q18 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ y _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@vn._proof_1 K qi1 p v y) _ q18 :);
        have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (vn v y) _ (fun i => ‖DFunLike.coe v (q4 i)‖) q17 q19 :); have q21 := (Transfer.tr_eq _ _ (vn v (x * y)) _ _ _ q10 (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q20) :);
        have q23 := (fun (q22 : ShelfModel.Sample) => q0 (q2 q22) (q4 q22) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q21 q23) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type K) q25 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type K) q27 :)
      exact Transfer.doneClose _ _ q29); clear x y; intro x y); rw [map_mul, norm_mul]

private theorem vn_div (x : Hy K) :
    vn v (qScalar n p (-d) * x) ≤ 1 ↔ vn v x ≤ hexp (-qLog n p d) := by
  rw [vn_mul, vn_qScalar, qLog_neg, neg_neg]
  (suffices q0 : ∀ (capture : ℝ) (x : K), Real.exp capture * ‖DFunLike.coe v x‖ ≤ 1 ↔ ‖DFunLike.coe v x‖ ≤ Real.exp (-capture) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _
      let q4 := fixed ℝ
      let q5 := qLog n p d
      let q8 := hexp q5
      have q14 := primeFact p
      have q15 := FinEmb._proof_1 p
      have q16 := FinEmb._proof_2 p
      have q17 := FinEmb._proof_3 p
      let q24 := -q5
      have q37 := fun (q1 : ShelfModel.Stage) => have q35 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 q5 q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 q5) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q8 _ (fun i => Real.exp (q2 i)) (@Transfer.Prog.models_empty q1) q10 :);
        have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegHy._proof_1 ℝ Real.instNeg q5) _ q9 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q24 _ (fun i => -q2 i) (@Transfer.Prog.models_empty q1) q25 :);
        have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 q24) _ q26 :); have q33 := (fun (q6 : ShelfModel.Sample → K) (q7 : Rep q1 x q6) => have q12 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ x _ q6
        (@Transfer.Prog.models_empty q1) q7 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@vn._proof_1 K qi1 p v x) _ q12 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (vn v x) _ (fun i => ‖DFunLike.coe v
        (q6 i)‖) q11 q13 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q8 (vn v x)) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (q8 * vn v x) _ (fun i => Real.exp
        (q2 i) * ‖DFunLike.coe v (q6 i)‖) (@Transfer.Prog.models_empty q1) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 1 _ (fun i => 1) q20 (@Transfer.tr_std q1 ℝ 1) :); have q22 := (Transfer.Prog.tr_readProp _
        (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (vn v x) _ (fun i => ‖DFunLike.coe v (q6 i)‖) (@Transfer.Prog.models_empty q1) q13 :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q4 _ (hexp q24) _ (fun i => Real.exp (-q2 i)) q23 q27 :); have q29 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q28 :); have q31 := (fun (q30 : ShelfModel.Sample) => q0 (q2 q30) (q6 q30) :);
        have q32 := (Transfer.finish _ _ (Transfer.tr_iff _ _ _ _ q22 q29) q31 :); (Transfer.doneBase q1 _ q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type K) q33 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q35 :)
      exact Transfer.doneClose _ _ q37); clear x; intro capture x)
  rw [Real.exp_neg, ←one_div, le_div_iff₀ (Real.exp_pos _), mul_comm]

theorem divAt_iff :
    A.DivAt n v d ↔ ∀ i j g, vn v (A.coeff i j g) ≤ hexp (-qLog n p d) := by
  simp only [DivAt, integralAt_iff, qpow, coeff_scalar_mul, vn_div]

theorem scalar_divAt_iff [Nonempty S] {x : Hy K} :
    (scalar x : Op S K G).DivAt n v d ↔ vn v x ≤ hexp (-qLog n p d) := by
  rw [DivAt, qpow, ←scalar_mul, integralAt_scalar_iff, vn_div]

private theorem all_v {x : Hy K} (h : ∀ v : FinEmb K p, vn v x ≤ 1) :
    ∀ v : Hy (FinEmb K p), (Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × FinEmb K p) × K) (fun ρ => ‖DFunLike.coe (delta% (delta% ρ.1).2) (delta% ρ.2)‖ ≤ 1) (Transfer.Prog.push ((_ : PUnit.{1}) × FinEmb K p) (fun ρ => K) (fixed K)
      (Transfer.Prog.push PUnit.{1} (fun ρ => FinEmb K p) (fixed (FinEmb K p)) Transfer.Prog.empty v) x)) := by
  intro v
  obtain ⟨w,rfl⟩ := MW.StdFinite.surj v
  have hw := h w
  (suffices q0 : ∀ {x : K}, ‖DFunLike.coe w x‖ ≤ 1 → ‖DFunLike.coe w x‖ ≤ 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _
      have q6 := primeFact p
      have q7 := FinEmb._proof_1 p
      have q8 := FinEmb._proof_2 p
      have q9 := FinEmb._proof_3 p
      have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → K) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (@vn._proof_1 K qi1 p w x) _ q4 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (vn w x) _ (fun i => ‖DFunLike.coe w (q2 i)‖) (@Transfer.Prog.models_empty q1) q5 :);
        have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q10 (@Transfer.tr_std q1 ℝ 1) :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q11 :); have q20 := (fun (q13 : Reidx q1)
        (q14 : ∀ (i : ShelfModel.Sample), ‖DFunLike.coe w (q2 (q13.run i))‖ ≤ 1) => have q15 := (Transfer.Prog.models_push _ (fun ρ => FinEmb K p) (fixed (FinEmb K p)) _ (std w) _ (fun i => w) (@Transfer.Prog.models_empty q13.stage)
        (@Transfer.tr_std q13.stage (FinEmb K p) w) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ x _ (fun i => q2 (q13.run i)) q15 (Rep.reidx q3 q13) :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ‖DFunLike.coe ρ.1.2 ρ.2‖ ≤ 1) _ _ q16 :); have q19 := (Transfer.finish _ _ q17 (fun (q18 : ShelfModel.Sample) => q0 (q14 q18)) :); (Transfer.doneBase q13.stage _ q19 :) :); (Transfer.dischargeProof _ _ _ hw _ q12 q20 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type K) q21 :)
      exact Transfer.doneClose _ _ q23); clear x h hw; intro x hw); exact hw

private theorem hIntegral_div {x : Hy K} (h : hIntegral x)
    (hv : ∀ v : FinEmb K p, vn v (qScalar n p d * x) ≤ 1) :
    hIntegral (qScalar n p d * x) := by
  have hall := all_v hv
  unfold qScalar at hall ⊢
  (suffices q0 : ∀ {x : K}, IsIntegral ℤ x → ∀ (capture : ℤ), (∀ (v : FinEmb K p), ‖DFunLike.coe v (Nat.cast p.val ^ capture * x)‖ ≤ 1) → IsIntegral ℤ (Nat.cast p.val ^ capture * x) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _
      have q15 := @qScalar._proof_1 K qi1 n p d
      let q16 := Transfer.Prog.read ((_ : PUnit.{1}) × ℤ) (fun ρ => K) (fun ρ => Nat.cast p.val ^ ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty ((qExponent n p).toFun d)) (fixed K) q15
      have q17 := @instMulHy._proof_1 K instDistribOfSemiring.toMul q16 x
      let q20 := q16 * x
      have q22 := primeFact p
      have q23 := FinEmb._proof_1 p
      have q24 := FinEmb._proof_2 p
      have q25 := FinEmb._proof_3 p
      have q44 := fun (q1 : ShelfModel.Stage) => have q42 := (fun (q2 : ShelfModel.Sample → K) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q5 := (Transfer.Prog.tr_readProp _ (fun ρ => IsIntegral ℤ ρ.2) _ _ q4 :); have q41 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), IsIntegral ℤ (q2 (q6.run i))) => have q39 := (fun (q8 : ShelfModel.Sample → ℤ)
        (q9 : Rep q6.stage ((qExponent n p).toFun d) q8) => have q27 := (fun (q10 : Hy (FinEmb K p)) (q11 : Reidx q6.stage) (q12 : ShelfModel.Sample → FinEmb K p) (q13 : Rep q11.stage q10 q12) => have q14 := (Transfer.Prog.models_push _
        (fun ρ => FinEmb K p) (fixed (FinEmb K p)) _ q10 _ q12 (@Transfer.Prog.models_empty q11.stage) q13 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ q16 _ (fun i => Nat.cast p.val ^ q8 (q11.run i))
        (@Transfer.Prog.models_empty q11.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ q15 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q11.stage) (@Rep.reidx _ _ _ _ q8 q9 q11))) :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ x _ (fun i => q2 (q6.run (q11.run i))) q18 (Rep.reidx (Rep.reidx q3 q6) q11) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ q20 _ (fun i =>
        Nat.cast p.val ^ q8 (q11.run i) * q2 (q6.run (q11.run i))) q14 (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q19) :); (Transfer.Prog.tr_readProp _ (fun ρ => ‖DFunLike.coe ρ.1.2 ρ.2‖ ≤ 1) _ _ q21 :) :);
        have q28 := (@Transfer.tr_all q6.stage (fixed (FinEmb K p)) (fun i => FinEmb K p) (fun v => Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × FinEmb K p) × K) (fun ρ => ‖DFunLike.coe ρ.1.2 ρ.2‖ ≤ 1) (Transfer.Prog.push
        ((_ : PUnit.{1}) × FinEmb K p) (fun ρ => K) (fixed K) (Transfer.Prog.push PUnit.{1} (fun ρ => FinEmb K p) (fixed (FinEmb K p)) Transfer.Prog.empty v) q20)) (fun i v => ‖DFunLike.coe v (Nat.cast p.val ^ q8 i * q2 (q6.run i))‖ ≤ 1)
        (@Transfer.tr_std q6.stage Type (FinEmb K p)) q27 :); have q38 := (fun (q29 : Reidx q6.stage) (q30 : ∀ (i : ShelfModel.Sample) (v : FinEmb K p), ‖DFunLike.coe v (Nat.cast p.val ^ q8 (q29.run i) * q2 (q6.run (q29.run i)))‖ ≤ 1) =>
        have q31 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ q16 _ (fun i => Nat.cast p.val ^ q8 (q29.run i)) (@Transfer.Prog.models_empty q29.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ q15 _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q29.stage) (@Rep.reidx _ _ _ _ q8 q9 q29))) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ x _ (fun i => q2 (q6.run (q29.run i))) q31 (Rep.reidx
        (Rep.reidx q3 q6) q29) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ q20 _ (fun i => Nat.cast p.val ^ q8 (q29.run i) * q2 (q6.run (q29.run i))) (@Transfer.Prog.models_empty q29.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q32) :); have q34 := (Transfer.Prog.tr_readProp _ (fun ρ => IsIntegral ℤ ρ.2) _ _ q33 :); have q36 := (fun (q35 : ShelfModel.Sample) => q0 (q7 (q29.run q35)) _ (q30 q35) :);
        (Transfer.doneBase q29.stage _ (Transfer.finish (hIntegral q20) _ q34 q36) :) :); (Transfer.dischargeProof _ _ _ hall _ q28 q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6.stage Type ℤ) q39 :) :);
        (Transfer.dischargeProof _ _ _ h _ q5 q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type K) q42 :)
      exact Transfer.doneClose _ _ q44); clear x h hv hall; intro x h capture hall)
  apply integral_of_fin
  intro q v
  by_cases he : p = q
  · subst q; exact hall v
  rw [map_mul, norm_mul, map_zpow₀, map_natCast, norm_zpow, cp_unit_other p q he, one_zpow,
    one_mul]
  exact finEmb_norm_le_one v ⟨_,h⟩

theorem Integral.div (h : A.Integral) (hv : ∀ v : FinEmb K p, A.DivAt n v d) :
    (qpow n p (-d) * A).Integral := by
  refine integral_iff.mpr fun i j g => ?_
  rw [qpow, coeff_scalar_mul]
  exact hIntegral_div (integral_iff.mp h i j g)
    (fun v => (vn_div _).mpr (divAt_iff.mp (hv v) i j g))

theorem Bdd.good_le [Fits S n] {x : ℝˢ} {b c : ℝ} (h : A.Bdd x) (hs : A.FiniteSupport)
    (hi : A.Integral) (hx : HasSt (x / n) b) (hc : 0 ≤ c) (he : b ≤ c) :
    A.Good n ∧ A.cost n ≤ c := by
  have hx' : HasSt (max x 0 / n) (max b 0) := by
    rw [← max_div_div_right (cast_nonneg n), zero_div]
    exact hx.max HasSt.zero
  obtain ⟨g, h⟩ := (h.mono (le_max_left ..)).good hs hi hx' (le_max_right ..)
  exact ⟨g, h.trans (max_le he hc)⟩

theorem Good.div_cost [Fits S n] (h : A.Good n) (hv : ∀ v : FinEmb K p, A.DivAt n v d)
    {c : ℝ} (hc : 0 ≤ c) (he : A.cost n ≤ d+c) :
    (qpow n p (-d) * A).Good n ∧ (qpow n p (-d) * A).cost n ≤ c := by
  have hb := A.bdd_logHouse.scalar_mul (qScalar_archBdd n p (-d))
  refine hb.good_le ((pure_scalar _).supp.mul h.supp) (h.integral.div hv)
    (b := -d + A.cost n) ?_ hc (by linarith)
  rw [add_div]
  exact (qLog_hasSt (Fits.large S) p (-d)).add h.hasSt

theorem Good.div [Fits S n] (h : A.Good n) (hv : ∀ v : FinEmb K p, A.DivAt n v d) :
    (qpow n p (-d) * A).Good n :=
  (h.div_cost hv (le_max_left 0 (A.cost n - d)) (by
    linarith [le_max_right (0 : ℝ) (A.cost n - d)])).1

end OAI.NumberTheory.ShaFiniteness.Op
