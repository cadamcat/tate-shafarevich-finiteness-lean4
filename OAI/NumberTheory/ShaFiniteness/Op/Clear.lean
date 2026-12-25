-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Op.Division
public import OAI.NumberTheory.RankCircuits.Place.Divisor

/-! # Height bounds and denominator clearance -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.ShaFiniteness.Op
open OAI.NumberTheory.RankCircuits NSA Growth

variable {S : NSA.Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]
variable {A B : Op S K G}

open Divisor Module

variable [NumberField K]

theorem inv_bdd_finite {x : K} {c : ℝ} (hi : IsIntegral ℤ x)
    (ha : ∀ v : Arch K, ‖v x‖ ≤ Real.exp c) (hc : 0 ≤ c) (v : Place K) :
    v.abs (x⁻¹) ≤ Real.exp ((finrank ℚ K : ℝ) * c) := by
  have h : ht x ≤ c := by
    simpa using (cost_arch.mpr ⟨hi,ha⟩).ht_le (by simpa using arch_mono (K := K) hc)
  rw [← ht_inv, ht_eq, deg_def, psum, div_le_iff₀' (show (0:ℝ) < finrank ℚ K by exact_mod_cast finrank_pos)] at h
  refine (cost_bill x⁻¹ v).trans (Real.exp_le_exp.mpr (le_trans ?_ h))
  exact single_le_finsum v (bill x⁻¹).cofinite (bill_nonneg x⁻¹)

theorem inv_bdd {x : Hy K} {c : ℝˢ} (hi : hIntegral x) (ha : archBdd x c) (hc : 0 ≤ c) :
    archBdd x⁻¹ (std (finrank ℚ K : ℝ) * c) ∧
      ∀ (p : Nat.Primes) (v : FinEmb K p), vn v x⁻¹ ≤ hexp (std (finrank ℚ K : ℝ) * c) := by
  constructor
  · (suffices q0 : ∀ {x : K}, IsIntegral ℤ x → ∀ {c : ℝ}, (∀ (v : Arch K), ‖DFunLike.coe v x‖ ≤ Real.exp c) → 0 ≤ c → ∀ (v : Arch K), ‖DFunLike.coe v x⁻¹‖ ≤ Real.exp (Nat.cast (finrank ℚ K) * c) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2
        have q20 := @instInvHy._proof_1 K DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toInv x
        have q23 := @NumberField.to_charZero _ _ qi2
        let q24 : (Hy ℝ) := std (Nat.cast (finrank ℚ K))
        have q39 := fun (q1 : ShelfModel.Stage) => have q37 := (fun (q2 : ShelfModel.Sample → K) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q5 := (Transfer.Prog.tr_readProp _ (fun ρ => IsIntegral ℤ ρ.2) _ _ q4 :); have q36 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), IsIntegral ℤ (q2 (q6.run i))) => have q10 := (Transfer.Prog.models_push _ (fun ρ =>
          K) (fixed K) _ x _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q34 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q6.stage c q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) (fixed ℝ) _ c _ q8 q10 q9 :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (v : Arch K), ‖DFunLike.coe v ρ.1.2‖ ≤ Real.exp ρ.2) _ _ q11 :); have q33 := (fun (q13 : Reidx q6.stage) (q14 : ∀ (i : ShelfModel.Sample)
          (v : Arch K), ‖DFunLike.coe v (q2 (q6.run (q13.run i)))‖ ≤ Real.exp (q8 (q13.run i))) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q13.stage)
          (@Transfer.tr_std q13.stage ℝ 0) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ c _ (fun i => q8 (q13.run i)) q15 (Rep.reidx q9 q13) :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q16 :); have q32 := (fun (q18 : Reidx q13.stage) (q19 : ∀ (i : ShelfModel.Sample), 0 ≤ q8 (q13.run (q18.run i))) => have q21 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ x _ (fun i => q2 (q6.run
          (q13.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q13) q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ (x⁻¹) _ (fun i => (q2 (q6.run (q13.run
          (q18.run i))))⁻¹) (@Transfer.Prog.models_empty q18.stage) (Transfer.Prog.rep_read _ _ _ _ _ q20 _ q21) :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q24 c) _
          (@Transfer.Prog.models_push _ _ _ _ _ c _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q24 _ _ (@Transfer.Prog.models_empty q18.stage) (@Transfer.tr_std _ ℝ _)) (@Rep.reidx _ _ _ c _ (Rep.reidx q9 q13) q18)) :);
          have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (q24 * c) _ (fun i => Nat.cast (finrank ℚ K) * q8 (q13.run (q18.run i))) q22 q25 :); have q27 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ∀ (v : Arch K), ‖DFunLike.coe v ρ.1.2‖ ≤ Real.exp ρ.2) _ _ q26 :); have q30 := (fun (q28 : ShelfModel.Sample) => q0 (q7 (q13.run (q18.run q28))) (q14 (q18.run q28)) (q19 q28) :); have q31 := (Transfer.finish (archBdd x⁻¹
          (q24 * c)) _ q27 q30 :); (Transfer.doneBase q18.stage _ q31 :) :); (Transfer.dischargeProof _ _ _ hc _ q17 q32 :) :); (Transfer.dischargeProof _ _ _ ha _ q12 q33 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q6.stage Type ℝ) q34 :) :); (Transfer.dischargeProof _ _ _ hi _ q5 q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type K) q37 :)
        exact Transfer.doneClose _ _ q39); clear x c hi ha hc; intro x hi c ha hc)
    exact fun v => inv_bdd_finite hi ha hc (.arch v)
  intro p v
  (suffices q0 : ∀ {x : K}, IsIntegral ℤ x → ∀ {c : ℝ}, (∀ (v : Arch K), ‖DFunLike.coe v x‖ ≤ Real.exp c) → 0 ≤ c → ‖DFunLike.coe v x⁻¹‖ ≤ Real.exp (Nat.cast (finrank ℚ K) * c) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2
      have q20 := @instInvHy._proof_1 K DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toInv x
      have q24 := primeFact p
      have q25 := FinEmb._proof_1 p
      have q26 := FinEmb._proof_2 p
      have q27 := FinEmb._proof_3 p
      have q29 := @NumberField.to_charZero _ _ qi2
      let q30 := std (Nat.cast (finrank ℚ K)) * c
      have q31 := @instMulHy._proof_1 ℝ Real.instMul (std (Nat.cast (finrank ℚ K))) c
      have q48 := fun (q1 : ShelfModel.Stage) => have q46 := (fun (q2 : ShelfModel.Sample → K) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q5 := (Transfer.Prog.tr_readProp _ (fun ρ => IsIntegral ℤ ρ.2) _ _ q4 :); have q45 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), IsIntegral ℤ (q2 (q6.run i))) => have q10 := (Transfer.Prog.models_push _ (fun ρ => K)
        (fixed K) _ x _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q43 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q6.stage c q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ c _ q8 q10 q9 :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (v : Arch K), ‖DFunLike.coe v ρ.1.2‖ ≤ Real.exp ρ.2) _ _ q11 :); have q42 := (fun (q13 : Reidx q6.stage) (q14 : ∀ (i : ShelfModel.Sample)
        (v : Arch K), ‖DFunLike.coe v (q2 (q6.run (q13.run i)))‖ ≤ Real.exp (q8 (q13.run i))) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q13.stage)
        (@Transfer.tr_std q13.stage ℝ 0) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ c _ (fun i => q8 (q13.run i)) q15 (Rep.reidx q9 q13) :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q16 :); have q41 := (fun (q18 : Reidx q13.stage) (q19 : ∀ (i : ShelfModel.Sample), 0 ≤ q8 (q13.run (q18.run i))) => have q21 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ x _ (fun i => q2 (q6.run (q13.run
        (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q13) q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ (x⁻¹) _ (fun i => (q2 (q6.run (q13.run (q18.run i))))⁻¹)
        (@Transfer.Prog.models_empty q18.stage) (Transfer.Prog.rep_read _ _ _ _ _ q20 _ q21) :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@vn._proof_1 K qi1 p v (x⁻¹)) _ q22 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ (vn v x⁻¹) _ (fun i => ‖DFunLike.coe v (q2 (q6.run (q13.run (q18.run i))))⁻¹‖) (@Transfer.Prog.models_empty q18.stage) q23 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ q31 _
        (@Transfer.Prog.models_push _ _ _ _ _ c _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q18.stage) (@Transfer.tr_std _ ℝ _)) (@Rep.reidx _ _ _ c _ (Rep.reidx q9 q13) q18)) :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q30 _ (fun i => Nat.cast (finrank ℚ K) * q8 (q13.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) q32 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _
        (hexp._proof_1 q30) _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hexp q30) _ (fun i => Real.exp (Nat.cast (finrank ℚ K) * q8 (q13.run (q18.run i)))) q28 q34 :);
        have q36 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q35 :); have q39 := (fun (q37 : ShelfModel.Sample) => q0 (q7 (q13.run (q18.run q37))) (q14 (q18.run q37)) (q19 q37) :); (Transfer.doneBase q18.stage _
        (Transfer.finish _ _ q36 q39) :) :); (Transfer.dischargeProof _ _ _ hc _ q17 q41 :) :); (Transfer.dischargeProof _ _ _ ha _ q12 q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6.stage Type ℝ) q43 :) :);
        (Transfer.dischargeProof _ _ _ hi _ q5 q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type K) q46 :)
      exact Transfer.doneClose _ _ q48); clear x c hi ha hc; intro x hi c ha hc)
  exact inv_bdd_finite hi ha hc (.fin ⟨p,v⟩)

/-- Uniform (internal places included). -/
def AllBdd (A : Op S K G) (c : ℝˢ) : Prop :=
  Transfer.Prog.readProp ((_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix (delta% ρ.2) (delta% ρ.2) (MonoidAlgebra K G)) × ℝ) (fun ρ => ∀ (i j : (delta% (delta% (delta% ρ.1).1).2)) (g : G) (v : Place K), DFunLike.coe (Place.abs v) (DFunLike.coe
    ((delta% (delta% ρ.1).2) i j).coeff g) ≤ Real.exp (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix (delta% ρ.2) (delta% ρ.2) (MonoidAlgebra K G)) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
    ((_ : PUnit.{1}) × Type) (fun ρ => Matrix (delta% ρ.2) (delta% ρ.2) (MonoidAlgebra K G)) (opObj S K G) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) A) c)

theorem AllBdd.arch {c : ℝˢ} (h : A.AllBdd c) : A.Bdd c := by
  (suffices q0 : ∀ {S : Type} {A : Matrix S S (MonoidAlgebra K G)} {c : ℝ}, (∀ (i j : S) (g : G) (v : Place K), DFunLike.coe (Place.abs v) (DFunLike.coe (A i j).coeff g) ≤ Real.exp c) → ∀ (i j : S) (g : G) (v : Arch K), ‖DFunLike.coe v
     (DFunLike.coe (A i j).coeff g)‖ ≤ Real.exp c from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _ _ _
      have q30 := fun (q1 : ShelfModel.Stage) => have q28 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q5 :); have q27 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) (MonoidAlgebra K G)) (q9 : Rep q7.stage A q8) => have q12 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G))
        (opObj S K G) _ A _ q8 q12 q9 :); have q25 := (fun (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q7.stage c q10) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ c _ q10 q13 q11 :);
        have q15 := (@Transfer.Prog.tr_readProp q7.stage ((_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) × ℝ) (fun ρ => ∀ (i j : ρ.1.1.2) (g : G) (v : Place K), DFunLike.coe (Place.abs v) (DFunLike.coe
        (ρ.1.2 i j).coeff g) ≤ Real.exp ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2
        (MonoidAlgebra K G)) (opObj S K G) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) A) c) (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run i)⟩, q8 i⟩, q10 i⟩) q14 :); have q24 := (fun
        (q16 : Reidx q7.stage) (q17 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q7.run (q16.run i))) (g : G) (v : Place K), DFunLike.coe (Place.abs v) (DFunLike.coe (q8 (q16.run i) i_1 j).coeff g) ≤ Real.exp (q10 (q16.run i))) =>
        have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q3 q7) q16) :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ A _ (fun i => q8 (q16.run i)) q18 (@Rep.reidx _ _ _ A q8 q9 q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ c _ (fun i => q10 (q16.run i)) q19 (Rep.reidx q11 q16) :); have q21 := (@Transfer.Prog.tr_readProp q16.stage ((_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) × ℝ) (fun ρ => ∀ (i j : ρ.1.1.2)
        (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (ρ.1.2 i j).coeff g)‖ ≤ Real.exp ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) A) c) (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run
        (q16.run i))⟩, q8 (q16.run i)⟩, q10 (q16.run i)⟩) q20 :); have q23 := (Transfer.finish (Bdd A c) _ q21 (fun (q22 : ShelfModel.Sample) => q0 (q17 q22)) :); (Transfer.doneBase q16.stage _ q23 :) :);
        (Transfer.dischargeProof _ _ _ h _ q15 q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type ℝ) q25 :) :); (Transfer.discharge _ _ (opObj S K G) _ _ q6 q27 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q28 :)
      exact Transfer.doneClose _ _ q30); rename_i qc1 _; clear S qc1 A arch c h; intro S A c h)
  exact fun i j g v => h i j g (.arch v)

private theorem allBdd_cancel {x : Hy K} {c d : ℝˢ} (hx : x ≠ 0) (hi : hIntegral x)
    (ha : archBdd x c) (hc : 0 ≤ c) (hm : (scalar x * A).Integral)
    (hb : (scalar x * A).Bdd d) (hd : 0 ≤ d) :
    A.AllBdd (std (finrank ℚ K : ℝ)*c + d) := by
  (suffices q0 : ∀ {x19 : K}, (¬x19 = 0) → (IsIntegral ℤ x19) → ∀ {x22 : ℝ}, (∀ (v : Arch K), ‖DFunLike.coe v x19‖ ≤ Real.exp x22) → (0 ≤ x22) → ∀ {x25 : Type}, ∀ (capture : Fintype x25), ∀ (x27 : DecidableEq x25), ∀ {x28 : Matrix x25 x25 (MonoidAlgebra K G)}, (∀ (i : x25), ∀ (j : x25), ∀ (g : G), @IsIntegral ℤ K _ _ _
     (@DFunLike.coe (G →₀ K) G (fun x => K) _ (@MonoidAlgebra.coeff K G _ (@HMul.hMul (Matrix x25 x25 (MonoidAlgebra K G)) (Matrix x25 x25 (MonoidAlgebra K G)) (Matrix x25 x25 (MonoidAlgebra K G))
     (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x25 x25 x25 (MonoidAlgebra K G) _ (@Distrib.toMul (MonoidAlgebra K G) (@instDistribOfSemiring (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring)) MonoidAlgebra.ring.toAddCommMonoid)
     (Matrix.diagonal fun x => MonoidAlgebra.single 1 x19) x28 i j)) g)) → ∀ {x30 : ℝ}, (∀ (i : x25), ∀ (j : x25), ∀ (g : G), ∀ (v : Arch K), @LE.le ℝ _ (@norm ℂ _ (@DFunLike.coe (Arch K) K (fun x => ℂ) _ v (@DFunLike.coe (G →₀ K) G
     (fun x => K) _ (@MonoidAlgebra.coeff K G _ (@HMul.hMul (Matrix x25 x25 (MonoidAlgebra K G)) (Matrix x25 x25 (MonoidAlgebra K G)) (Matrix x25 x25 (MonoidAlgebra K G)) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x25 x25 x25
     (MonoidAlgebra K G) _ (@Distrib.toMul (MonoidAlgebra K G) (@instDistribOfSemiring (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring)) MonoidAlgebra.ring.toAddCommMonoid) (Matrix.diagonal fun x =>
     MonoidAlgebra.single 1 x19) x28 i j)) g))) (Real.exp x30)) → 0 ≤ x30 → ∀ (i j : x25) (g : G) (v : Place K), DFunLike.coe (Place.abs v) (DFunLike.coe (x28 i j).coeff g) ≤ Real.exp (Nat.cast (finrank ℚ K) * x22 + x30) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4
      let q13 := fixed ℝ
      let q26 := GermKit.U.standard Type
      let q39 := opObj S K G
      have q42 := @HMatrix.mul._proof_1 S S S (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring qi3 (scalar x) A
      let q50 := HMatrix S S (MonoidAlgebra K G)
      let q51 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q26 Transfer.Prog.empty S
      let q52 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q26 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q26 q51 S) S) idxFin
      have q81 := @NumberField.to_charZero _ _ qi4
      let q82 : (Hy ℝ) := std (Nat.cast (finrank ℚ K))
      let q83 := q82 * c
      let q93 := q83 + d
      have q124 := fun (q1 : ShelfModel.Stage) => have q122 := (fun (q2 : ShelfModel.Sample → K) (q3 : Rep q1 x q2) => have q4 := (Transfer.tr_eq _ _ _ _ _ _ q3 (@Transfer.tr_std q1 K 0) :); have q120 := (fun (q5 : Reidx q1)
        (q6 : ∀ (i : ShelfModel.Sample), ¬q2 (q5.run i) = 0) => have q7 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ x _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :);
        have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => IsIntegral ℤ ρ.2) _ _ q7 :); have q119 := (fun (q9 : Reidx q5.stage) (q10 : ∀ (i : ShelfModel.Sample), IsIntegral ℤ (q2 (q5.run (q9.run i)))) =>
        have q14 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ x _ (fun i => q2 (q5.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q5) q9) :); have q117 := (fun (q11 : ShelfModel.Sample → ℝ)
        (q12 : Rep q9.stage c q11) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q13 _ c _ q11 q14 q12 :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (v : Arch K), ‖DFunLike.coe v ρ.1.2‖ ≤ Real.exp ρ.2) _ _ q15 :);
        have q116 := (fun (q17 : Reidx q9.stage) (q18 : ∀ (i : ShelfModel.Sample) (v : Arch K), ‖DFunLike.coe v (q2 (q5.run (q9.run (q17.run i))))‖ ≤ Real.exp (q11 (q17.run i))) => have q19 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q13 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q17.stage) (@Transfer.tr_std q17.stage ℝ 0) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q13 _ c _ (fun i => q11 (q17.run i)) q19 (Rep.reidx q12 q17) :);
        have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q20 :); have q115 := (fun (q22 : Reidx q17.stage) (q23 : ∀ (i : ShelfModel.Sample), 0 ≤ q11 (q17.run (q22.run i))) => have q113 := (fun
        (q24 : ShelfModel.Sample → Type) (q25 : Rep q22.stage S q24) => have q111 := (fun (q27 : Reidx q22.stage) (q28 : (i : ShelfModel.Sample) → Fintype (q24 (q27.run i))) (q29 : Rep q27.stage (I := FintObj S) (α := fun
        (i : ShelfModel.Sample) => Fintype (q24 (q27.run i))) idxFin q28) => have q86 := (Rep.reidx (Rep.reidx (Rep.reidx q12 q17) q22) q27 :); have q109 := (fun (q30 : Reidx q27.stage) (q31 : (i : ShelfModel.Sample) → DecidableEq (q24
        (q27.run (q30.run i)))) (q32 : Rep q30.stage (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q24 (q27.run (q30.run i)))) idxDec q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ S _ (fun i =>
        q24 (q27.run (q30.run i))) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx q25 q27) q30) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ S _ (fun i => q24 (q27.run (q30.run i))) q33 (Rep.reidx
        (Rep.reidx q25 q27) q30) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q34 :); have q43 := (Rep.reidx (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _ (Rep.reidx
        (Rep.reidx q3 q5) q9) q17) q22) q27) q30 :); have q108 := (fun (q36 : Reidx q30.stage) (q37 : (i : ShelfModel.Sample) → Matrix (q24 (q27.run (q30.run (q36.run i)))) (q24 (q27.run (q30.run (q36.run i)))) (MonoidAlgebra K G))
        (q38 : Rep q36.stage A q37) => have q40 := (Rep.reidx (Rep.reidx (Rep.reidx q25 q27) q30) q36 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ S _ (fun i => q24 (q27.run (q30.run (q36.run i))))
        (@Transfer.Prog.models_empty q36.stage) q40 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ (fun i => q31 (q36.run i)) q41 (Rep.reidx q32 q36) :);
        have q45 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ x _ (fun i => q2 (q5.run (q9.run (q17.run (q22.run (q27.run (q30.run (q36.run i)))))))) q44 (Rep.reidx q43 q36) :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _
        (@scalar._proof_1 S K G qi1 qi2 qi3 x) _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ S _ (fun i => q24 (q27.run (q30.run (q36.run i)))) q41 q40 :); have q48 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q26 _ S _ (fun i => q24 (q27.run (q30.run (q36.run i)))) q47 q40 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj S) _ idxFin _ (fun i => q28 (q30.run (q36.run i))) q48 (Rep.reidx
        (Rep.reidx q29 q30) q36) :); have q53 := (@Transfer.Prog.models_push q36.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) q50 q52 (scalar x)
        (fun i => ⟨⟨⟨⟨PUnit.unit, q24 (q27.run (q30.run (q36.run i)))⟩, q24 (q27.run (q30.run (q36.run i)))⟩, q24 (q27.run (q30.run (q36.run i)))⟩, q28 (q30.run (q36.run i))⟩) (fun i => Matrix.diagonal fun x => MonoidAlgebra.single 1 (q2
        (q5.run (q9.run (q17.run (q22.run (q27.run (q30.run (q36.run i))))))))) q49 q46 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) q50 _ A _ q37 q53 q38 :);
        have q55 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q39 _ (scalar x * A) _ (fun i => (Matrix.diagonal fun x => MonoidAlgebra.single 1 (q2 (q5.run (q9.run (q17.run (q22.run (q27.run (q30.run
        (q36.run i))))))))) * q37 i) q41 (Transfer.Prog.rep_read _ _ _ _ _ q42 _ q54) :); have q56 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.2) (g : G), IsIntegral ℤ (DFunLike.coe (ρ.2 i j).coeff g)) _ _ q55 :);
        have q107 := (fun (q57 : Reidx q36.stage) (q58 : ∀ (i : ShelfModel.Sample) (i_1 j : q24 (q27.run (q30.run (q36.run (q57.run i))))) (g : G), IsIntegral ℤ (A := K) (DFunLike.coe (β := fun (x : G) => K) (HMul.hMul (α := Matrix (q24
        (q27.run (q30.run (q36.run (q57.run i))))) (q24 (q27.run (q30.run (q36.run (q57.run i))))) (MonoidAlgebra K G)) (β := Matrix (q24 (q27.run (q30.run (q36.run (q57.run i))))) (q24 (q27.run (q30.run (q36.run (q57.run i)))))
        (MonoidAlgebra K G)) (Matrix.diagonal fun (x : q24 (q27.run (q30.run (q36.run (q57.run i))))) => MonoidAlgebra.single (OfNat.ofNat (nat_lit 1)) (q2 (q5.run (q9.run (q17.run (q22.run (q27.run (q30.run (q36.run (q57.run i))))))))))
        (q37 (q57.run i)) i_1 j).coeff g : K)) => have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ S _ (fun i => q24 (q27.run (q30.run (q36.run (q57.run i))))) (@Transfer.Prog.models_empty q57.stage) (Rep.reidx q40 q57) :);
        have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ S _ (fun i => q24 (q27.run (q30.run (q36.run (q57.run i))))) q61 (Rep.reidx q40 q57) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ S _ (fun i => q24
        (q27.run (q30.run (q36.run (q57.run i))))) q62 (Rep.reidx q40 q57) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj S) _ idxFin _ (fun i => q28 (q30.run (q36.run (q57.run i)))) q63 (@Rep.reidx _ _ _ _ _
        (Rep.reidx (Rep.reidx q29 q30) q36) q57) :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (@scalar._proof_1 S K G qi1 qi2 qi3 x) _ (@Transfer.Prog.models_push _ _ _ _ _ x _ _ (@Transfer.Prog.models_push _ _ _ _ q51 _ _ _ q61
        (@Rep.reidx _ _ _ _ _ (Rep.reidx q32 q36) q57)) (@Rep.reidx _ _ _ x _ (Rep.reidx q43 q36) q57)) :); have q66 := (@Transfer.Prog.models_push q57.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ =>
        Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) q50 q52 (scalar x) (fun i => ⟨⟨⟨⟨PUnit.unit, q24 (q27.run (q30.run (q36.run (q57.run i))))⟩, q24 (q27.run (q30.run (q36.run (q57.run i))))⟩, q24 (q27.run (q30.run (q36.run
        (q57.run i))))⟩, q28 (q30.run (q36.run (q57.run i)))⟩) (fun i => Matrix.diagonal fun x => MonoidAlgebra.single 1 (q2 (q5.run (q9.run (q17.run (q22.run (q27.run (q30.run (q36.run (q57.run i)))))))))) q64 q65 :);
        have q67 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) q50 _ A _ (fun i => q37 (q57.run i)) q66 (@Rep.reidx _ q39 _ A q37 q38 q57) :); have q68 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q39 _ (scalar x * A) _ (fun i => (Matrix.diagonal fun x => MonoidAlgebra.single 1 (q2 (q5.run (q9.run (q17.run (q22.run (q27.run (q30.run (q36.run (q57.run i)))))))))) * q37 (q57.run i)) q61
        (Transfer.Prog.rep_read _ _ _ _ _ q42 _ q67) :); have q87 := (Rep.reidx (Rep.reidx (Rep.reidx q86 q30) q36) q57 :); have q105 := (fun (q59 : ShelfModel.Sample → ℝ) (q60 : Rep q57.stage d q59) =>
        have q69 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q13 _ d _ q59 q68 q60 :); have q70 := (@Transfer.Prog.tr_readProp q57.stage ((_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) × ℝ) (fun ρ =>
        ∀ (i j : ρ.1.1.2) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (ρ.1.2 i j).coeff g)‖ ≤ Real.exp ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => ℝ) q13 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q39 q51 (scalar x * A)) d) (fun i => ⟨⟨⟨PUnit.unit, q24 (q27.run (q30.run (q36.run (q57.run i))))⟩, (Matrix.diagonal fun x => MonoidAlgebra.single 1 (q2 (q5.run
        (q9.run (q17.run (q22.run (q27.run (q30.run (q36.run (q57.run i)))))))))) * q37 (q57.run i)⟩, q59 i⟩) q69 :); have q104 := (fun (q71 : Reidx q57.stage) (q72 : ∀ (i : ShelfModel.Sample) (i_1 j : q24 (q27.run (q30.run (q36.run
        (q57.run (q71.run i)))))) (g : G) (v : Arch K), norm (E := ℂ) (DFunLike.coe (α := K) (β := fun (x : K) => ℂ) v (DFunLike.coe (β := fun (x : G) => K) (HMul.hMul (α := Matrix (q24 (q27.run (q30.run (q36.run (q57.run (q71.run i))))))
        (q24 (q27.run (q30.run (q36.run (q57.run (q71.run i)))))) (MonoidAlgebra K G)) (β := Matrix (q24 (q27.run (q30.run (q36.run (q57.run (q71.run i)))))) (q24 (q27.run (q30.run (q36.run (q57.run (q71.run i)))))) (MonoidAlgebra K G))
        (Matrix.diagonal fun (x : q24 (q27.run (q30.run (q36.run (q57.run (q71.run i)))))) => MonoidAlgebra.single (OfNat.ofNat (nat_lit 1)) (q2 (q5.run (q9.run (q17.run (q22.run (q27.run (q30.run (q36.run (q57.run (q71.run i)))))))))))
        (q37 (q57.run (q71.run i))) i_1 j).coeff g : K) : ℂ) ≤ Real.exp (q59 (q71.run i))) => have q73 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q13 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q71.stage)
        (@Transfer.tr_std q71.stage ℝ 0) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q13 _ d _ (fun i => q59 (q71.run i)) q73 (Rep.reidx q60 q71) :); have q75 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q74 :);
        have q103 := (fun (q76 : Reidx q71.stage) (q77 : ∀ (i : ShelfModel.Sample), 0 ≤ q59 (q71.run (q76.run i))) => have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ S _ (fun i => q24 (q27.run (q30.run (q36.run (q57.run
        (q71.run (q76.run i))))))) (@Transfer.Prog.models_empty q76.stage) (@Rep.reidx _ q26 _ S _ (@Rep.reidx _ q26 _ S _ (Rep.reidx q40 q57) q71) q76) :); have q79 := (Rep.reidx (@Rep.reidx _ q39 _ A _
        (@Rep.reidx _ q39 _ A q37 q38 q57) q71) q76 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q39 _ A _ (fun i => q37 (q57.run (q71.run (q76.run i)))) q78 q79 :);
        have q84 := (@Transfer.tr_std q76.stage ℝ (Nat.cast (finrank ℚ K)) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q13 _ q82 _ (fun i => Nat.cast (finrank ℚ K)) (@Transfer.Prog.models_empty q76.stage) q84 :);
        have q88 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q13 _ c _ (fun i => q11 (q17.run (q22.run (q27.run (q30.run (q36.run (q57.run (q71.run (q76.run i))))))))) q85 (Rep.reidx (Rep.reidx q87 q71) q76) :);
        have q89 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q82 c) _ q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q13 _ q83 _ (fun i => Nat.cast (finrank ℚ K) * q11 (q17.run (q22.run (q27.run
        (q30.run (q36.run (q57.run (q71.run (q76.run i))))))))) (@Transfer.Prog.models_empty q76.stage) q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q13 _ d _ (fun i => q59 (q71.run (q76.run i))) q90 (Rep.reidx
        (Rep.reidx q60 q71) q76) :); have q92 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q83 d) _ q91 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q13 _ q93 _ (fun i => Nat.cast (finrank ℚ K) * q11
        (q17.run (q22.run (q27.run (q30.run (q36.run (q57.run (q71.run (q76.run i)))))))) + q59 (q71.run (q76.run i))) q80 q92 :); have q95 := (@Transfer.Prog.tr_readProp q76.stage ((_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2
        (MonoidAlgebra K G)) × ℝ) (fun ρ => ∀ (i j : ρ.1.1.2) (g : G) (v : Place K), DFunLike.coe (Place.abs v) (DFunLike.coe (ρ.1.2 i j).coeff g) ≤ Real.exp ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2
        (MonoidAlgebra K G)) (fun ρ => ℝ) q13 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q39 q51 A) q93) (fun i => ⟨⟨⟨PUnit.unit, q24 (q27.run (q30.run (q36.run (q57.run (q71.run
        (q76.run i))))))⟩, q37 (q57.run (q71.run (q76.run i)))⟩, Nat.cast (finrank ℚ K) * q11 (q17.run (q22.run (q27.run (q30.run (q36.run (q57.run (q71.run (q76.run i)))))))) + q59 (q71.run (q76.run i))⟩) q94 :);
        have q101 : (∀ (q96 : ShelfModel.Sample) (i j : q24 (q27.run (q30.run (q36.run (q57.run (q71.run (q76.run q96))))))) (g : G) (v : Place K), DFunLike.coe (Place.abs v) (DFunLike.coe (q37 (q57.run (q71.run
          (q76.run q96))) i j).coeff g) ≤ Real.exp (Nat.cast (finrank ℚ K) * q11 (q17.run (q22.run (q27.run (q30.run (q36.run (q57.run (q71.run (q76.run q96)))))))) + q59 (q71.run (q76.run q96)))) := (fun (q96 : ShelfModel.Sample) =>
        let q97 := (q27.run (q30.run (q36.run (q57.run (q71.run (q76.run q96))))) :); let q98 := (q22.run q97 :); let q99 := (q17.run q98 :); (q0 (q6 (q9.run q99)) (q10 q99) (q18 q98) (q23 q97) _ _ (q58 (q71.run (q76.run q96))) (q72
        (q76.run q96)) (q77 q96) :) :); (Transfer.doneBase q76.stage _ (Transfer.finish (AllBdd A q93) _ q95 q101) :) :); (Transfer.dischargeProof _ _ _ hd _ q75 q103 :) :); (Transfer.dischargeProof _ _ _ hb _ q70 q104 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q57.stage Type ℝ) q105 :) :); (Transfer.dischargeProof _ _ _ hm _ q56 q107 :) :); (Transfer.discharge _ _ q39 _ _ q35 q108 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q26 _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q26 _ S q24 q25 q27))) q109 :) :); (Transfer.discharge _ _ (FintObj S) _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q26 _ S _ q24 (@Transfer.Prog.models_empty _) q25)) q111 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22.stage
        (Type 1) Type) q113 :) :); (Transfer.dischargeProof _ _ _ hc _ q21 q115 :) :); (Transfer.dischargeProof _ _ _ ha _ q16 q116 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage Type ℝ) q117 :) :);
        (Transfer.dischargeProof _ _ _ hi _ q8 q119 :) :); (Transfer.dischargeProof _ _ _ hx _ (Transfer.tr_not _ _ q4) q120 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type K) q122 :)
      exact Transfer.doneClose _ _ q124); rename_i qc1 _; clear S qc1 A allBdd_cancel x c d hx hi ha hc hm hb hd; intro x hx hi c ha hc S capture capture A hm d hb hd)
  intro i j g v
  specialize hm i j g
  specialize hb i j g
  simp only [Matrix.diagonal_mul, MonoidAlgebra.coeff_single_one_mul] at hm hb
  rw [←inv_mul_cancel_left₀ hx ((A i j).coeff g), map_mul, Real.exp_add]
  refine mul_le_mul (inv_bdd_finite hi ha hc v) ?_ (v.abs.nonneg _) (Real.exp_nonneg _)
  cases v with
  | arch w => exact hb w
  | fin w => exact (finEmb_norm_le_one w.2 ⟨_,hm⟩).trans (Real.one_le_exp hd)

variable [Nonempty S] {n : ℕˢ}

theorem Rat.allBdd (h : A.Rat n) : ∃ c : ℝˢ, 0 ≤ c ∧ c ≼ (n : ℝˢ) ∧ A.AllBdd c := by
  obtain ⟨x,hx,g,k⟩ := h
  let X := (scalar x : Op S K G)
  refine ⟨_, ?_, ?_, allBdd_cancel hx (integral_scalar_iff.mp g.integral)
    (bdd_scalar_iff.mp X.bdd_logHouse) X.logHouse_nonneg
    k.integral (X*A).bdd_logHouse (X*A).logHouse_nonneg⟩
  · exact add_nonneg (mul_nonneg (by (suffices q0 : @LE.le ℝ Real.instPreorder.toLE (@OfNat.ofNat ℝ (nat_lit 0) (@Zero.toOfNat0 ℝ Real.semiring.toAddZeroClass.toZero)) (Nat.cast (finrank ℚ K)) from (by
                                         set_option backward.isDefEq.respectTransparency false in
                                         rename_i qi1 _ _ qi2 _
                                         have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                         have q2 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q1 (@Transfer.tr_std ShelfModel.Stage.first ℝ 0)
                                         have q3 := @NumberField.to_charZero _ _ qi2
                                         have q4 := @Transfer.tr_std ShelfModel.Stage.first ℝ (Nat.cast (finrank ℚ K))
                                         have q5 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std (Nat.cast (finrank ℚ K))) _ (fun i => Nat.cast (finrank ℚ K)) q2 q4
                                         have q6 := Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q5
                                         exact Transfer.finish _ _ q6 (fun (q7 : ShelfModel.Sample) => q0))); positivity) X.logHouse_nonneg)
      (X*A).logHouse_nonneg
  · have := g.bound
    have := k.bound
    unfold X
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4 _ qi5
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q3 := @NumberField.to_charZero _ _ qi4
     let q4 : (Hy ℝ) := std (Nat.cast (finrank ℚ K))
     let q5 := logHouse (S := S) (G := G) (scalar x)
     let q6 := q4 * q5
     let q7 := logHouse (scalar x * A)
     let q8 := q6 + q7
     have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q11 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q10 }
     let q12 := Tropic.Step.two q11
     let q13 : (Tropic.Basis q11) := { base := nat_lit 13, env := Tropic.fork q11 (nat_lit 2) (Tropic.fork q11 (nat_lit 0) (fun (h : ℕ) => hnatCast n) (Tropic.fork q11 (nat_lit 1) (fun (h : ℕ) => q8) fun (h : ℕ) => q7)) (Tropic.fork q11
       (nat_lit 4) (Tropic.fork q11 (nat_lit 3) (fun (h : ℕ) => q6) fun (h : ℕ) => Tropic.Step.one q11) (Tropic.fork q11 (nat_lit 5) (fun (h : ℕ) => q4) fun (h : ℕ) => q5)) }
     have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q13 3 q6 13 rfl rfl) _ _ (Tropic.spot_intro q11 q13 2 q7 13 rfl rfl) _ _ (Tropic.spot_intro q11 q13 1 q8 13 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q8)
     have q15 := Tropic.Lin.ofZero _ _ false q8 _ (Tropic.Lin.rzNeg _ _ _ q14)
     have q17 := Tropic.spot_intro q11 q13 0 (hnatCast n) 13 rfl rfl
     have q22 := Tropic.spot_intro q11 q13 4 (Tropic.Step.one q11) 13 rfl rfl
     have q23 := Tropic.Mag.ofOne q11 q13 (Tropic.Pack.spot (Nat.pow 13 4)) q22
     have q24 := Tropic.Mag.negUnit q11 q13 (Tropic.Pack.spot (Nat.pow 13 4)) q23
     have q25 := Tropic.Mag.ofUnit q11 q13 q12 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) q24
     have q45 := Tropic.checked q11 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))))) 13 rfl rfl
     have q47 := fun (q1 : ¬Grow 2 q8 (hnatCast n)) => have q35 := (fun (q16 : Tropic.Cmp q11 q12 q8 q6) => have q20 := (fun (q18 : Tropic.Good q11 false false q5) => Tropic.Step.cmp_link _ _ _ _ q16 (Tropic.Step.cmp_z q11 q12 q8
       (hnatCast n) q1) (Tropic.Step.prod_right q11 q4 q5 q6 rfl q18) :); have q21 := (Tropic.Step.cmp_link q11 q12 q5 (hnatCast n) qi5 q20 :); have q26 := (Tropic.Mag.plus _ _ _ _ q25 _ (@Tropic.Mag.ofUnit q11 q13 q12 _
       (@Tropic.Mag.ofMul q11 q13 q4 _ (@Tropic.spot_intro q11 q13 5 q4 13 rfl rfl) q5 _ (@Tropic.spot_intro q11 q13 6 q5 13 rfl rfl) q6 _ (Tropic.spot_intro q11 q13 3 q6 13 rfl rfl) rfl (@Tropic.Step.cmp_link q11 q12 q8 q6 q16
       (Tropic.Step.cmp_z q11 q12 q8 (hnatCast n) q1)))) :); have q27 := (Tropic.Mag.weak q11 q13 q12 q12 q5 (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.spot_intro q11 q13 6 q5 13 rfl rfl) (hnatCast n) (Tropic.Pack.spot
       (Nat.pow 13 0)) q17 qi5 q20 (Tropic.Mag.rootMark q11 q12) :); have q30 := (fun (q28 : Tropic.Good q11 false false q4) => Tropic.Step.cmp_link _ _ _ _ q16 (Tropic.Step.cmp_z q11 q12 q8 (hnatCast n) q1)
       (Tropic.Step.prod_left q11 q4 q5 q6 rfl q28) :); have q31 := (Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q11 q13 5 q4 13 rfl rfl) _ _ q22 (@And.left _ _ (@trop_std _)) q30 (Tropic.Mag.rootMark q11 q12) :);
       have q32 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q13 1 q8 13 rfl rfl) _ _ (Tropic.spot_intro q11 q13 3 q6 13 rfl rfl) q16 (Tropic.Step.cmp_z q11 q12 q8 (hnatCast n) q1) (Tropic.Mag.rootMark q11 q12) :);
       have q33 := (Tropic.Mag.plus q11 q13 q12 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))) q27 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Mag.plus _ _ _ _ q31 _ q32) :);
       have q34 := (Tropic.Mag.forceOut _ _ _ q12 _ _ q17 _ _ (Tropic.spot_intro q11 q13 1 q8 13 rfl rfl) q1 q21 _ (Tropic.Mag.plus _ _ _ _ q26 _ q33) (@Tropic.checked q11 q13 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q34 :) :);
       have q36 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q11 q13 3 q6 13 rfl rfl) q35 :); have q40 := (fun (q9 : ¬Tropic.Cmp q11 q12 q8 q7) => have q37 := (Tropic.Lin.ofSmall _ _ false _ false _ _
       (Tropic.spot_intro q11 q13 2 q7 13 rfl rfl) q9 :); have q38 := (Tropic.Lin.plus q11 q13 false q8 (Tropic.Pack.spot (Nat.pow 13 3)) q36 (Tropic.Pack.spot (Nat.pow 13 2)) q37 :); (Tropic.Lin.finish q11 q13 false q8 false
       (Tropic.Pack.spot (Nat.pow 13 1)) (@Tropic.spot_intro q11 _ 1 q8 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 2)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Lin.plus _ _ _ _ _ q15 _ q38) 0 (@Tropic.checked q11 q13 _ 13 rfl rfl)
       (Tropic.Step.cmp_z q11 q12 q8 (hnatCast n) q1) :) :); have q41 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) (Tropic.Step.cmp_z q11 q12 q8 (hnatCast n) q1) :); have q42 := (Tropic.Step.cmp_link q11 q12 q7
       (hnatCast n) this q41 :); have q43 := (Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q11 q13 2 q7 13 rfl rfl) _ _ q17 this q41 (Tropic.Mag.rootMark q11 q12) :); have q44 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q11 q13 1 q8 13 rfl rfl) _ _ (Tropic.spot_intro q11 q13 2 q7 13 rfl rfl) (Classical.byContradiction q40) (Tropic.Step.cmp_z q11 q12 q8 (hnatCast n) q1) (Tropic.Mag.rootMark q11 q12) :);
       have q46 := (Tropic.Mag.forceOut _ _ _ q12 _ _ q17 _ _ (Tropic.spot_intro q11 q13 1 q8 13 rfl rfl) q1 q42 _ (Tropic.Mag.plus _ _ _ _ q43 _ q44) q45 :); (Tropic.Mag.finish _ _ q46 :)
     exact Classical.byContradiction q47)

theorem Rat.bound (h : A.Rat n) : A.logHouse ≼ (n : ℝˢ) := by
  obtain ⟨c,hc,hb,k⟩ := h.allBdd
  have := k.arch.logHouse_le hc
  have := A.logHouse_nonneg
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _ _ _ _ qi2
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.two q5
   have q7 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => hnatCast n) fun h => logHouse A) (Tropic.fork q5 2 (fun h => c) fun h => Tropic.Op.sub q5 (logHouse A) c) }) 2 c 7 rfl rfl
   have q8 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => hnatCast n) fun h => logHouse A) (Tropic.fork q5 2 (fun h => c) fun h => Tropic.Op.sub q5 (logHouse A) c) }) 3 (Tropic.Op.sub q5
     (logHouse A) c) 7 rfl rfl
   have q9 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (logHouse A) c)) (Tropic.Op.leSub q5 (logHouse A) c) qi2
   have q19 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => hnatCast n) fun h => logHouse A) (Tropic.fork q5 2 (fun h => c) fun h => Tropic.Op.sub q5 (logHouse A) c) }) 0 (hnatCast n) 7 rfl rfl
   have q20 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => hnatCast n) fun h => logHouse A) (Tropic.fork q5 2 (fun h => c) fun h => Tropic.Op.sub q5 (logHouse A) c) }) 1 (logHouse A) 7 rfl rfl
   have q22 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => hnatCast n) fun h => logHouse A) (Tropic.fork q5 2 (fun h => c) fun h => Tropic.Op.sub q5 (logHouse A) c) }) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
   have q24 := fun (q1 : ¬Grow 2 (logHouse A) (hnatCast n)) => have q14 := (fun (q12 : Tropic.Good q5 true true (logHouse A)) => Tropic.Step.cmp_z q5 q6 (logHouse A) (hnatCast n) q1 (Tropic.Step.sign_zero q5 (logHouse A) this q12) :);
     have q16 := (fun (q3 : ¬Tropic.Cmp q5 q6 (logHouse A) c) => have q10 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q7 q3) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ _ (logHouse A) _ _ _ q8 q9) :); have q11 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) c _
     (@Tropic.spot_intro q5 _ 2 c 7 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 1 _ 7 rfl rfl) (@Tropic.Op.subRow q5 _ c))) _ q10 :); (Tropic.Lin.finish q5
     ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => hnatCast n) fun h => logHouse A) (Tropic.fork q5 2 (fun h => c) fun h => Tropic.Op.sub q5 (logHouse A) c) }) true (logHouse A) true (Tropic.Pack.spot (Nat.pow 7 1))
     (@Tropic.spot_intro q5 _ 1 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q11 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q14 :) :); have q17 := (Tropic.Step.cmp_z q5 q6 (logHouse A) (hnatCast n) q1 :);
     have q18 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q16) q17 :); have q21 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ q6 q6 c _ q7 _ _ q19 hb q18 (@Tropic.Mag.rootMark q5 q6)) _
     (@Tropic.Mag.weak q5 _ q6 q6 _ _ q20 c _ q7 (Classical.byContradiction q16) q17 (@Tropic.Mag.rootMark q5 q6)) :); have q23 := (Tropic.Mag.forceOut _ _ _ q6 _ _ q19 _ _ q20 q1 (Tropic.Step.cmp_link q5 q6 c
     (hnatCast n) hb q18) _ q21 q22 :); (Tropic.Mag.finish _ _ q23 :)
   exact Classical.byContradiction q24)

theorem Rat.good (h : A.Rat n) (hi : A.Integral) : A.Good n := ⟨h.supp, hi, h.bound⟩

variable [Fits S n]

theorem Rat.exists_divAt (h : A.Rat n) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ (p : Nat.Primes) (v : FinEmb K p), A.DivAt n v (-d) := by
  obtain ⟨c, hc, hb, k⟩ := h.allBdd
  have hn := Fits.large S (n := n)
  let d := sts (c / n)
  have hd : HasSt (c / n) d := has_sts (by (set_option backward.isDefEq.respectTransparency false in
                                            have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                            have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                            let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                            let q6 := Tropic.Step.one q5
                                            have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                            have q9 := Iff.refl (@Not (@Grow (Hy ℝ) _ _ 2 (hnatCast n) 1))
                                            let q10 := Tropic.Step.two q5
                                            have q11 := @Iff.mp _ (¬Tropic.Cmp q5 q10 (hnatCast n) q6) q9 hn
                                            have q12 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => c / hnatCast n) (Tropic.fork q5 2 (fun h => hnatCast n) (Tropic.fork q5 3 (fun h =>
                                              Tropic.Op.inv q5 (hnatCast n)) fun h => c)) }) 2 (hnatCast n) 11 rfl rfl
                                            have q13 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => c / hnatCast n) (Tropic.fork q5 2 (fun h => hnatCast n) (Tropic.fork q5 3 (fun h =>
                                              Tropic.Op.inv q5 (hnatCast n)) fun h => c)) }) 3 (Tropic.Op.inv q5 (hnatCast n)) 11 rfl rfl
                                            have q14 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Op.inv q5 (hnatCast n))
                                            have q15 := Tropic.Mag.ofInv _ _ _ _ q12 _ _ q13 q14 (Tropic.Step.cmp_z _ _ _ _ q11)
                                            have q16 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q15)
                                            have q17 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q6 11 rfl rfl))) _ q16
                                            have q23 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => c / hnatCast n) (Tropic.fork q5 2 (fun h => hnatCast n) (Tropic.fork q5 3 (fun h =>
                                              Tropic.Op.inv q5 (hnatCast n)) fun h => c)) }) 0 q6 11 rfl rfl
                                            have q24 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => c / hnatCast n) (Tropic.fork q5 2 (fun h => hnatCast n) (Tropic.fork q5 3 (fun h =>
                                              Tropic.Op.inv q5 (hnatCast n)) fun h => c)) }) 1 (c / hnatCast n) 11 rfl rfl
                                            have q25 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => c / hnatCast n) (Tropic.fork q5 2 (fun h => hnatCast n) (Tropic.fork q5 3 (fun h =>
                                              Tropic.Op.inv q5 (hnatCast n)) fun h => c)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))))) 11 rfl rfl
                                            have q27 := fun (q1 : ¬Grow 2 (c / hnatCast n) 1) => have q20 := (fun (q18 : Tropic.Good q5 false false c) => have q19 := (Tropic.Step.prod_left q5 c (Tropic.Op.inv q5 (hnatCast n))
                                              (c / hnatCast n) (Tropic.Op.divRow q5 c (hnatCast n)) q18 :); (Tropic.Step.cmp_z _ q10 _ q6 q1 q19 :) :); have q21 := (Tropic.Mag.weak _ _ _ q10 _ _
                                              (@Tropic.spot_intro q5 _ 4 c 11 rfl rfl) _ _ q12 hb q20 (Tropic.Mag.rootMark q5 q10) :); have q22 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q10 _ (@Tropic.Mag.ofMul q5 _ c _
                                              (@Tropic.spot_intro q5 _ 4 c 11 rfl rfl) _ _ q13 _ _ (@Tropic.spot_intro q5 _ 1 _ 11 rfl rfl) (@Tropic.Op.divRow q5 c _) (@Tropic.Step.cmp_z q5 q10 _ q6 q1))) _ q21 :);
                                              have q26 := (Tropic.Mag.forceOut _ _ _ q10 _ _ q23 _ _ q24 q1 q8 _ (Tropic.Mag.plus _ _ _ _ q17 _ q22) q25 :); (Tropic.Mag.finish _ _ q26 :)
                                            exact Classical.byContradiction q27))
  have hn' := cast_pos hn
  have hd0 : 0 ≤ d := (HasSt.zero.le hd).mpr (.of_le (div_nonneg hc hn'.le))
  refine ⟨d+1, by linarith, fun p v => divAt_iff.mpr fun i j g => ?_⟩
  rw [qLog_neg, neg_neg]
  have e : c < qLog n p (d+1) := (div_lt_div_iff_of_pos_right hn').mp
    (hasSt_lt hd (qLog_hasSt hn p (d+1)) (by linarith))
  (suffices q0 : ∀ {S : Type} {A : Matrix S S (MonoidAlgebra K G)} (c : ℝ), (∀ (i j : S) (g : G) (v : Place K), DFunLike.coe (Place.abs v) (DFunLike.coe (A i j).coeff g) ≤ Real.exp c) → ∀ (capture : ℝ), c < capture → ∀ (i j : S)
     (g : G), ‖DFunLike.coe v (DFunLike.coe (A i j).coeff g)‖ ≤ Real.exp capture from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _ _ _ _ _
      let q10 := opObj S K G
      let q21 := qLog n p (d + 1)
      have q45 := primeFact p
      have q46 := FinEmb._proof_1 p
      have q47 := FinEmb._proof_2 p
      have q48 := FinEmb._proof_3 p
      have q73 := fun (q1 : ShelfModel.Stage) => have q71 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q5 :); have q70 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) (MonoidAlgebra K G)) (q9 : Rep q7.stage A q8) => have q13 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2
        (MonoidAlgebra K G)) q10 _ A _ q8 q13 q9 :); have q68 := (fun (q11 : ShelfModel.Sample → ℝ) (q12 : Rep q7.stage c q11) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ c _ q11 q14 q12 :);
        have q16 := (@Transfer.Prog.tr_readProp q7.stage ((_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) × ℝ) (fun ρ => ∀ (i j : ρ.1.1.2) (g : G) (v : Place K), DFunLike.coe (Place.abs v) (DFunLike.coe
        (ρ.1.2 i j).coeff g) ≤ Real.exp ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2
        (MonoidAlgebra K G)) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) A) c) (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run i)⟩, q8 i⟩, q11 i⟩) q15 :); have q67 := (fun (q17 : Reidx q7.stage)
        (q18 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q7.run (q17.run i))) (g : G) (v : Place K), DFunLike.coe (Place.abs v) (DFunLike.coe (q8 (q17.run i) i_1 j).coeff g) ≤ Real.exp (q11 (q17.run i))) =>
        have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ c _ (fun i => q11 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q12 q17) :); have q65 := (fun (q19 : ShelfModel.Sample → ℝ)
        (q20 : Rep q17.stage q21 q19) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q21 _ q19 q22 q20 :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q23 :); have q64 := (fun
        (q25 : Reidx q17.stage) (q26 : ∀ (i : ShelfModel.Sample), q11 (q17.run (q25.run i)) < q19 (q25.run i)) => have q62 := (fun (q27 : Reidx q25.stage) (q28 : (i : ShelfModel.Sample) → q2 (q7.run (q17.run (q25.run (q27.run i)))))
        (q29 : Rep q27.stage i q28) => have q30 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q17) q25) q27 :); have q61 := (fun (q31 : Reidx q27.stage) (q32 : (i : ShelfModel.Sample) → q2 (q7.run (q17.run (q25.run (q27.run
        (q31.run i)))))) (q33 : Rep q31.stage j q32) => have q36 := (Rep.reidx (@Rep.reidx _ q10 _ A _ (@Rep.reidx _ q10 _ A _ (@Rep.reidx _ q10 _ A q8 q9 q17) q25) q27) q31 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q17.run (q25.run (q27.run (q31.run i)))))) (@Transfer.Prog.models_empty q31.stage) (@Rep.reidx _ _ _ S _ q30 q31) :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q10 _ A _ (fun i => q8 (q17.run (q25.run (q27.run (q31.run i))))) q37 q36 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ i _ (fun i => q28 (q31.run i)) q38
        (@Rep.reidx _ S _ i q28 q29 q31) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ j _ q32 q39 q33 :); have q50 := (Rep.reidx (Rep.reidx (Rep.reidx q20 q25) q27) q31 :); have q51 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) (fixed ℝ) _ q21 _ (fun i => q19 (q25.run (q27.run (q31.run i)))) (@Transfer.Prog.models_empty q31.stage) q50 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 q21) _ q51 :); have q59 := (fun
        (q34 : ShelfModel.Sample → G) (q35 : Rep q31.stage g q34) => have q41 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ g _ q34 q40 q35 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _
        (@coeff._proof_1 S K G qi1 A i j g) _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ (coeff A i j g) _ (fun i => DFunLike.coe (q8 (q17.run (q25.run (q27.run (q31.run i)))) (q28 (q31.run i)) (q32 i)).coeff
        (q34 i)) (@Transfer.Prog.models_empty q31.stage) q42 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@vn._proof_1 K qi1 p v (coeff A i j g)) _ q43 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (vn v
        (coeff A i j g)) _ (fun i => ‖DFunLike.coe v (DFunLike.coe (q8 (q17.run (q25.run (q27.run (q31.run i)))) (q28 (q31.run i)) (q32 i)).coeff (q34 i))‖) (@Transfer.Prog.models_empty q31.stage) q44 :);
        have q53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hexp q21) _ (fun i => Real.exp (q19 (q25.run (q27.run (q31.run i))))) q49 q52 :); have q54 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q53 :);
        have q57 := (fun (q55 : ShelfModel.Sample) => q0 _ (q18 (q25.run (q27.run (q31.run q55)))) _ (q26 (q27.run (q31.run q55))) (q28 (q31.run q55)) (q32 q55) (q34 q55) :); (Transfer.doneBase q31.stage _
        (Transfer.finish _ _ q54 q57) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31.stage Type G) q59 :) :); (Transfer.discharge _ _ _ _ _ q30 q61 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q7) q17) q25) q62 :) :); (Transfer.dischargeProof _ _ _ e _ q24 q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17.stage Type ℝ) q65 :) :); (Transfer.dischargeProof _ _ _ k _ q16 q67 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type ℝ) q68 :) :); (Transfer.discharge _ _ q10 _ _ q6 q70 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q71 :)
      exact Transfer.doneClose _ _ q73); rename_i qc3 _ qc1 qc0; clear S qc3 A qc1 qc0 exists_divAt h c hc hb k d hd hd0 i j g e; intro S A c k capture e i j g)
  exact (k i j g (.fin ⟨_,v⟩)).trans (Real.exp_le_exp.mpr e.le)

theorem Rat.exists_integralAt (h : A.Rat n) (p : Nat.Primes) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ v : FinEmb K p, (qpow n p d * A).IntegralAt v := by
  obtain ⟨d,hd,k⟩ := h.exists_divAt
  exact ⟨d,hd,fun v => by simpa [DivAt] using k p v⟩

open NumberField

theorem scalar_std_good_cost {x : K} (hx : IsIntegral ℤ x) :
    (scalar (std x) : Op S K G).Good n ∧ (scalar (std x) : Op S K G).cost n ≤ 0 := by
  obtain ⟨c,h⟩ := Finite.exists_le (fun v : Arch K => ‖v x‖)
  refine Bdd.good (bdd_scalar (x := std (max c 0)) ?_) (pure_scalar _).supp
    (integral_scalar (by (suffices q0 : IsIntegral ℤ x from (by
                             set_option backward.isDefEq.respectTransparency false in
                             rename_i qi1 _ _ _ _ _
                             have q2 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                             have q3 := Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ (std x) _ (fun i => x) q2 (@Transfer.tr_std ShelfModel.Stage.first K x)
                             have q4 := Transfer.Prog.tr_readProp _ (fun ρ => IsIntegral ℤ ρ.2) _ _ q3
                             exact Transfer.finish (hIntegral (std x)) _ q4 (fun (q1 : ShelfModel.Sample) => q0))); exact hx)) (st_std_div (Fits.large S) _) le_rfl
  (suffices q0 : ∀ (v : Arch K), ‖DFunLike.coe v x‖ ≤ Real.exp (max c 0) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _ _ _ _ _
      have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
      have q2 := Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ (std x) _ (fun i => x) q1 (@Transfer.tr_std ShelfModel.Stage.first K x)
      have q3 := @Transfer.tr_std ShelfModel.Stage.first ℝ (max c 0)
      have q4 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std (max c 0)) _ (fun i => max c 0) q2 q3
      have q5 := Transfer.Prog.tr_readProp _ (fun ρ => ∀ (v : Arch K), ‖DFunLike.coe v ρ.1.2‖ ≤ Real.exp ρ.2) _ _ q4
      exact Transfer.finish (archBdd (std x) (std (max c 0))) _ q5 (fun (q6 : ShelfModel.Sample) => q0)))
  intro v
  linarith [h v, le_max_left c (0 : ℝ), Real.add_one_le_exp (max c 0)]

theorem rat_scalar_std (x : K) : (scalar (std x) : Op S K G).Rat n := by
  obtain ⟨⟨a,b⟩,h⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) x
  refine ⟨std ((b.1 : 𝓞 K) : K), ?_, (scalar_std_good_cost b.1.property).1, ?_⟩
  · (suffices q0 : ¬RingOfIntegers.val b.val = 0 from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 _ _ _ _ _
        have q1 := @Transfer.tr_std ShelfModel.Stage.first K (RingOfIntegers.val b.val)
        have q2 := Transfer.tr_eq _ _ _ _ _ _ q1 (@Transfer.tr_std ShelfModel.Stage.first K 0)
        exact Transfer.finish _ _ (Transfer.tr_not _ _ q2) (fun (q3 : ShelfModel.Sample) => q0)))
    intro e
    exact nonZeroDivisors.ne_zero b.property (Subtype.ext e)
  rw [←scalar_mul, mul_comm, ←std_mul]
  have he : x * ((b.1 : 𝓞 K) : K) = a := h
  rw [he]
  exact (scalar_std_good_cost a.property).1

end OAI.NumberTheory.ShaFiniteness.Op
