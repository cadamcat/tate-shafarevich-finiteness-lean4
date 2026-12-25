-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Op.Rat
public import OAI.NumberTheory.ShaFiniteness.Op.Exponent

/-! # Prime powers for operators -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.RankCircuits NSA Growth

open Op

variable {K : Type} [Field K] [NumberField K]
variable (n : ℕˢ) (p : Nat.Primes) (d e : ℝ)

theorem qScalar_ne_zero : (qScalar n p d : Hy K) ≠ 0 := by
  unfold qScalar
  (suffices qqq0 : ∀ (capture : ℤ), ¬HPow.hPow (α := K) (Nat.cast (p.val (p := fun (p : ℕ) => Nat.Prime p))) capture = OfNat.ofNat (nat_lit 0) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qqi1 _
      have qq11 := fun (qq1 : ShelfModel.Stage) => have qq9 := (fun (qq2 : ShelfModel.Sample → ℤ) (qq3 : Rep qq1 ((qExponent n p).toFun d) qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _
        ((qExponent n p).toFun d) _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.rep_read _ _ _ _ _ (@qScalar._proof_1 K qqi1 n p d) _ qq4 :); have qq6 := (Transfer.tr_eq _ _ _ _ _ _ qq5
        (@Transfer.tr_std qq1 K 0) :); have qq8 := (Transfer.finish _ _ (Transfer.tr_not _ _ qq6) (fun (qq7 : ShelfModel.Sample) => qqq0 (qq2 qq7)) :); (Transfer.doneBase qq1 _ qq8 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℤ) qq9 :)
      exact Transfer.doneClose _ _ qq11); intro capture)
  exact zpow_ne_zero _ (by exact_mod_cast p.property.ne_zero)

@[simp] theorem qScalar_zero : (qScalar n p 0 : Hy K) = 1 := by
  unfold qScalar
  have h := map_zero (qExponent n p)
  (suffices qqq0 : ∀ (capture : ℤ), capture = OfNat.ofNat (nat_lit 0) → HPow.hPow (α := K) (Nat.cast (p.val (p := fun (p : ℕ) => Nat.Prime p))) capture = OfNat.ofNat (nat_lit 1) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qqi1 _
      have qq15 := fun (qq1 : ShelfModel.Stage) => have qq13 := (fun (qq2 : ShelfModel.Sample → ℤ) (qq3 : Rep qq1 ((qExponent n p).toFun 0) qq2) => have qq4 := (Transfer.tr_eq _ _ _ _ _ _ qq3 (@Transfer.tr_std qq1 ℤ 0) :); have qq12 := (fun
        (qq5 : Reidx qq1) (qq6 : ∀ (i : ShelfModel.Sample), qq2 (qq5.run i) = 0) => have qq7 := (Transfer.Prog.rep_read _ _ _ _ _ (@qScalar._proof_1 K qqi1 n p 0) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx qq1 _ _ _ qq2 qq3 qq5)) :); have qq8 := (Transfer.tr_eq _ _ _ _ _ _ qq7 (@Transfer.tr_std qq5.stage K 1) :); have qq10 := (fun (qq9 : ShelfModel.Sample) => qqq0 _ (qq6 qq9) :);
        (Transfer.doneBase qq5.stage _ (Transfer.finish _ _ qq8 qq10) :) :); (Transfer.dischargeProof _ _ _ h _ qq4 qq12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℤ) qq13 :)
      exact Transfer.doneClose _ _ qq15); clear h; intro capture h)
  rw [h]
  exact zpow_zero _

theorem qScalar_add : (qScalar n p (d+e) : Hy K) = qScalar n p d * qScalar n p e := by
  unfold qScalar
  have h := map_add (qExponent n p) d e
  (suffices qqq0 : ∀ (capture : ℤ), ∀ (x10 : ℤ), ∀ (x11 : ℤ), (@Eq ℤ capture (@HAdd.hAdd ℤ ℤ ℤ (@instHAdd ℤ Int.instAddMonoid.toAdd) x10 x11)) → @Eq K (Nat.cast p.val ^ capture) (Nat.cast p.val ^ x10 * Nat.cast p.val ^ x11) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qqi1 _
      have qq8 := @instAddHy._proof_1 ℤ Int.instAddMonoid.toAdd (DFunLike.coe (qExponent n p) d) (DFunLike.coe (qExponent n p) e)
      have qq13 := @qScalar._proof_1 K qqi1 n p d
      let qq14 := Transfer.Prog.read ((_ : PUnit.{1}) × ℤ) (fun ρ => K) (fun ρ => Nat.cast p.val ^ ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty ((qExponent n p).toFun d)) (fixed K) qq13
      have qq15 := @qScalar._proof_1 K qqi1 n p e
      let qq16 := Transfer.Prog.read ((_ : PUnit.{1}) × ℤ) (fun ρ => K) (fun ρ => Nat.cast p.val ^ ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty ((qExponent n p).toFun e)) (fixed K) qq15
      have qq17 := @instMulHy._proof_1 K instDistribOfSemiring.toMul qq14 qq16
      have qq32 := fun (qq1 : ShelfModel.Stage) => have qq30 := (fun (qq2 : ShelfModel.Sample → ℤ) (qq3 : Rep qq1 ((qExponent n p).toFun (d + e)) qq2) => have qq28 := (fun (qq4 : ShelfModel.Sample → ℤ) (qq5 : Rep qq1
        ((qExponent n p).toFun d) qq4) => have qq26 := (fun (qq6 : ShelfModel.Sample → ℤ) (qq7 : Rep qq1 ((qExponent n p).toFun e) qq6) => have qq9 := (Transfer.Prog.rep_read _ _ _ _ _ qq8 _ (@Transfer.Prog.models_push qq1 _ _ _ _ _ _ qq6
        (@Transfer.Prog.models_push qq1 (PUnit.{1}) _ _ _ _ _ qq4 (@Transfer.Prog.models_empty qq1) qq5) qq7) :); have qq24 := (fun (qq10 : Reidx qq1) (qq11 : ∀ (i : ShelfModel.Sample), qq2 (qq10.run i) = qq4 (qq10.run i) + qq6
        (qq10.run i)) => have qq12 := (Transfer.Prog.rep_read _ _ _ _ _ (@qScalar._proof_1 K qqi1 n p (d + e)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx qq1 _ _ _ qq2 qq3 qq10)) :);
        have qq18 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ qq14 _ (fun i => Nat.cast p.val ^ qq4 (qq10.run i)) (@Transfer.Prog.models_empty qq10.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ qq13 _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq10.stage) (@Rep.reidx qq1 _ _ _ qq4 qq5 qq10))) :); have qq19 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ qq16 _ (fun i =>
        Nat.cast p.val ^ qq6 (qq10.run i)) qq18 (@Transfer.Prog.rep_read _ _ _ _ _ _ qq15 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq10.stage) (@Rep.reidx qq1 _ _ _ qq6 qq7 qq10))) :);
        have qq20 := (Transfer.tr_eq _ _ _ _ _ _ qq12 (Transfer.Prog.rep_read _ _ _ _ _ qq17 _ qq19) :); have qq22 := (fun (qq21 : ShelfModel.Sample) => qqq0 _ _ _ (qq11 qq21) :); (Transfer.doneBase qq10.stage _
        (Transfer.finish _ _ qq20 qq22) :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_eq _ _ _ _ _ _ qq3 qq9) qq24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℤ) qq26 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℤ) qq28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℤ) qq30 :)
      exact Transfer.doneClose _ _ qq32); clear h; intro capture capture capture h)
  rw [h]
  exact zpow_add₀ (by exact_mod_cast p.property.ne_zero) _ _

theorem qScalar_neg : (qScalar n p (-d) : Hy K) = (qScalar n p d)⁻¹ := by
  unfold qScalar
  have h := map_neg (qExponent n p) d
  (suffices qqq0 : ∀ (capture : ℤ), ∀ (x9 : ℤ), (@Eq ℤ capture (@Neg.neg ℤ (@NegZeroClass.toNeg ℤ (@SubNegZeroMonoid.toNegZeroClass ℤ (@SubtractionMonoid.toSubNegZeroMonoid ℤ
     (@AddGroup.toSubtractionMonoid ℤ Int.instAddCommGroup.toAddGroup)))) x9)) → @Eq K (Nat.cast p.val ^ capture) ((Nat.cast p.val ^ x9)⁻¹) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qqi1 _
      have qq6 := @instNegHy._proof_1 ℤ SubtractionMonoid.toSubNegZeroMonoid.toNegZeroClass.toNeg (DFunLike.coe (qExponent n p) d)
      have qq12 := @qScalar._proof_1 K qqi1 n p d
      let qq13 := Transfer.Prog.read ((_ : PUnit.{1}) × ℤ) (fun ρ => K) (fun ρ => Nat.cast p.val ^ ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty ((qExponent n p).toFun d)) (fixed K) qq12
      have qq14 := @instInvHy._proof_1 K DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toInv qq13
      have qq25 := fun (qq1 : ShelfModel.Stage) => have qq23 := (fun (qq2 : ShelfModel.Sample → ℤ) (qq3 : Rep qq1 ((qExponent n p).toFun (-d)) qq2) => have qq21 := (fun (qq4 : ShelfModel.Sample → ℤ) (qq5 : Rep qq1
        ((qExponent n p).toFun d) qq4) => have qq7 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (DFunLike.coe (qExponent n p) d) _ qq4 (@Transfer.Prog.models_empty qq1) qq5 :); have qq8 := (Transfer.tr_eq _ _ _ _ _ _ qq3
        (Transfer.Prog.rep_read _ _ _ _ _ qq6 _ qq7) :); have qq20 := (fun (qq9 : Reidx qq1) (qq10 : ∀ (i : ShelfModel.Sample), qq2 (qq9.run i) = -qq4 (qq9.run i)) => have qq11 := (Transfer.Prog.rep_read _ _ _ _ _
        (@qScalar._proof_1 K qqi1 n p (-d)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx qq1 _ _ _ qq2 qq3 qq9)) :); have qq15 := (Transfer.Prog.models_push _ (fun ρ => K)
        (fixed K) _ qq13 _ (fun i => Nat.cast p.val ^ qq4 (qq9.run i)) (@Transfer.Prog.models_empty qq9.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ qq12 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty qq9.stage) (@Rep.reidx qq1 _ _ _ qq4 qq5 qq9))) :); have qq16 := (Transfer.tr_eq _ _ _ _ _ _ qq11 (Transfer.Prog.rep_read _ _ _ _ _ qq14 _ qq15) :); have qq18 := (fun (qq17 : ShelfModel.Sample) =>
        qqq0 _ _ (qq10 qq17) :); (Transfer.doneBase qq9.stage _ (Transfer.finish _ _ qq16 qq18) :) :); (Transfer.dischargeProof _ _ _ h _ qq8 qq20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℤ) qq21 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℤ) qq23 :)
      exact Transfer.doneClose _ _ qq25); clear h; intro capture capture h)
  rw [h]
  exact zpow_neg _ _

private theorem exp_zpow_log (p : Nat.Primes) (k : ℤ) :
    Real.exp ((k : ℝ)*Real.log p.val) = (p.val : ℝ)^k := by
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  rw [←Real.log_zpow, Real.exp_log (zpow_pos hp _)]

theorem qScalar_arch :
    (Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × K) × ℝ) (fun ρ => ∀ (v : Arch K), ‖DFunLike.coe v (delta% (delta% ρ.1).2)‖ = Real.exp (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × K) (fun ρ => ℝ) (fixed ℝ)
      (Transfer.Prog.push PUnit.{1} (fun ρ => K) (fixed K) Transfer.Prog.empty (qScalar n p d)) (qLog n p d))) := by
  unfold qScalar qLog
  (suffices qqq0 : ∀ (capture : ℤ) (v : Arch K), ‖DFunLike.coe v (Nat.cast p.val ^ capture)‖ = Real.exp (Int.cast capture * Real.log (Nat.cast p.val)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qqi1 _
      let qq4 := (qExponent n p).toFun d
      have qq7 := @qScalar._proof_1 K qqi1 n p d
      let qq9 := DFunLike.coe (qExponent n p) d
      let qq10 : (Hy ℝ) := hintCast qq9
      let qq11 := std (Real.log (Nat.cast p.val))
      have qq25 := fun (qq1 : ShelfModel.Stage) => have qq15 := (@Transfer.tr_std qq1 ℝ (Real.log (Nat.cast p.val)) :); have qq23 := (fun (qq2 : ShelfModel.Sample → ℤ) (qq3 : Rep qq1 qq4 qq2) => have qq5 := (Transfer.Prog.models_push _
        (fun ρ => ℤ) (fixed ℤ) _ qq4 _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq6 := (Transfer.Prog.rep_read _ _ _ _ _ (@qScalar._proof_1 K qqi1 n p d) _ qq5 :); have qq8 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _
        (Transfer.Prog.read ((_ : PUnit.{1}) × ℤ) (fun ρ => K) (fun ρ => Nat.cast p.val ^ ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty qq4) (fixed K) qq7) _ (fun i => Nat.cast p.val ^ qq2 i)
        (@Transfer.Prog.models_empty qq1) qq6 :); have qq12 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ qq9 _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq13 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hintCast._proof_1 ℝ Real.instIntCast qq9) _ qq12 :); have qq14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ qq10 _ (fun i => Int.cast (qq2 i)) (@Transfer.Prog.models_empty qq1) qq13 :);
        have qq16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ qq11 _ (fun i => Real.log (Nat.cast p.val)) qq14 qq15 :); have qq17 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul qq10 qq11) _ qq16 :);
        have qq18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (qq10 * qq11) _ (fun i => Int.cast (qq2 i) * Real.log (Nat.cast p.val)) qq8 qq17 :); have qq19 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ∀ (v : Arch K), ‖DFunLike.coe v ρ.1.2‖ = Real.exp ρ.2) _ _ qq18 :); have qq21 := (fun (qq20 : ShelfModel.Sample) => qqq0 (qq2 qq20) :); (Transfer.doneBase qq1 _ (Transfer.finish _ _ qq19 qq21) :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℤ) qq23 :)
      exact Transfer.doneClose _ _ qq25); intro capture)
  intro v
  rw [exp_zpow_log, map_zpow₀, map_natCast, norm_zpow, Complex.norm_natCast]

theorem vn_qScalar (v : FinEmb K p) :
    vn v (qScalar n p d) = hexp (-qLog n p d) := by
  unfold qScalar qLog
  (suffices q0 : ∀ (capture : ℤ), ‖DFunLike.coe v (Nat.cast p.val ^ capture)‖ = Real.exp (-(Int.cast capture * Real.log (Nat.cast p.val))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _
      have q4 := @qScalar._proof_1 K qi1 n p d
      let q5 := Transfer.Prog.read ((_ : PUnit.{1}) × ℤ) (fun ρ => K) (fun ρ => Nat.cast p.val ^ ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty ((qExponent n p).toFun d)) (fixed K) q4
      let q8 := DFunLike.coe (qExponent n p) d
      let q9 : (Hy ℝ) := hintCast q8
      let q10 := std (Real.log (Nat.cast p.val))
      let q11 := q9 * q10
      let q12 := -q11
      have q28 := fun (q1 : ShelfModel.Stage) => have q16 := (@Transfer.tr_std q1 ℝ (Real.log (Nat.cast p.val)) :); have q26 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 ((qExponent n p).toFun d) q2) =>
        have q6 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ q5 _ (fun i => Nat.cast p.val ^ q2 i) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_read q1 _ _ _ _ _ q4 _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@vn._proof_1 K qi1 p v q5) _ q6 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q8 _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast q8) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q9 _ (fun i => Int.cast
        (q2 i)) (@Transfer.Prog.models_empty q1) q14 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q10 _ (fun i => Real.log (Nat.cast p.val)) q15 q16 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℝ Real.instMul q9 q10) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q11 _ (fun i => Int.cast (q2 i) * Real.log (Nat.cast p.val)) (@Transfer.Prog.models_empty q1) q18 :);
        have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegHy._proof_1 ℝ Real.instNeg q11) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q12 _ (fun i => -(Int.cast (q2 i) * Real.log (Nat.cast p.val)))
        (@Transfer.Prog.models_empty q1) q20 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 q12) _ q21 :); have q23 := (Transfer.tr_eq _ _ (vn v q5) (hexp q12) _ _ q7 q22 :); have q25 := (Transfer.finish _ _ q23 (fun
        (q24 : ShelfModel.Sample) => q0 (q2 q24)) :); (Transfer.doneBase q1 _ q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q26 :)
      exact Transfer.doneClose _ _ q28); intro capture)
  rw [Real.exp_neg, exp_zpow_log, map_zpow₀, map_natCast, norm_zpow, cp_norm_p, inv_zpow]

theorem cp_unit_other (p q : Nat.Primes) (h : p ≠ q) : ‖(p.val : Cp q)‖ = 1 :=
  cp_norm_nat_unit.mpr fun hd => h (Subtype.ext
    ((Nat.prime_dvd_prime_iff_eq q.property p.property).mp hd).symm)

theorem vn_qScalar_other {q : Nat.Primes} (v : FinEmb K q) (h : p ≠ q) :
    vn v (qScalar n p d) = 1 := by
  unfold qScalar
  (suffices qqq0 : ∀ (capture : ℤ), ‖DFunLike.coe v (Nat.cast p.val ^ capture)‖ = 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qqi1 _
      have qq4 := @qScalar._proof_1 K qqi1 n p d
      let qq5 := Transfer.Prog.read ((_ : PUnit.{1}) × ℤ) (fun ρ => K) (fun ρ => Nat.cast p.val ^ ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty ((qExponent n p).toFun d)) (fixed K) qq4
      have qq13 := fun (qq1 : ShelfModel.Stage) => have qq11 := (fun (qq2 : ShelfModel.Sample → ℤ) (qq3 : Rep qq1 ((qExponent n p).toFun d) qq2) => have qq6 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ qq5 _ (fun i =>
        Nat.cast p.val ^ qq2 i) (@Transfer.Prog.models_empty qq1) (@Transfer.Prog.rep_read qq1 _ _ _ _ _ qq4 _ (@Transfer.Prog.models_push qq1 (PUnit.{1}) _ _ _ _ _ qq2 (@Transfer.Prog.models_empty qq1) qq3)) :);
        have qq7 := (Transfer.Prog.rep_read _ _ _ _ _ (@vn._proof_1 K qqi1 q v qq5) _ qq6 :); have qq8 := (Transfer.tr_eq _ _ (vn v qq5) _ _ _ qq7 (@Transfer.tr_std qq1 ℝ 1) :); have qq10 := (Transfer.finish _ _ qq8 (fun
        (qq9 : ShelfModel.Sample) => qqq0 (qq2 qq9)) :); (Transfer.doneBase qq1 _ qq10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℤ) qq11 :)
      exact Transfer.doneClose _ _ qq13); intro capture)
  rw [map_zpow₀, map_natCast, norm_zpow, cp_unit_other p q h, one_zpow]

theorem qScalar_archBdd : archBdd (qScalar n p d : Hy K) (qLog n p d) := by
  have h := qScalar_arch (K := K) n p d
  (suffices qqq0 : ∀ (capture : K) (capture_1 : ℝ), (∀ (v : Arch K), ‖DFunLike.coe v capture‖ = Real.exp capture_1) → ∀ (v : Arch K), ‖DFunLike.coe v capture‖ ≤ Real.exp capture_1 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qqi1 _
      have qq22 := fun (qq1 : ShelfModel.Stage) => have qq20 := (fun (qq2 : ShelfModel.Sample → K) (qq3 : Rep qq1 (I := fixed K) (α := fun (i : ShelfModel.Sample) => K) (qScalar n p d) qq2) => have qq6 := (Transfer.Prog.models_push _
        (fun ρ => K) (fixed K) _ (qScalar n p d) _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq18 := (fun (qq4 : ShelfModel.Sample → ℝ) (qq5 : Rep qq1 (qLog n p d) qq4) => have qq7 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ (qLog n p d) _ qq4 qq6 qq5 :); have qq8 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (v : Arch K), ‖DFunLike.coe v ρ.1.2‖ = Real.exp ρ.2) _ _ qq7 :); have qq17 := (fun (qq9 : Reidx qq1) (qq10 : ∀ (i : ShelfModel.Sample)
        (v : Arch K), ‖DFunLike.coe v (qq2 (qq9.run i))‖ = Real.exp (qq4 (qq9.run i))) => have qq11 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ (qScalar n p d) _ (fun i => qq2 (qq9.run i))
        (@Transfer.Prog.models_empty qq9.stage) (Rep.reidx qq3 qq9) :); have qq12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (qLog n p d) _ (fun i => qq4 (qq9.run i)) qq11 (Rep.reidx qq5 qq9) :);
        have qq13 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (v : Arch K), ‖DFunLike.coe v ρ.1.2‖ ≤ Real.exp ρ.2) _ _ qq12 :); have qq15 := (fun (qq14 : ShelfModel.Sample) => qqq0 _ _ (qq10 qq14) :); have qq16 := (Transfer.finish (archBdd
        (K := K) (qScalar n p d) (qLog n p d)) _ qq13 qq15 :); (Transfer.doneBase qq9.stage _ qq16 :) :); (Transfer.dischargeProof _ _ _ h _ qq8 qq17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℝ) qq18 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type K) qq20 :)
      exact Transfer.doneClose _ _ qq22); clear h; intro capture capture h)
  exact fun v => (h v).le

theorem qScalar_hIntegral {n : ℕˢ} (hn : 1 ≺ (n : ℝˢ)) (p : Nat.Primes) {d : ℝ} (hd : 0 ≤ d) :
    hIntegral (qScalar n p d : Hy K) := by
  have h := qExponent_nonneg hn p hd
  unfold qScalar
  (suffices qqq0 : ∀ (capture : ℤ), OfNat.ofNat (nat_lit 0) ≤ capture → IsIntegral ℤ (HPow.hPow (α := K) (Nat.cast (p.val (p := fun (p : ℕ) => Nat.Prime p))) capture) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qqi1 _
      let qq4 := (qExponent n p).toFun d
      have qq12 := @qScalar._proof_1 K qqi1 n p d
      let qq13 := Transfer.Prog.read ((_ : PUnit.{1}) × ℤ) (fun ρ => K) (fun ρ => Nat.cast p.val ^ ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty qq4) (fixed K) qq12
      have qq22 := fun (qq1 : ShelfModel.Stage) => have qq5 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty qq1) (@Transfer.tr_std qq1 ℤ 0) :); have qq20 := (fun
        (qq2 : ShelfModel.Sample → ℤ) (qq3 : Rep qq1 qq4 qq2) => have qq6 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (DFunLike.coe (qExponent n p) d) _ qq2 qq5 qq3 :); have qq7 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ qq6 :); have qq19 := (fun (qq8 : Reidx qq1) (qq9 : ∀ (i : ShelfModel.Sample), 0 ≤ qq2 (qq8.run i)) => have qq10 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ qq4 _ (fun i => qq2 (qq8.run i))
        (@Transfer.Prog.models_empty qq8.stage) (Rep.reidx qq3 qq8) :); have qq11 := (Transfer.Prog.rep_read _ _ _ _ _ (@qScalar._proof_1 K qqi1 n p d) _ qq10 :); have qq14 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ qq13 _
        (fun i => Nat.cast p.val ^ qq2 (qq8.run i)) (@Transfer.Prog.models_empty qq8.stage) qq11 :); have qq15 := (Transfer.Prog.tr_readProp _ (fun ρ => IsIntegral ℤ ρ.2) _ _ qq14 :); have qq17 := (fun (qq16 : ShelfModel.Sample) => qqq0 _
        (qq9 qq16) :); (Transfer.doneBase qq8.stage _ (Transfer.finish (hIntegral qq13) _ qq15 qq17) :) :); (Transfer.dischargeProof _ _ _ h _ qq7 qq19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℤ) qq20 :)
      exact Transfer.doneClose _ _ qq22); clear h; intro capture h)
  rw [←Int.toNat_of_nonneg h, zpow_natCast]
  exact (isIntegral_natCast _).pow _

namespace Op

variable {S : NSA.Obj.{0}} {G : Type} [Group G] [HIdx S]

@[simp] theorem scalar_qpow : (qpow n p d : Op S K G).Scalar := scalar_scalar _

@[simp] theorem pure_qpow : (qpow n p d : Op S K G).Pure := pure_scalar _

theorem qpow_commute (A : Op S K G) : Commute (qpow n p d) A := scalar_commute _ _

@[simp] theorem qpow_zero : qpow n p 0 = (1 : Op S K G) := by simp [qpow]

theorem qpow_add : qpow n p (d+e) = (qpow n p d * qpow n p e : Op S K G) := by
  simp [qpow, qScalar_add, scalar_mul]

@[simp] theorem qpow_neg_mul : qpow n p (-d) * qpow n p d = (1 : Op S K G) := by
  rw [←qpow_add]; simp

@[simp] theorem qpow_mul_neg : qpow n p d * qpow n p (-d) = (1 : Op S K G) := by
  rw [←qpow_add]; simp

@[simp] theorem qpow_left_neg (A : Op S K G) :
    qpow n p (-d) * (qpow n p d * A) = A := by rw [←mul_assoc, qpow_neg_mul, one_mul]

@[simp] theorem qpow_left_neg' (A : Op S K G) :
    qpow n p d * (qpow n p (-d) * A) = A := by rw [←mul_assoc, qpow_mul_neg, one_mul]

theorem integralAt_qpow_other {q : Nat.Primes} (v : FinEmb K q) (h : p ≠ q) :
    (qpow n p d : Op S K G).IntegralAt v :=
  integralAt_scalar (vn_qScalar_other n p d v h).le

theorem bdd_qpow : (qpow n p d : Op S K G).Bdd (qLog n p d) :=
  bdd_scalar (qScalar_archBdd ..)

theorem logHouse_qpow [Nonempty S] :
    (qpow n p d : Op S K G).logHouse = max 0 (qLog n p d) := by
  let Q := (qpow n p d : Op S K G)
  refine le_antisymm (logHouse_le_iff.mpr ⟨le_max_left ..,
    (bdd_qpow ..).mono (le_max_right ..)⟩) (max_le Q.logHouse_nonneg ?_)
  have h := bdd_scalar_iff.mp Q.bdd_logHouse
  have e := qScalar_arch (K := K) n p d
  (suffices q0 : ∀ (capture : K), ∀ {x16 : Type}, ∀ (x17 : Matrix x16 x16 (MonoidAlgebra K G)), (∀ (v : Arch K), ‖DFunLike.coe v capture‖ ≤ Real.exp
     (sInf {c | 0 ≤ c ∧ ∀ (i j : x16) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe
              (x17 i j).coeff g)‖ ≤ Real.exp c})) → ∀ (x19 : ℝ), (∀ (v : Arch K), ‖DFunLike.coe v capture‖ = Real.exp x19) → @LE.le ℝ instDistribLatticeOfLinearOrder.toSemilatticeInf.toLE x19
     (sInf {c | 0 ≤ c ∧ ∀ (i j : x16) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (x17 i j).coeff g)‖ ≤ Real.exp c}) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _ qi2 qi3 _
      have q43 := fun (q1 : ShelfModel.Stage) => have q41 := (fun (q2 : ShelfModel.Sample → K) (q3 : Rep q1 (I := fixed K) (α := fun (i : ShelfModel.Sample) => K) (qScalar n p d) q2) => have q39 := (fun (q4 : ShelfModel.Sample → Type)
        (q5 : Rep q1 S q4) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ S _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q7 :); have q38 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Matrix (q4
        (q9.run i)) (q4 (q9.run i)) (MonoidAlgebra K G)) (q11 : Rep q9.stage (I := opObj S K G) (α := fun (i : ShelfModel.Sample) => Matrix (q4 (q9.run i)) (q4 (q9.run i)) (MonoidAlgebra K G)) (qpow n p d) q10) =>
        have q12 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ (qScalar n p d) _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _
        (@logHouse._proof_1 S K G qi1 Q) _ (@Transfer.Prog.models_push _ _ _ _ _ Q _ q10 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ S _ _ (@Transfer.Prog.models_empty q9.stage) (@Rep.reidx q1 _ _ S q4 q5 q9)) q11) :);
        have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (logHouse Q) _ (fun i =>
        sInf {c | 0 ≤ c ∧ ∀ (i_1 j : q4 (q9.run i)) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (q10 i i_1 j).coeff g)‖ ≤ Real.exp c}) q12 q13 :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ∀ (v : Arch K), ‖DFunLike.coe v ρ.1.2‖ ≤ Real.exp ρ.2) _ _ q14 :); have q37 := (fun (q16 : Reidx q9.stage) (q17 : ∀ (i : ShelfModel.Sample) (v : Arch K), ‖DFunLike.coe v (q2 (q9.run (q16.run i)))‖ ≤ Real.exp
        (sInf {c | 0 ≤ c ∧ ∀ (i_1 j : q4 (q9.run (q16.run i))) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (q10 (q16.run i) i_1 j).coeff g)‖ ≤ Real.exp c})) => have q20 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _
        (qScalar n p d) _ (fun i => q2 (q9.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q3 q9) q16) :); have q35 := (fun (q18 : ShelfModel.Sample → ℝ) (q19 : Rep q16.stage (qLog n p d) q18) =>
        have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (qLog n p d) _ q18 q20 q19 :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (v : Arch K), ‖DFunLike.coe v ρ.1.2‖ = Real.exp ρ.2) _ _ q21 :); have q34 := (fun
        (q23 : Reidx q16.stage) (q24 : ∀ (i : ShelfModel.Sample) (v : Arch K), ‖DFunLike.coe v (q2 (q9.run (q16.run (q23.run i))))‖ = Real.exp (q18 (q23.run i))) => have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
        (qLog n p d) _ (fun i => q18 (q23.run i)) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx q19 q23) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q4 (q9.run (q16.run
        (q23.run i)))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q16) q23) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ (qpow n p d) _
        (fun i => q10 (q16.run (q23.run i))) q26 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q10 q11 q16) q23) :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@logHouse._proof_1 S K G qi1 (qpow n p d)) _ q27 :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (logHouse (S := S) (K := K) (G := G) (qpow n p d)) _ (fun i =>
        sInf {c | 0 ≤ c ∧ ∀ (i_1 j : q4 (q9.run (q16.run (q23.run i)))) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (q10 (q16.run (q23.run i)) i_1 j).coeff g)‖ ≤ Real.exp c}) q25 q28 :); have q30 := (Transfer.Prog.tr_readProp _
        (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q29 :); have q32 := (fun (q31 : ShelfModel.Sample) => q0 _ _ (q17 (q23.run q31)) _ (q24 q31) :); (Transfer.doneBase q23.stage _ (Transfer.finish _ _ q30 q32) :) :);
        (Transfer.dischargeProof _ _ _ e _ q22 q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16.stage Type ℝ) q35 :) :); (Transfer.dischargeProof _ _ _ h _ q15 q37 :) :); (Transfer.discharge _ _
        (opObj S K G) _ _ q8 q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type K) q41 :)
      exact Transfer.doneClose _ _ q43); rename_i qc1 qc0; clear S qc1 logHouse_qpow qc0 Q h e; intro capture S capture h capture e)
  obtain ⟨v⟩ : Nonempty (Arch K) := inferInstance
  exact Real.exp_le_exp.mp ((e v).symm.le.trans (h v))

variable [Fits S n]

theorem integral_qpow {d : ℝ} (hd : 0 ≤ d) : (qpow n p d : Op S K G).Integral :=
  integral_scalar (qScalar_hIntegral (Fits.large S) p hd)

theorem good_qpow {d : ℝ} (hd : 0 ≤ d) : (qpow n p d : Op S K G).Good n :=
  ((bdd_qpow n p d).good (pure_qpow ..).supp (integral_qpow n p hd)
    (qLog_hasSt (Fits.large S) p d) hd).1

theorem cost_qpow_max [Nonempty S] : (qpow n p d : Op S K G).cost n = max 0 d := by
  rw [cost, logHouse_qpow, ←max_div_div_right (cast_nonneg n), zero_div]
  exact (HasSt.zero.max (qLog_hasSt (Fits.large S) p d)).sts_eq

theorem cost_qpow [Nonempty S] {d : ℝ} (hd : 0 ≤ d) :
    (qpow n p d : Op S K G).cost n = d := by rw [cost_qpow_max, max_eq_right hd]

@[simp] theorem rat_qpow : (qpow n p d : Op S K G).Rat n := by
  rcases le_total 0 d with hd|hd
  · exact (good_qpow n p hd).rat
  · rw [←neg_neg d, qpow, qScalar_neg]
    exact (good_qpow n p (neg_nonneg.mpr hd)).rat.inv

end Op
end OAI.NumberTheory.ShaFiniteness
