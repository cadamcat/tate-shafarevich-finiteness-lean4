-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.Rectangle.MaskPage
public import OAI.NumberTheory.RankCircuits.Rectangle.Permit
public import OAI.NumberTheory.RankCircuits.Rectangle.Scalar

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

set_option synthInstance.maxSize 4096

namespace Params

variable (z : Params)

/-- Common normalized log width charge. -/
def credit := z.logSize z.bookingNum

theorem bookingNum_pos : 0 < z.bookingNum := by
  (suffices q0 : ∀ (capture : Finset Nat.Primes), ∀ (x3 : ℝ), ∀ (x4 : ℕ), @LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) (∏ p ∈ capture, p.val ^ ⌈x3 * Nat.cast x4⌉₊) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q21 := fun (q1 : ShelfModel.Stage) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q19 := (fun
        (q2 : ShelfModel.Sample → Finset Nat.Primes) (q3 : Rep q1 z.primes q2) => have q17 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 (floorWide z) q4) => have q15 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) =>
        have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (bookingNum._proof_1 z) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q6 (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2
        (@Transfer.Prog.models_empty q1) q3) q5) q7) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (bookingNum z) _ (fun i => ∏ p ∈ q2 i, p.val ^ ⌈q4 i * Nat.cast (q6 i)⌉₊ :) q8 q9 :);
        have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q10 :); have q13 := (fun (q12 : ShelfModel.Sample) => q0 (q2 q12) (q4 q12) (q6 q12) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q11 q13) :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q17 :) :);
        (Transfer.dischargeFixed _ _ (HFinset hPrimes) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type _))) q19 :)
      exact Transfer.doneClose _ _ q21); intro capture capture capture)
  exact Finset.prod_pos (fun p _ => pow_pos p.prop.pos _)

theorem bookingNum_dvd (p) (hp : z.Has p) :
    ∃ m : ℕˢ, z.bookingNum = p.nat ^ z.booking * m := by
  (suffices q0 : ∀ (capture : Finset Nat.Primes), ∀ p ∈ capture, ∀ (capture_1 : ℝ) (capture_2 : ℕ), ∃ m, ∏ p ∈ capture, p.val ^ ⌈capture_1 * Nat.cast capture_2⌉₊ = p.val ^ ⌈capture_1 * Nat.cast capture_2⌉₊ * m from (by
      set_option backward.isDefEq.respectTransparency false in
      have q25 := @instPowHy._proof_1 ℕ ℕ NPow.toPow (HPrime.nat p) (booking z)
      have q48 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ hPrimes _ (fun i => Nat.Primes) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Nat.Primes) :);
        have q46 := (fun (q2 : ShelfModel.Sample → Finset Nat.Primes) (q3 : Rep q1 z.primes q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset hPrimes) _ z.primes _ q2 q6 q3 :); have q44 := (fun
        (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) hPrimes _ p _ q4 q7 q5 :); have q9 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q8 :);
        have q43 := (fun (q10 : Reidx q1) (q11 : ∀ (i : ShelfModel.Sample), q4 (q10.run i) ∈ q2 (q10.run i)) => have q41 := (fun (q12 : ShelfModel.Sample → ℝ) (q13 : Rep q10.stage (floorWide z) q12) => have q39 := (fun
        (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q10.stage z.n q14) => have q34 := (fun (q16 : Obj.El (fixed ℕ)) (q17 : Reidx q10.stage) (q18 : ShelfModel.Sample → ℕ) (q19 : Rep q17.stage q16 q18) => have q20 := (Transfer.Prog.models_push _
        (fun ρ => Finset Nat.Primes) (HFinset hPrimes) _ z.primes _ (fun i => q2 (q10.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q3 q10) q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ (floorWide z) _ (fun i => q12 (q17.run i)) q20 (Rep.reidx q13 q17) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q14 (q17.run i)) q21 (Rep.reidx q15 q17) :);
        have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (bookingNum._proof_1 z) _ q22 :); have q24 := (@instMulHy._proof_1 ℕ instMulNat (HPrime.nat p ^ booking z :) q16 :); have q26 := (Transfer.Prog.models_push _ (fun ρ =>
        Nat.Primes) hPrimes _ p _ (fun i => q4 (q10.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q5 q10) q17) :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (HPrime.nat._proof_1 p) _ q26 :);
        have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q4 (q10.run (q17.run i))).val) (@Transfer.Prog.models_empty q17.stage) q27 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _
        (booking._proof_1 z) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q13 q17)) (Rep.reidx q15 q17)) :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (booking z) _ (fun i => ⌈q12 (q17.run i) * Nat.cast (q14 (q17.run i))⌉₊) q28 q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
        (HPrime.nat p ^ booking z :) _ (fun i => (q4 (q10.run (q17.run i))).val ^ ⌈q12 (q17.run i) * Nat.cast (q14 (q17.run i))⌉₊ :) (@Transfer.Prog.models_empty q17.stage) (Transfer.Prog.rep_read _ _ _ _ _ q25 _ q30) :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16 _ q18 q31 q19 :); (Transfer.tr_eq _ _ (bookingNum z) _ _ _ q23 (Transfer.Prog.rep_read _ _ _ _ _ q24 _ q32) :) :); have q35 := (@Transfer.tr_ex q10.stage
        (fixed ℕ) (fun i => ℕ) (fun m => bookingNum z = HPrime.nat p ^ booking z * m :) (fun i m => ∏ p ∈ q2 (q10.run i), p.val ^ ⌈q12 i * Nat.cast (q14 i)⌉₊ = (q4 (q10.run i)).val ^ ⌈q12 i * Nat.cast (q14 i)⌉₊ * m :)
        (@Transfer.tr_std q10.stage Type ℕ) q34 :); have q37 := (fun (q36 : ShelfModel.Sample) => q0 _ _ (q11 q36) (q12 q36) (q14 q36) :); (Transfer.doneBase q10.stage _ (Transfer.finish _ _ q35 q37) :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage Type ℕ) q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage Type ℝ) q41 :) :); (Transfer.dischargeProof _ _ _ hp _ q9 q43 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q44 :) :); (Transfer.dischargeFixed _ _ (HFinset hPrimes) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _
                                                                                               (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type _))) q46 :)
      exact Transfer.doneClose _ _ q48); clear p hp; intro capture p hp capture capture)
  exact Finset.dvd_prod_of_mem _ hp

theorem credit_eq :
    z.credit = hsumOn z.primes (fun p => z.fare p z.booking) := by
  unfold credit
  (suffices q0 : ∀ (capture : Finset Nat.Primes) (capture_1 : ℝ) (capture_2 : ℕ), Real.log (Nat.cast (∏ p ∈ capture, p.val ^ ⌈capture_1 * Nat.cast capture_2⌉₊)) / Nat.cast capture_2 = (FMeasure.count capture).eval fun p => Int.cast
     (Nat.cast ⌈capture_1 * Nat.cast capture_2⌉₊) * Real.log (Nat.cast p.val) / Nat.cast capture_2 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := z.toSettings
      let q7 := fixed ℝ
      let q10 : (Hy ℝ) := hnatCast (bookingNum z)
      let q11 : (Hy ℝ) := hnatCast q4.n
      have q12 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hlog q10) q11
      have q13 := @hnatCast._proof_1 ℝ Real.instNatCast (bookingNum z)
      let q22 := HMeasure.count q4.primes
      let q23 := HFinset.pred (HMeasure.supp q22)
      let q24 := opackOn q23 fun p => fare z p (hnatCast (booking z))
      let q33 : (Hy ℝ) := hintCast (hnatCast (booking z))
      have q37 := @hintCast._proof_1 ℝ Real.instIntCast (hnatCast (booking z))
      have q52 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv
      have q67 := fun (q1 : ShelfModel.Stage) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ hPrimes _ (fun i => Nat.Primes) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Nat.Primes) :);
        have q65 := (fun (q2 : ShelfModel.Sample → Finset Nat.Primes) (q3 : Rep q1 q4.primes q2) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset hPrimes) _ q4.primes _ q2 q25 q3 :);
        have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.count._proof_1 hPrimes q4.primes) _ q26 :); have q28 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure hPrimes)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty hPrimes) q22 (fun i => ⟨PUnit.unit, Nat.Primes⟩) (fun i => FMeasure.count (q2 i)) q25 q27 :); have q63 := (fun (q5 : ShelfModel.Sample → ℝ)
        (q6 : Rep q1 (floorWide z) q5) => have q61 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q1 q4.n q8) => have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (bookingNum._proof_1 z) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q8
        (@Transfer.Prog.models_push q1 _ _ q7 _ _ _ q5 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3) q6) q9) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
        (bookingNum z) _ (fun i => ∏ p ∈ q2 i, p.val ^ ⌈q5 i * Nat.cast (q8 i)⌉₊ :) (@Transfer.Prog.models_empty q1) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ q10 _ ((fun i => Nat.cast
        (∏ p ∈ q2 i, p.val ^ ⌈q5 i * Nat.cast (q8 i)⌉₊) : (ShelfModel.Sample → ℝ)) :) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q15) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _
        (hlog._proof_1 q10) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ (hlog q10) _ (fun i => Real.log (Nat.cast (∏ p ∈ q2 i, p.val ^ ⌈q5 i * Nat.cast (q8 i)⌉₊)) :) (@Transfer.Prog.models_empty q1) q17 :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4.n _ q8 (@Transfer.Prog.models_empty q1) q9 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q4.n) _ q19 :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ q11 _ (fun i => Nat.cast (q8 i)) q18 q20 :);
        have q53 : (∀ (q29 : Obj.El hPrimes) (q30 : Reidx q1) (q31 : ShelfModel.Sample → Nat.Primes), Rep q30.stage (α := fun (i : ShelfModel.Sample) => Nat.Primes) q29 q31 → Rep q30.stage (α := fun (i : ShelfModel.Sample) => ℝ)
          (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => HDiv.hDiv (α := ℝ) ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun
          (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) q7 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) q7 Transfer.Prog.empty (q33 * HPrime.log q29)) q11) q7 (q52 (q33 * HPrime.log q29) q11)) fun (i : ShelfModel.Sample) => HDiv.hDiv (α := ℝ)
          (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (Int.cast (Nat.cast ⌈q5 (q30.run i) * Nat.cast (q8 (q30.run i))⌉₊) * Real.log (Nat.cast ((q31 i).val (p := fun (p : ℕ) => Nat.Prime p)))))
          (Nat.cast (q8 (q30.run i)))).1.2 (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (Int.cast (Nat.cast ⌈q5 (q30.run i) * Nat.cast (q8 (q30.run i))⌉₊) * Real.log (Nat.cast ((q31 i).val (p := fun
          (p : ℕ) => Nat.Prime p))))) (Nat.cast (q8 (q30.run i)))).2) := (fun (q29 : Obj.El hPrimes) (q30 : Reidx q1) (q31 : ShelfModel.Sample → Nat.Primes) (q32 : Rep q30.stage q29 q31) => let q34 := (q33 * HPrime.log q29 :);
        have q35 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q34 q11 :); have q36 := (@instMulHy._proof_1 ℝ Real.instMul q33 (HPrime.log q29) :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (booking._proof_1 z) _
        (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q7 _ _ _ _ (@Transfer.Prog.models_empty q30.stage) (@Rep.reidx q1 q7 _ _ q5 q6 q30)) (@Rep.reidx q1 _ _ _ q8 q9 q30)) :);
        have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (booking z) _ (fun i => ⌈q5 (q30.run i) * Nat.cast (q8 (q30.run i))⌉₊) (@Transfer.Prog.models_empty q30.stage) q38 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℤ instNatCastInt (booking z)) _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast (booking z)) _ (fun i => Nat.cast ⌈q5 (q30.run i) * Nat.cast (q8 (q30.run i))⌉₊)
        (@Transfer.Prog.models_empty q30.stage) q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ q33 _ (fun i => Int.cast (Nat.cast ⌈q5 (q30.run i) * Nat.cast (q8 (q30.run i))⌉₊)) (@Transfer.Prog.models_empty q30.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q37 _ q41) :); have q43 := (@hnatCast._proof_1 ℝ Real.instNatCast (HPrime.nat q29) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ q29 _ q31
        (@Transfer.Prog.models_empty q30.stage) q32 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (HPrime.nat._proof_1 q29) _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat q29) _ (fun i =>
        (q31 i).val) (@Transfer.Prog.models_empty q30.stage) q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ (HPrime.num q29) _ (fun i => Nat.cast (q31 i).val) (@Transfer.Prog.models_empty q30.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q43 _ q46) :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (HPrime.num q29)) _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ (HPrime.log q29) _ (fun i =>
        Real.log (Nat.cast (q31 i).val)) q42 q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ q34 _ (fun i => Int.cast (Nat.cast ⌈q5 (q30.run i) * Nat.cast (q8 (q30.run i))⌉₊) * Real.log (Nat.cast (q31 i).val))
        (@Transfer.Prog.models_empty q30.stage) (Transfer.Prog.rep_read _ _ _ _ _ q36 _ q49) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ q11 _ (fun i => Nat.cast (q8 (q30.run i))) q50 (@Transfer.Prog.rep_read _ _ _ _ _ q7
        (@hnatCast._proof_1 ℝ Real.instNatCast q4.n) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q30.stage) (@Rep.reidx q1 _ _ _ q8 q9 q30))) :); (Transfer.Prog.rep_read _ _ _ _ _ q35 _ q51 :) :);
        have q54 := (@opackOn_rep q1 hPrimes q7 (fun p => fare z p (hnatCast (booking z))) (fun i => Nat.Primes) (fun i => ℝ) (fun i p => Int.cast (Nat.cast ⌈q5 i * Nat.cast (q8 i)⌉₊) * Real.log (Nat.cast p.val) / Nat.cast (q8 i))
        (@Transfer.tr_std q1 Type Nat.Primes) (@Transfer.tr_std q1 Type ℝ) q53 q23 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr hPrimes q7) _ q24 _ (fun i p => Int.cast (Nat.cast ⌈q5 i * Nat.cast
        (q8 i)⌉₊) * Real.log (Nat.cast p.val) / Nat.cast (q8 i)) q28 q54 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.eval._proof_1 hPrimes q22 q24) _ q55 :); have q57 := (Transfer.tr_eq _ _ (logSize z (bookingNum z))
        (hsumOn q4.primes fun p => fare z p (hnatCast (booking z))) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q12 _ q21) q56 :); have q59 := (fun (q58 : ShelfModel.Sample) => q0 (q2 q58) (q5 q58) (q8 q58) :); (Transfer.doneBase q1 _
        (Transfer.finish _ _ q57 q59) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q63 :) :);
        (Transfer.dischargeFixed _ _ (HFinset hPrimes) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type _))) q65 :)
      exact Transfer.doneClose _ _ q67); intro capture capture capture)
  push_cast
  rw [FMeasure.eval_count,Real.log_prod,Finset.sum_div]
  · simp_rw [Real.log_pow]
  · intro p _; exact pow_ne_zero _ (by exact_mod_cast p.prop.ne_zero)

theorem booking_load :
    z.floorWide ≤ ((z.booking : ℤˢ) : ℝˢ) / z.n ∧ z.d.Mod (z.load z.booking) := by
  have p : 0 ≤ z.floorWide * z.n := by (set_option backward.isDefEq.respectTransparency false in
                                        let q2 := floorWide z
                                        let q3 : (Hy ℝ) := hnatCast z.n
                                        let q4 := q2 * q3
                                        have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                        let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                        let q7 := Tropic.Step.one q6
                                        have q8 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => Tropic.Op.sub q6 q2 q7) (Tropic.fork q6 1 (fun h => q7) fun h => q2) }) 0 (Tropic.Op.sub q6 q2 q7) 7 rfl rfl
                                        have q9 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => Tropic.Op.sub q6 q2 q7) (Tropic.fork q6 1 (fun h => q7) fun h => q2) }) 1 q7 7 rfl rfl
                                        have q10 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => Tropic.Op.sub q6 q2 q7) (Tropic.fork q6 1 (fun h => q7) fun h => q2) }) 2 q2 7 rfl rfl
                                        have q11 := Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 (Tropic.Op.subRow q6 q2 q7)
                                        have q12 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzNeg _ _ _ q11)
                                        have q16 := fun (q14 : ¬Tropic.Good q6 true false q3) => @Iff.mp (q3 > 0) (¬Tropic.Good q6 true true q3) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q3) (@And.left _ _ (@Settings.on_n _))
                                          (Tropic.Step.sign_cover _ _ q14)
                                        have q22 := fun (q20 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q2 q7)) => @Iff.mp (1 < q2) _ (Tropic.Op.ltNot q6 q7 q2) (@And.left _ _ (@gaps_floorWide z)) (@Iff.mpr _ _
                                          (@Tropic.Op.leSub q6 q2 q7) (@Tropic.Step.sign_cover q6 _ q20))
                                        have q23 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ q8 (Classical.byContradiction q22)
                                        have q26 := fun (q1 : ¬0 ≤ q4) => have q18 := (fun (q13 : Tropic.Good q6 true false q2) => have q17 := (Tropic.Step.prod_sign q6 q2 q3 q4 rfl false false q13 (Classical.byContradiction q16) :);
                                          (q1 q17 :) :); have q19 := (Tropic.Lin.ofGood _ _ true q7 true _ _ q10 (Tropic.Step.sign_cover _ _ q18) :); have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 7 2))) q19 (Tropic.Pack.spot (Nat.pow 7 0)) q23 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q12 _ q24) 0
                                                                                                          (@Tropic.checked q6 _ _ 7 rfl rfl) (Tropic.Step.pos_one q6) :)
                                        exact Classical.byContradiction q26)
  have e : z.floorWide * z.n ≤ z.booking ∧
      (z.booking : ℝˢ) < z.floorWide * z.n + 1 := by
    (suffices q0 : ∀ (capture : ℝ) (capture_1 : ℕ), 0 ≤ capture * Nat.cast capture_1 → capture * Nat.cast capture_1 ≤ Nat.cast ⌈capture * Nat.cast capture_1⌉₊ ∧ Nat.cast ⌈capture * Nat.cast capture_1⌉₊ < capture * Nat.cast capture_1 + 1 from
       (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed ℝ
        let q8 : (Hy ℝ) := hnatCast z.n
        have q9 := @instMulHy._proof_1 ℝ Real.instMul (floorWide z) q8
        let q14 := floorWide z * q8
        have q22 := @hnatCast._proof_1 ℝ Real.instNatCast (booking z)
        have q39 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q37 := (fun (q2 : ShelfModel.Sample → ℝ)
          (q3 : Rep q1 (floorWide z) q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (floorWide z) _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q35 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 z.n q5) =>
          have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ q11 :);
          have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q8 _ (fun i => Nat.cast (q5 i)) q10 q12 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q14 _ (fun i => q2 i * Nat.cast (q5 i)) q7
          (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q13) :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q15 :); have q34 := (fun (q17 : Reidx q1) (q18 : ∀ (i : ShelfModel.Sample), 0 ≤ q2 (q17.run i) * Nat.cast (q5
          (q17.run i))) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (floorWide z) _ (fun i => q2 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q3 q17) :); have q20 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q4 _ q8 _ (fun i => Nat.cast (q5 (q17.run i))) q19 (@Transfer.Prog.rep_read _ _ _ _ _ q4 (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
          (@Transfer.Prog.models_empty q17.stage) (@Rep.reidx q1 _ _ _ q5 q6 q17))) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q14 _ (fun i => q2 (q17.run i) * Nat.cast (q5 (q17.run i)))
          (@Transfer.Prog.models_empty q17.stage) (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q20) :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (booking._proof_1 z) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q19
          (@Rep.reidx q1 _ _ _ q5 q6 q17)) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (booking z) _ (fun i => ⌈q2 (q17.run i) * Nat.cast (q5 (q17.run i))⌉₊) (@Transfer.Prog.models_empty q17.stage) q23 :);
          have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hnatCast (booking z)) _ (fun i => Nat.cast ⌈q2 (q17.run i) * Nat.cast (q5 (q17.run i))⌉₊) q21 (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q24) :);
          have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q25 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q14 1) _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q21
          (@Transfer.tr_std _ ℝ _)) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hnatCast (booking z)) _ (fun i => Nat.cast ⌈q2 (q17.run i) * Nat.cast (q5 (q17.run i))⌉₊) (@Transfer.Prog.models_empty q17.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q24) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (q14 + 1) _ (fun i => q2 (q17.run i) * Nat.cast (q5 (q17.run i)) + 1) q28 q27 :); have q30 := (Transfer.Prog.tr_readProp _
          (fun ρ => ρ.1.2 < ρ.2) _ _ q29 :); have q32 := (fun (q31 : ShelfModel.Sample) => q0 _ _ (q18 q31) :); have q33 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q26 q30) q32 :); (Transfer.doneBase q17.stage _ q33 :) :);
          (Transfer.dischargeProof _ _ _ p _ q16 q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q37 :)
        exact Transfer.doneClose _ _ q39); clear p; intro capture capture p)
    exact ⟨Nat.le_ceil _, Nat.ceil_lt_add_one p⟩
  unfold load
  rw [hintCast_hnatCast]
  exact ⟨(le_div_iff₀ (by (set_option backward.isDefEq.respectTransparency false in
                           let q2 : (Hy ℝ) := hnatCast z.n
                           have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                           have q5 := @Iff.mpr (0 < q2) (¬Tropic.Good q4 true true q2) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q2) (@Iff.mp _ _ (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q2) (@And.left _ _ (@Settings.on_n _)))
                           exact Classical.byContradiction (fun (q1 : ¬0 < q2) => q1 q5)))).mpr e.1, by (set_option backward.isDefEq.respectTransparency false in
                                                                                                         let q2 : (Hy ℝ) := hnatCast (booking z)
                                                                                                         let q3 : (Hy ℝ) := hnatCast z.n
                                                                                                         let q4 := q2 / q3
                                                                                                         have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                         let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                                                         let q7 := Tropic.Step.two q6
                                                                                                         let q8 := Tropic.Step.one q6
                                                                                                         have q9 := @Iff.mp _ (¬Tropic.Cmp q6 q7 (Scale.v z.G) q8) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                                                                                         let q10 := Scale.v z.sharp
                                                                                                         have q11 := Tropic.Step.cmp_link q6 q10 (Scale.v z.G) q8 (@And.right _ _ (@And.right _ _ (@Settings.on_G _)))
                                                                                                           (Tropic.Step.cmp_z _ _ _ _ q9)
                                                                                                         have q12 := @Iff.mp _ (¬Tropic.Cmp q6 q10 q3 (hnatCast z.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds _))
                                                                                                         let q13 := floorWide z * q3
                                                                                                         have q14 := Tropic.spot_intro q6 (({ base := 29, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8)
                                                                                                                                                (Tropic.fork q6 1 (fun h => q4) fun h => q3)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h =>
                                                                                                                                                Tropic.Op.inv q6 q3) fun h => q2) (Tropic.fork q6 5 (fun h => floorWide z) fun h => q13)))
                                                                                                                                                (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (floorWide z))
                                                                                                           (Tropic.fork q6 8 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q6 (Scale.v (d z)))) (Tropic.fork q6 11 (Tropic.fork q6 10
                                                                                                           (fun h => q13 + 1) fun h => Tropic.Op.sub q6 (q13 + 1) q2) (Tropic.fork q6 12 (fun h => hnatCast z.T ^ 4) fun h =>
                                                                                                           hnatCast z.T))) } : (Tropic.Basis q6)) :) 2 q3 29 rfl rfl
                                                                                                         have q15 := Tropic.spot_intro q6 (({ base := 29, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8)
                                                                                                                                                (Tropic.fork q6 1 (fun h => q4) fun h => q3)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h =>
                                                                                                                                                Tropic.Op.inv q6 q3) fun h => q2) (Tropic.fork q6 5 (fun h => floorWide z) fun h => q13)))
                                                                                                                                                (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (floorWide z))
                                                                                                           (Tropic.fork q6 8 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q6 (Scale.v (d z)))) (Tropic.fork q6 11 (Tropic.fork q6 10
                                                                                                           (fun h => q13 + 1) fun h => Tropic.Op.sub q6 (q13 + 1) q2) (Tropic.fork q6 12 (fun h => hnatCast z.T ^ 4) fun h =>
                                                                                                           hnatCast z.T))) } : (Tropic.Basis q6)) :) 3 (Tropic.Op.inv q6 q3) 29 rfl rfl
                                                                                                         have q16 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Op.inv q6 q3)
                                                                                                         have q17 := Tropic.Mag.ofInv _ _ _ _ q14 _ _ q15 q16 (Tropic.Step.cmp_z _ _ _ _ q12)
                                                                                                         let q18 := Tropic.Mag.join q6 (Scale.v (d z)) (floorWide z)
                                                                                                         have q19 := Tropic.Mag.ofUnit _ _ q18 _ (Tropic.Mag.negUnit _ _ _ q17)
                                                                                                         have q22 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v z.u) (floorWide z) q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _
                                                                                                           (@gaps_floorWide z)))
                                                                                                         have q23 := Tropic.Step.prod_nz q6 (floorWide z) q3 q13 rfl (Tropic.Step.cmp_z _ _ _ _ q22) (Tropic.Step.cmp_z _ _ _ _ q12)
                                                                                                         have q24 := Tropic.Mag.ofMul _ _ _ _ (@Tropic.spot_intro q6 _ 5 _ 29 rfl rfl) _ _ q14 _ _
                                                                                                           (@Tropic.spot_intro q6 _ 6 q13 29 rfl rfl) rfl q23
                                                                                                         have q25 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q24) _ (@Tropic.Mag.marked q6 _ q18 _ _
                                                                                                           (@Tropic.spot_intro q6 _ 7 _ 29 rfl rfl) (@Tropic.Mag.rightMark q6 q18 _ _ (@Tropic.Mag.rootMark q6 q18)))
                                                                                                         have q27 := Tropic.spot_intro q6 (({ base := 29, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8)
                                                                                                                                                (Tropic.fork q6 1 (fun h => q4) fun h => q3)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h =>
                                                                                                                                                Tropic.Op.inv q6 q3) fun h => q2) (Tropic.fork q6 5 (fun h => floorWide z) fun h => q13)))
                                                                                                                                                (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (floorWide z))
                                                                                                           (Tropic.fork q6 8 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q6 (Scale.v (d z)))) (Tropic.fork q6 11 (Tropic.fork q6 10
                                                                                                           (fun h => q13 + 1) fun h => Tropic.Op.sub q6 (q13 + 1) q2) (Tropic.fork q6 12 (fun h => hnatCast z.T ^ 4) fun h =>
                                                                                                           hnatCast z.T))) } : (Tropic.Basis q6)) :) 6 q13 29 rfl rfl
                                                                                                         have q28 := Tropic.spot_intro q6 (({ base := 29, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8)
                                                                                                                                                (Tropic.fork q6 1 (fun h => q4) fun h => q3)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h =>
                                                                                                                                                Tropic.Op.inv q6 q3) fun h => q2) (Tropic.fork q6 5 (fun h => floorWide z) fun h => q13)))
                                                                                                                                                (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (floorWide z))
                                                                                                           (Tropic.fork q6 8 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q6 (Scale.v (d z)))) (Tropic.fork q6 11 (Tropic.fork q6 10
                                                                                                           (fun h => q13 + 1) fun h => Tropic.Op.sub q6 (q13 + 1) q2) (Tropic.fork q6 12 (fun h => hnatCast z.T ^ 4) fun h =>
                                                                                                           hnatCast z.T))) } : (Tropic.Basis q6)) :) 0 q8 29 rfl rfl
                                                                                                         have q29 := Tropic.spot_intro q6 (({ base := 29, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8)
                                                                                                                                                (Tropic.fork q6 1 (fun h => q4) fun h => q3)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h =>
                                                                                                                                                Tropic.Op.inv q6 q3) fun h => q2) (Tropic.fork q6 5 (fun h => floorWide z) fun h => q13)))
                                                                                                                                                (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (floorWide z))
                                                                                                           (Tropic.fork q6 8 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q6 (Scale.v (d z)))) (Tropic.fork q6 11 (Tropic.fork q6 10
                                                                                                           (fun h => q13 + 1) fun h => Tropic.Op.sub q6 (q13 + 1) q2) (Tropic.fork q6 12 (fun h => hnatCast z.T ^ 4) fun h =>
                                                                                                           hnatCast z.T))) } : (Tropic.Basis q6)) :) 10 (q13 + 1) 29 rfl rfl
                                                                                                         have q30 := Tropic.Lin.radd _ _ _ _ q27 _ _ q28 _ _ q29 (@Eq.refl (Obj.El (fixed ℝ)) (q13 + 1))
                                                                                                         have q31 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 11 _ 29 rfl rfl) q2 _
                                                                                                           (@Tropic.spot_intro q6 _ 4 q2 29 rfl rfl) _ _ q29 (@Tropic.Op.subRow q6 _ q2))
                                                                                                         have q32 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzPlus _ _ _ q30 _ q31)
                                                                                                         have q35 := @Iff.mp _ (¬Tropic.Cmp q6 q10 (hnatCast z.T) q8) (@Iff.refl _) (@And.left _ _ (@Settings.bounds _))
                                                                                                         have q37 := fun (q34 : (Tropic.Good q6 false false (hnatCast z.T ^ 4) :)) => have q36 := (@Iff.mp (Tropic.Good q6 false false
                                                                                                           (hnatCast z.T ^ 4) :) (Tropic.Good q6 false false (hnatCast z.T)) (@Tropic.Step.pow_zero_link q6 _ _ 3 rfl) q34 :);
                                                                                                           (Tropic.Step.cmp_z _ _ _ _ q35 q36 :)
                                                                                                         have q40 := Tropic.spot_intro q6 (({ base := 29, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8)
                                                                                                                                                (Tropic.fork q6 1 (fun h => q4) fun h => q3)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h =>
                                                                                                                                                Tropic.Op.inv q6 q3) fun h => q2) (Tropic.fork q6 5 (fun h => floorWide z) fun h => q13)))
                                                                                                                                                (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (floorWide z))
                                                                                                           (Tropic.fork q6 8 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q6 (Scale.v (d z)))) (Tropic.fork q6 11 (Tropic.fork q6 10
                                                                                                           (fun h => q13 + 1) fun h => Tropic.Op.sub q6 (q13 + 1) q2) (Tropic.fork q6 12 (fun h => hnatCast z.T ^ 4) fun h =>
                                                                                                           hnatCast z.T))) } : (Tropic.Basis q6)) :) 13 (hnatCast z.T) 29 rfl rfl
                                                                                                         have q41 := Tropic.spot_intro q6 (({ base := 29, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8)
                                                                                                                                                (Tropic.fork q6 1 (fun h => q4) fun h => q3)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h =>
                                                                                                                                                Tropic.Op.inv q6 q3) fun h => q2) (Tropic.fork q6 5 (fun h => floorWide z) fun h => q13)))
                                                                                                                                                (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (floorWide z))
                                                                                                           (Tropic.fork q6 8 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q6 (Scale.v (d z)))) (Tropic.fork q6 11 (Tropic.fork q6 10
                                                                                                           (fun h => q13 + 1) fun h => Tropic.Op.sub q6 (q13 + 1) q2) (Tropic.fork q6 12 (fun h => hnatCast z.T ^ 4) fun h =>
                                                                                                           hnatCast z.T))) } : (Tropic.Basis q6)) :) 12 ((hnatCast z.T ^ 4 : (Obj.El (fixed ℝ))) :) 29 rfl rfl
                                                                                                         have q42 := @Eq.refl (Obj.El (fixed ℝ)) ((hnatCast z.T ^ 4 : (Obj.El (fixed ℝ))) :)
                                                                                                         have q43 := Tropic.Mag.ofPow _ _ _ _ q40 _ _ q41 _ q42 (Tropic.Step.cmp_z _ _ _ _ q35)
                                                                                                         have q44 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q43)
                                                                                                         have q57 := fun (q55 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 (q13 + 1) q2)) => Iff.mp (@Tropic.Op.ltNot q6 q2 _)
                                                                                                           (@And.right _ _ e) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 _ q2) (@Tropic.Step.sign_cover q6 _ q55))
                                                                                                         have q58 := Tropic.spot_intro q6 (({ base := 29, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8)
                                                                                                                                                (Tropic.fork q6 1 (fun h => q4) fun h => q3)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h =>
                                                                                                                                                Tropic.Op.inv q6 q3) fun h => q2) (Tropic.fork q6 5 (fun h => floorWide z) fun h => q13)))
                                                                                                                                                (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (floorWide z))
                                                                                                           (Tropic.fork q6 8 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q6 (Scale.v (d z)))) (Tropic.fork q6 11 (Tropic.fork q6 10
                                                                                                           (fun h => q13 + 1) fun h => Tropic.Op.sub q6 (q13 + 1) q2) (Tropic.fork q6 12 (fun h => hnatCast z.T ^ 4) fun h =>
                                                                                                           hnatCast z.T))) } : (Tropic.Basis q6)) :) 11 (Tropic.Op.sub q6 (q13 + 1) q2) 29 rfl rfl
                                                                                                         have q59 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ q58 (Classical.byContradiction q57)
                                                                                                         have q66 := Tropic.spot_intro q6 (({ base := 29, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8)
                                                                                                                                                (Tropic.fork q6 1 (fun h => q4) fun h => q3)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h =>
                                                                                                                                                Tropic.Op.inv q6 q3) fun h => q2) (Tropic.fork q6 5 (fun h => floorWide z) fun h => q13)))
                                                                                                                                                (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (floorWide z))
                                                                                                           (Tropic.fork q6 8 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q6 (Scale.v (d z)))) (Tropic.fork q6 11 (Tropic.fork q6 10
                                                                                                           (fun h => q13 + 1) fun h => Tropic.Op.sub q6 (q13 + 1) q2) (Tropic.fork q6 12 (fun h => hnatCast z.T ^ 4) fun h =>
                                                                                                           hnatCast z.T))) } : (Tropic.Basis q6)) :) 4 q2 29 rfl rfl
                                                                                                         have q68 := Tropic.spot_intro q6 (({ base := 29, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8)
                                                                                                                                                (Tropic.fork q6 1 (fun h => q4) fun h => q3)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h =>
                                                                                                                                                Tropic.Op.inv q6 q3) fun h => q2) (Tropic.fork q6 5 (fun h => floorWide z) fun h => q13)))
                                                                                                                                                (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (floorWide z))
                                                                                                           (Tropic.fork q6 8 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q6 (Scale.v (d z)))) (Tropic.fork q6 11 (Tropic.fork q6 10
                                                                                                           (fun h => q13 + 1) fun h => Tropic.Op.sub q6 (q13 + 1) q2) (Tropic.fork q6 12 (fun h => hnatCast z.T ^ 4) fun h =>
                                                                                                           hnatCast z.T))) } : (Tropic.Basis q6)) :) 5 (floorWide z) 29 rfl rfl
                                                                                                         have q69 := Tropic.spot_intro q6 (({ base := 29, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8)
                                                                                                                                                (Tropic.fork q6 1 (fun h => q4) fun h => q3)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h =>
                                                                                                                                                Tropic.Op.inv q6 q3) fun h => q2) (Tropic.fork q6 5 (fun h => floorWide z) fun h => q13)))
                                                                                                                                                (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (floorWide z))
                                                                                                           (Tropic.fork q6 8 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q6 (Scale.v (d z)))) (Tropic.fork q6 11 (Tropic.fork q6 10
                                                                                                           (fun h => q13 + 1) fun h => Tropic.Op.sub q6 (q13 + 1) q2) (Tropic.fork q6 12 (fun h => hnatCast z.T ^ 4) fun h =>
                                                                                                           hnatCast z.T))) } : (Tropic.Basis q6)) :) 7 (Tropic.Step.cost q6 (floorWide z)) 29 rfl rfl
                                                                                                         have q70 := Tropic.Mag.weak _ _ _ q7 _ _ q68 _ _ q69 (Tropic.Step.cost_lb q6 (floorWide z)) (Tropic.Step.cmp_z _ _ _ _ q22)
                                                                                                           (Tropic.Mag.twoMark q6 q18)
                                                                                                         have q72 := Tropic.spot_intro q6 (({ base := 29, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8)
                                                                                                                                                (Tropic.fork q6 1 (fun h => q4) fun h => q3)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h =>
                                                                                                                                                Tropic.Op.inv q6 q3) fun h => q2) (Tropic.fork q6 5 (fun h => floorWide z) fun h => q13)))
                                                                                                                                                (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (floorWide z))
                                                                                                           (Tropic.fork q6 8 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q6 (Scale.v (d z)))) (Tropic.fork q6 11 (Tropic.fork q6 10
                                                                                                           (fun h => q13 + 1) fun h => Tropic.Op.sub q6 (q13 + 1) q2) (Tropic.fork q6 12 (fun h => hnatCast z.T ^ 4) fun h =>
                                                                                                           hnatCast z.T))) } : (Tropic.Basis q6)) :) 1 q4 29 rfl rfl
                                                                                                         have q73 := Tropic.checked q6 (({ base := 29, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8)
                                                                                                                                             (Tropic.fork q6 1 (fun h => q4) fun h => q3)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h =>
                                                                                                                                             Tropic.Op.inv q6 q3) fun h => q2) (Tropic.fork q6 5 (fun h => floorWide z) fun h => q13)))
                                                                                                                                             (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (floorWide z)) (Tropic.fork q6 8
                                                                                                           (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q6 (Scale.v (d z)))) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => q13 + 1)
                                                                                                           fun h => Tropic.Op.sub q6 (q13 + 1) q2) (Tropic.fork q6 12 (fun h => hnatCast z.T ^ 4) fun h =>
                                                                                                           hnatCast z.T))) } : (Tropic.Basis q6)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap
                                                                                                           (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.spot (Nat.pow 29 3)))) (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                           (Nat.pow 29 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5))
                                                                                                           (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                           (Nat.pow 29 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                           (Nat.pow 29 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                           (Nat.pow 29 4)))))))) 29 rfl rfl
                                                                                                         have q75 := @Iff.mp _ (¬Tropic.Cmp q6 (floorWide z) (Scale.v (d z)) q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _
                                                                                                           (@gaps_floorWide z)))
                                                                                                         have q76 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q18)
                                                                                                         have q77 := Tropic.spot_intro q6 (({ base := 29, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8)
                                                                                                                                                (Tropic.fork q6 1 (fun h => q4) fun h => q3)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h =>
                                                                                                                                                Tropic.Op.inv q6 q3) fun h => q2) (Tropic.fork q6 5 (fun h => floorWide z) fun h => q13)))
                                                                                                                                                (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (floorWide z))
                                                                                                           (Tropic.fork q6 8 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q6 (Scale.v (d z)))) (Tropic.fork q6 11 (Tropic.fork q6 10
                                                                                                           (fun h => q13 + 1) fun h => Tropic.Op.sub q6 (q13 + 1) q2) (Tropic.fork q6 12 (fun h => hnatCast z.T ^ 4) fun h =>
                                                                                                           hnatCast z.T))) } : (Tropic.Basis q6)) :) 9 (Tropic.Step.cost q6 (Scale.v (d z))) 29 rfl rfl
                                                                                                         have q78 := Tropic.Mag.weak _ _ _ q7 _ _ (@Tropic.spot_intro q6 _ 8 _ 29 rfl rfl) _ _ q77 (Tropic.Step.cost_lb q6 (Scale.v (d z)))
                                                                                                           (Tropic.Step.cmp_z _ _ _ _ q75) (Tropic.Mag.twoMark q6 q18)
                                                                                                         have q79 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q77 q76) _ q78
                                                                                                         have q80 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q18 _ (@Tropic.Mag.ofOne q6 _ _ q28)) _ q79
                                                                                                         have q81 := Tropic.Mag.forceOut _ _ _ _ _ _ q28 _ _ (@Tropic.spot_intro q6 _ 8 _ 29 rfl rfl) q75 q11 _ q80
                                                                                                           (@Tropic.checked q6 _ _ 29 rfl rfl)
                                                                                                         have q83 := fun (q1 : ¬Scale.Mod (d z) q4) => have q20 := (Tropic.Mag.plus _ _ _ _ q19 _ (@Tropic.Mag.ofUnit q6 _ q18 _
                                                                                                           (@Tropic.Mag.ofMul q6 _ q2 _ (@Tropic.spot_intro q6 _ 4 q2 29 rfl rfl) _ _ q15 q4 _ (@Tropic.spot_intro q6 _ 1 q4 29 rfl rfl)
                                                                                                           (@Tropic.Op.divRow q6 q2 q3) (@Tropic.Step.cmp_z q6 _ q4 q8 q1))) :); have q21 := (Tropic.Mag.plus _ _ _ _
                                                                                                           (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q8 29 rfl rfl))) _ q20 :);
                                                                                                           have q38 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q10 _ (Tropic.Mag.negUnit _ _ _ q17)) _ (@Tropic.Mag.ofUnit q6 _ q10 _
                                                                                                           (@Tropic.Mag.ofMul q6 _ q2 _ (@Tropic.spot_intro q6 _ 4 q2 29 rfl rfl) _ _ q15 q4 _ (@Tropic.spot_intro q6 _ 1 q4 29 rfl rfl)
                                                                                                           (@Tropic.Op.divRow q6 q2 q3) (@Tropic.Step.cmp_z q6 _ q4 q8 q1))) :); have q39 := (Tropic.Mag.plus _ _ _ _
                                                                                                           (@Tropic.Mag.times q6 _ q10 _ (@Tropic.Mag.ofUnit q6 _ q10 _ (@Tropic.Mag.ofOne q6 _ _ q28)) 4) _ q38 :);
                                                                                                           have q45 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong q6 _ q10 _ q8 _ q28 q4 _
                                                                                                           (@Tropic.spot_intro q6 _ 1 q4 29 rfl rfl) q1 q11) _ q44 :); have q48 := (fun (q46 : Tropic.Good q6 false false q2) =>
                                                                                                           Tropic.Step.cmp_z q6 (Scale.v (d z)) q4 q8 q1 (@Tropic.Step.prod_left q6 q2 _ q4 (@Tropic.Op.divRow q6 q2 q3) q46) :);
                                                                                                           have q53 := (fun (q33 : Tropic.Cmp q6 q7 q2 q8) => have q49 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                           (@Tropic.spot_intro q6 _ 4 q2 29 rfl rfl) _ _ q28 q33 q48 (Tropic.Mag.twoMark q6 q10) :); have q50 := (Tropic.Mag.plus _ _ _ _
                                                                                                           (@Tropic.Mag.times q6 _ q10 _ (@Tropic.Mag.strong q6 _ q10 q10 q8 _ q28 _ _ q40 q35 q11) 4) _ q49 :);
                                                                                                           have q51 := (Tropic.Mag.plus _ _ _ _ q39 _ (Tropic.Mag.plus _ _ _ _ q45 _ q50) :); have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                           (@Tropic.spot_intro q6 _ 12 _ 29 rfl rfl) _ _ q14 q12 q37 _ q51 (@Tropic.checked q6 _ _ 29 rfl rfl) :);
                                                                                                           (Tropic.Mag.finish _ _ q52 :) :); have q54 := (Tropic.Lin.plus _ _ _ _ _ q32 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))
                                                                                                           (Tropic.Lin.ofSmall _ _ true _ true _ _ q28 q53) :); have q63 := (fun (q61 : Tropic.Good q6 true true q2) => Tropic.Step.cmp_z q6
                                                                                                           (Scale.v (d z)) q4 q8 q1 (@Tropic.Step.prod_left q6 q2 _ q4 (@Tropic.Op.divRow q6 q2 q3) (@Tropic.Step.sign_zero q6 q2
                                                                                                           (@trop_hnatCast _) q61)) :); have q65 := (fun (q26 : ¬Tropic.Cmp q6 q7 q2 q13) => have q60 := (Tropic.Lin.plus _ _ _ _
                                                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q27 q26) (Tropic.Pack.spot
                                                                                                           (Nat.pow 29 11)) q59 :); (Tropic.Lin.finish q6
                                                                                                           (({ base := 29, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q4) fun h =>
                                                                                                                 q3)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => Tropic.Op.inv q6 q3) fun h => q2) (Tropic.fork q6 5 (fun h => floorWide z)
                                                                                                                 fun h => q13))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (floorWide z)) (Tropic.fork q6 8 (fun h =>
                                                                                                           Scale.v (d z)) fun h => Tropic.Step.cost q6 (Scale.v (d z)))) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => q13 + 1) fun h =>
                                                                                                           Tropic.Op.sub q6 (q13 + 1) q2) (Tropic.fork q6 12 (fun h => hnatCast z.T ^ 4) fun h =>
                                                                                                           hnatCast z.T))) } : (Tropic.Basis q6)) :) true q2 true (Tropic.Pack.spot (Nat.pow 29 4)) (@Tropic.spot_intro q6 _ 4 q2 29 rfl rfl)
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6))
                                                                                                           (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                           (Nat.pow 29 10)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                           (Nat.pow 29 6))) (Tropic.Pack.spot (Nat.pow 29 11)))) (Tropic.Lin.plus _ _ _ _ _ q54 _ q60) 0
                                                                                                           (@Tropic.checked q6 _ _ 29 rfl rfl) q63 :) :); have q67 := (Tropic.Mag.weak _ _ _ _ _ _ q66 _ _ q27
                                                                                                           (Classical.byContradiction q65) q48 (Tropic.Mag.twoMark q6 q18) :); have q71 := (Tropic.Mag.plus _ _ _ _ q25 _
                                                                                                           (Tropic.Mag.plus _ _ _ _ q70 _ q67) :); have q74 := (Tropic.Mag.forceOut _ _ _ _ _ _ q28 _ _ q72 q1 q11 _
                                                                                                           (Tropic.Mag.plus _ _ _ _ q21 _ q71) q73 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q74 q81) :)
                                                                                                         exact Classical.byContradiction q83)⟩

theorem credit_ok :
    0 ≤ z.credit ∧ z.d.Mod z.credit := by
  constructor
  · exact (z.ht_nonneg _).trans (z.ht_natMat _)
  rw [credit_eq]
  have : z.d.Light z.primes := ⟨by (set_option backward.isDefEq.respectTransparency false in
                                    let q2 := z.toSettings
                                    let q3 : (Hy ℝ) := hnatCast (HFinset.card q2.primes)
                                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                    let q6 := Tropic.Step.two q5
                                    let q7 := Tropic.Step.one q5
                                    have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Scale.v q2.G) q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2))
                                    have q9 := Tropic.Step.cmp_link q5 (Scale.v q2.sharp) (Scale.v q2.G) q7 (@And.right _ _ (@Settings.on_sharp q2)) (Tropic.Step.cmp_z _ _ _ _ q8)
                                    let q10 := Scale.v (d z)
                                    have q11 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q10 q7) (@Iff.refl _) (@And.left _ _ (@gaps_d z))
                                    let q12 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q10) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q10) fun h => q3) }
                                    have q13 := Tropic.spot_intro q5 q12 2 (Tropic.Step.cost q5 q10) 7 rfl rfl
                                    let q14 := Tropic.Mag.join q5 (Scale.v q2.u) q10
                                    have q15 := Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q12 1 q10 7 rfl rfl) _ _ q13 (Tropic.Step.cost_lb q5 q10) (Tropic.Step.cmp_z _ _ _ _ q11) (Tropic.Mag.twoMark q5 q14)
                                    have q16 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ (@Tropic.Mag.rootMark q5 _))) _ q15
                                    have q17 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q7 7 rfl rfl))) _ q16
                                    have q18 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                      (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))))) 7 rfl rfl
                                    have q19 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q7 7 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 q10 7 rfl rfl) q11 q9 _ q17 q18
                                    have q20 := Tropic.Mag.leftMark q5 q14 (Scale.v q2.u) q10 (Tropic.Mag.rootMark q5 q14)
                                    have q22 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                      (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) 7 rfl rfl
                                    have q25 := fun (q1 : ¬Scale.Mod (d z) q3) => have q21 := (Tropic.Mag.weak q5 q12 q14 (Scale.v q2.u) q3 (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.spot_intro q5 q12 3 q3 7 rfl rfl) q7 (Tropic.Pack.spot
                                      (Nat.pow 7 0)) (Tropic.spot_intro q5 q12 0 q7 7 rfl rfl) (@Scale.light_mod _ _ _ (Settings.small q2)) (Tropic.Step.cmp_z q5 q10 q3 q7 q1) q20 :); have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                      (Tropic.spot_intro q5 q12 0 q7 7 rfl rfl) _ _ (Tropic.spot_intro q5 q12 3 q3 7 rfl rfl) q1 q9 _ q21 q22 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q19 q23) :)
                                    exact Classical.byContradiction q25)⟩
  apply heval_mod
  · exact fun I => @plot_fun.{1, 0, 1, 1} I (fun i => Obj.El.{0} hPrimes) (fun i x => Obj.El.{0} (fixed.{0} Real)) (internalSpace.{1} Dyn.{0}) (internalSpace.{1} Dyn.{0}) (fun i => instLawElInternalSpaceDyn.{0} hPrimes) (fun i x =>
      instLawElInternalSpaceDyn.{0} (fixed.{0} Real)) (fun i p => fare z p (@hnatCast.{0} Int instNatCastInt (booking z))) fun J r x a => @Transfer.Prog.plot_read.{0, 0} J (@Sigma.{0, 0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Real) fun ρ =>
      Real) (fun ρ => Real) (fun ρ => @HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) ρ.1.2 ρ.2) (fun i => Transfer.Prog.push.{0, 0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Real)
      (fun ρ => Real) (fixed.{0} Real) (Transfer.Prog.push.{0, 0} PUnit.{1} (fun ρ => Real) (fixed.{0} Real) Transfer.Prog.empty (@HMul.hMul.{0, 0, 0} (Hy.{0} Real) (Obj.El.{0} (fixed.{0} Real)) (Hy.{0} Real) (@instHMul.{0} (Hy.{0} Real)
      (@instMulHy.{0} Real Real.instMul)) (@hintCast.{0} Real Real.instIntCast (@hnatCast.{0} Int instNatCastInt (booking z))) (HPrime.log (x i)))) (@hnatCast.{0} Real Real.instNatCast z.n)) (fun i => fixed.{0} Real) (fun i =>
      @instDivHy._proof_1.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid) (@HMul.hMul.{0, 0, 0} (Hy.{0} Real) (Obj.El.{0} (fixed.{0} Real)) (Hy.{0} Real) (@instHMul.{0} (Hy.{0} Real) (@instMulHy.{0} Real Real.instMul))
      (@hintCast.{0} Real Real.instIntCast (@hnatCast.{0} Int instNatCastInt (booking z))) (HPrime.log (x i))) (@hnatCast.{0} Real Real.instNatCast z.n)) (@Transfer.Prog.plot_push.{0, 0} J (@Sigma.{0, 0} PUnit.{1} fun ρ => Real) (fun ρ =>
    Real) (fun i => fixed.{0} Real) (fun i => Transfer.Prog.push.{0, 0} PUnit.{1} (fun ρ => Real) (fixed.{0} Real) Transfer.Prog.empty (@HMul.hMul.{0, 0, 0} (Hy.{0} Real) (Obj.El.{0} (fixed.{0} Real)) (Hy.{0} Real)
    (@instHMul.{0} (Hy.{0} Real) (@instMulHy.{0} Real Real.instMul)) (@hintCast.{0} Real Real.instIntCast (@hnatCast.{0} Int instNatCastInt (booking z))) (HPrime.log (x i)))) (fun i => @hnatCast.{0} Real Real.instNatCast z.n)
    (@Transfer.Prog.plot_push.{0, 0} J PUnit.{1} (fun ρ => Real) (fun i => fixed.{0} Real) (fun i => Transfer.Prog.empty) (fun i => @HMul.hMul.{0, 0, 0} (Hy.{0} Real) (Obj.El.{0} (fixed.{0} Real)) (Hy.{0} Real) (@instHMul.{0} (Hy.{0} Real)
    (@instMulHy.{0} Real Real.instMul)) (@hintCast.{0} Real Real.instIntCast (@hnatCast.{0} Int instNatCastInt (booking z))) (HPrime.log (x i))) (@legal_auto.{1, 1} (Obj.El.{0} (fixed.{0} (Option.{0} Unit))) (internalSpace.{1} Dyn.{0})
    (instLawElInternalSpaceDyn.{0} (fixed.{0} (Option.{0} Unit))) (instAllLegalEl.{0} (fixed.{0} (Option.{0} Unit))) Transfer.Prog.empty J) (@Transfer.Prog.plot_read.{0, 0} J (@Sigma.{0, 0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Real) fun ρ =>
    Real) (fun ρ => Real) (fun ρ => @HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ρ.1.2 ρ.2) (fun i => Transfer.Prog.push.{0, 0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Real) (fun ρ => Real) (fixed.{0} Real)
    (Transfer.Prog.push.{0, 0} PUnit.{1} (fun ρ => Real) (fixed.{0} Real) Transfer.Prog.empty (@hintCast.{0} Real Real.instIntCast (@hnatCast.{0} Int instNatCastInt (booking z)))) (HPrime.log
      (x i))) (fun i => fixed.{0} Real) (fun i => @instMulHy._proof_1.{0} Real Real.instMul (@hintCast.{0} Real Real.instIntCast (@hnatCast.{0} Int instNatCastInt (booking z))) (HPrime.log (x i))) (@Transfer.Prog.plot_push.{0, 0} J (@Sigma.{0, 0} PUnit.{1} fun ρ => Real) (fun ρ => Real) (fun i => fixed.{0} Real) (fun i => Transfer.Prog.push.{0, 0} PUnit.{1} (fun ρ => Real) (fixed.{0} Real) Transfer.Prog.empty (@hintCast.{0} Real Real.instIntCast (@hnatCast.{0} Int instNatCastInt (booking z)))) (fun i => HPrime.log (x i)) (@legal_auto.{1, 1} (Obj.El.{0} (fixed.{0} (Option.{0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Real)))) (internalSpace.{1} Dyn.{0}) (instLawElInternalSpaceDyn.{0} (fixed.{0} (Option.{0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Real)))) (instAllLegalEl.{0} (fixed.{0} (Option.{0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Real)))) (Transfer.Prog.push.{0, 0} PUnit.{1} (fun ρ => Real) (fixed.{0} Real) Transfer.Prog.empty (@hintCast.{0} Real Real.instIntCast (@hnatCast.{0} Int instNatCastInt (booking z)))) J) (@Transfer.Prog.plot_read.{0, 0} J (@Sigma.{0, 0} PUnit.{1} fun ρ => Real) (fun ρ => Real) (fun ρ => Real.log ρ.2) (fun i => Transfer.Prog.push.{0, 0} PUnit.{1} (fun ρ => Real) (fixed.{0} Real) Transfer.Prog.empty (HPrime.num (x i))) (fun i => fixed.{0} Real) (fun i => hlog._proof_1 (HPrime.num (x i))) (@Transfer.Prog.plot_push.{0, 0} J PUnit.{1} (fun ρ => Real) (fun i => fixed.{0} Real) (fun i => Transfer.Prog.empty) (fun i => HPrime.num (x i)) (@legal_auto.{1, 1} (Obj.El.{0} (fixed.{0} (Option.{0} Unit))) (internalSpace.{1} Dyn.{0}) (instLawElInternalSpaceDyn.{0} (fixed.{0} (Option.{0} Unit))) (instAllLegalEl.{0} (fixed.{0} (Option.{0} Unit))) Transfer.Prog.empty J) (@Transfer.Prog.plot_read.{0, 0} J (@Sigma.{0, 0} PUnit.{1} fun ρ => Nat) (fun ρ => Real) (fun ρ => @Nat.cast.{0} Real Real.instNatCast ρ.2) (fun i => Transfer.Prog.push.{0, 0} PUnit.{1} (fun ρ => Nat) (fixed.{0} Nat) Transfer.Prog.empty (HPrime.nat (x i))) (fun i => fixed.{0} Real) (fun i => @hnatCast._proof_1.{0} Real Real.instNatCast (HPrime.nat (x i))) (@Transfer.Prog.plot_push.{0, 0} J PUnit.{1} (fun ρ => Nat) (fun i => fixed.{0} Nat) (fun i => Transfer.Prog.empty) (fun i => HPrime.nat (x i)) (@legal_auto.{1, 1} (Obj.El.{0} (fixed.{0} (Option.{0} Unit))) (internalSpace.{1} Dyn.{0}) (instLawElInternalSpaceDyn.{0} (fixed.{0} (Option.{0} Unit))) (instAllLegalEl.{0} (fixed.{0} (Option.{0} Unit))) Transfer.Prog.empty J) (@Transfer.Prog.plot_read.{0, 0} J (@Sigma.{0, 0} PUnit.{1} fun ρ => Nat.Primes) (fun ρ => Nat) (fun ρ => @Subtype.val.{1} Nat (fun p => Nat.Prime p) ρ.2) (fun i => Transfer.Prog.push.{0, 0} PUnit.{1} (fun ρ => Nat.Primes) hPrimes Transfer.Prog.empty (x i)) (fun i => fixed.{0} Nat) (fun i => HPrime.nat._proof_1 (x i)) (@Transfer.Prog.plot_push.{0, 0} J PUnit.{1} (fun ρ => Nat.Primes)
    (fun i => hPrimes) (fun i => Transfer.Prog.empty) x (@legal_auto.{1, 1} (Obj.El.{0} (fixed.{0} (Option.{0} Unit))) (internalSpace.{1} Dyn.{0}) (instLawElInternalSpaceDyn.{0} (fixed.{0} (Option.{0} Unit)))
      (instAllLegalEl.{0} (fixed.{0} (Option.{0} Unit))) Transfer.Prog.empty J) ‹@Plot.{1, 1} J (fun i => Obj.El.{0} hPrimes) (internalSpace.{1} Dyn.{0}) (fun i =>
      instLawElInternalSpaceDyn.{0} hPrimes) x›))))))))) (@legal_auto.{1, 1} (Obj.El.{0} (fixed.{0} Real)) (internalSpace.{1} Dyn.{0}) (instLawElInternalSpaceDyn.{0} (fixed.{0} Real)) (instAllLegalEl.{0} (fixed.{0} Real)) (@hnatCast.{0} Real Real.instNatCast z.n) J))
  · intro p hp
    have : z.Has p := by simpa using hp
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
     let q4 := Tropic.Step.one q3
     have q5 := @Iff.mp _ (¬Tropic.Cmp q3 (Tropic.Step.two q3) (Scale.v z.G) q4) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
     have q6 := Tropic.Step.cmp_link q3 (Scale.v z.sharp) (Scale.v z.G) q4 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q5)
     let q7 := Scale.v (d z)
     let q8 := Tropic.Mag.join q3 q7 (Scale.v z.u)
     let q9 : (Hy ℝ) := hintCast (hnatCast (booking z))
     let q10 := q9 * HPrime.log p
     let q11 : (Hy ℝ) := hnatCast z.n
     let q12 := q10 / q11
     have q13 := Tropic.spot_intro q3 ({ base := 17, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => q12) (Tropic.fork q3 2 (fun h => q9) fun h => HPrime.log p)) (Tropic.fork q3 5 (Tropic.fork q3 4
       (fun h => q10) fun h => Tropic.Op.inv q3 q11) (Tropic.fork q3 6 (fun h => q9 / q11) (Tropic.fork q3 7 (fun h => q7) fun h => Tropic.Step.cost q3 q7))) }) 0 q4 17 rfl rfl
     have q14 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q13)
     have q18 := Tropic.spot_intro q3 ({ base := 17, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => q12) (Tropic.fork q3 2 (fun h => q9) fun h => HPrime.log p)) (Tropic.fork q3 5 (Tropic.fork q3 4
       (fun h => q10) fun h => Tropic.Op.inv q3 q11) (Tropic.fork q3 6 (fun h => q9 / q11) (Tropic.fork q3 7 (fun h => q7) fun h => Tropic.Step.cost q3 q7))) }) 2 q9 17 rfl rfl
     have q19 := Tropic.spot_intro q3 ({ base := 17, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => q12) (Tropic.fork q3 2 (fun h => q9) fun h => HPrime.log p)) (Tropic.fork q3 5 (Tropic.fork q3 4
       (fun h => q10) fun h => Tropic.Op.inv q3 q11) (Tropic.fork q3 6 (fun h => q9 / q11) (Tropic.fork q3 7 (fun h => q7) fun h => Tropic.Step.cost q3 q7))) }) 3 (HPrime.log p) 17 rfl rfl
     have q20 := Tropic.spot_intro q3 ({ base := 17, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => q12) (Tropic.fork q3 2 (fun h => q9) fun h => HPrime.log p)) (Tropic.fork q3 5 (Tropic.fork q3 4
       (fun h => q10) fun h => Tropic.Op.inv q3 q11) (Tropic.fork q3 6 (fun h => q9 / q11) (Tropic.fork q3 7 (fun h => q7) fun h => Tropic.Step.cost q3 q7))) }) 4 q10 17 rfl rfl
     have q28 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v z.sharp) q11 (hnatCast z.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds _))
     have q30 := fun (q27 : Tropic.Good q3 false false (Tropic.Op.inv q3 q11)) => have q29 := (Iff.mp (@Tropic.Step.inv_good q3 q11 _ rfl _ _) q27 :); (Tropic.Step.cmp_z _ _ _ _ q28 q29 :)
     have q34 := Tropic.Op.impApp _ _ (Settings.on_p z.toSettings p) this
     have q38 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q3 q8)
     have q42 := Tropic.spot_intro q3 ({ base := 17, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => q12) (Tropic.fork q3 2 (fun h => q9) fun h => HPrime.log p)) (Tropic.fork q3 5 (Tropic.fork q3 4
       (fun h => q10) fun h => Tropic.Op.inv q3 q11) (Tropic.fork q3 6 (fun h => q9 / q11) (Tropic.fork q3 7 (fun h => q7) fun h => Tropic.Step.cost q3 q7))) }) 1 q12 17 rfl rfl
     have q43 := Tropic.checked q3 ({ base := 17, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => q12) (Tropic.fork q3 2 (fun h => q9) fun h => HPrime.log p)) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h =>
       q10) fun h => Tropic.Op.inv q3 q11) (Tropic.fork q3 6 (fun h => q9 / q11) (Tropic.fork q3 7 (fun h => q7) fun h => Tropic.Step.cost q3 q7))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot
       (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3)))))))) 17 rfl rfl
     have q45 := @Iff.mp _ (¬Tropic.Cmp q3 (floorWide z) q7 q4) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
     have q46 := Tropic.spot_intro q3 ({ base := 17, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => q12) (Tropic.fork q3 2 (fun h => q9) fun h => HPrime.log p)) (Tropic.fork q3 5 (Tropic.fork q3 4
       (fun h => q10) fun h => Tropic.Op.inv q3 q11) (Tropic.fork q3 6 (fun h => q9 / q11) (Tropic.fork q3 7 (fun h => q7) fun h => Tropic.Step.cost q3 q7))) }) 7 q7 17 rfl rfl
     have q47 := Tropic.spot_intro q3 ({ base := 17, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => q12) (Tropic.fork q3 2 (fun h => q9) fun h => HPrime.log p)) (Tropic.fork q3 5 (Tropic.fork q3 4
       (fun h => q10) fun h => Tropic.Op.inv q3 q11) (Tropic.fork q3 6 (fun h => q9 / q11) (Tropic.fork q3 7 (fun h => q7) fun h => Tropic.Step.cost q3 q7))) }) 8 (Tropic.Step.cost q3 q7) 17 rfl rfl
     have q48 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q3) _ _ q46 _ _ q47 (Tropic.Step.cost_lb q3 q7) (Tropic.Step.cmp_z _ _ _ _ q45) (Tropic.Mag.twoMark q3 q8)
     have q49 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q3 _ q8 q7 _ (@Tropic.spot_intro q3 _ 8 _ 17 rfl rfl) (@Tropic.Mag.leftMark q3 q8 q7 _ (Tropic.Mag.rootMark q3 q8))) _ q48
     have q50 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ q8 _ (Tropic.Mag.ofOne _ _ _ q13)) _ q49
     have q51 := Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ (@Tropic.spot_intro q3 _ 7 q7 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@gaps_d z))) q6 _ q50 (@Tropic.checked q3 _ _ 17 rfl rfl)
     have q53 := fun (q1 : ¬Scale.Mod (d z) (fare z p (hnatCast (booking z)))) => have q17 := (fun (q15 : Tropic.Good q3 false false q10) => Tropic.Step.cmp_z q3 q7 q12 q4 q1 (@Tropic.Step.prod_left q3 q10 _ q12
       (@Tropic.Op.divRow q3 q10 q11) q15) :); have q21 := (Tropic.Mag.ofMul _ _ _ _ q18 _ _ q19 _ _ q20 (@Eq.refl (Obj.El (fixed ℝ)) q10) q17 :); have q22 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q8 _ q21) _
       (@Tropic.Mag.ofUnit q3 _ q8 _ (@Tropic.Mag.ofMul q3 _ q10 _ q20 _ _ (@Tropic.spot_intro q3 _ 5 _ 17 rfl rfl) q12 _ (@Tropic.spot_intro q3 _ 1 q12 17 rfl rfl) (@Tropic.Op.divRow q3 q10 q11) (@Tropic.Step.cmp_z q3 q7 q12 q4 q1))) :);
       have q23 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q8 _ q14) _ q22 :); have q26 := (fun (q24 : Tropic.Good q3 false false q9) => Tropic.Step.cmp_z q3 q7 q12 q4 q1 (@Tropic.Step.prod_left q3 q10 _ q12
       (@Tropic.Op.divRow q3 q10 q11) (@Tropic.Step.prod_left q3 q9 _ q10 (@Eq.refl (Obj.El (fixed ℝ)) q10) q24)) :); have q31 := (Tropic.Step.prod_nz q3 q9 (Tropic.Op.inv q3 q11) (q9 / q11) (Tropic.Op.divRow q3 q9 q11) q26 q30 :);
       have q32 := (Tropic.Mag.ofMul _ _ _ _ q18 _ _ (@Tropic.spot_intro q3 _ 5 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 6 _ 17 rfl rfl) (Tropic.Op.divRow q3 q9 q11) q31 :); have q33 := (Tropic.Mag.ofUnit _ _ q8 _
       (Tropic.Mag.negUnit _ _ _ q32) :); have q37 := (fun (q35 : Tropic.Good q3 false false (HPrime.log p)) => Tropic.Step.cmp_z q3 q7 q12 q4 q1 (@Tropic.Step.prod_left q3 q10 _ q12 (@Tropic.Op.divRow q3 q10 q11)
       (@Tropic.Step.prod_right q3 q9 _ q10 (@Eq.refl (Obj.El (fixed ℝ)) q10) q35)) :); have q39 := (Tropic.Mag.weak _ _ _ _ _ _ q19 _ _ q13 q34 q37 q38 :); have q40 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q3 _ q8 q7 _ _
       (@Tropic.spot_intro q3 _ 6 _ 17 rfl rfl) q4 _ q13 (@And.right _ _ (@booking_load z)) q31 (@Tropic.Mag.leftMark q3 q8 q7 _ (@Tropic.Mag.rootMark q3 q8))) _ q39 :); have q41 := (Tropic.Mag.plus _ _ _ _ q23 _
       (Tropic.Mag.plus _ _ _ _ q33 _ q40) :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q42 q1 q6 _ q41 q43 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q44 q51) :)
     exact Classical.byContradiction q53)

abbrev bank := z.natMat z.bookingNum

theorem bank_ht : z.ht z.bank ≤ z.credit := z.ht_natMat _

theorem bank_cheap : z.Cheap z.bank := by
  have h : z.price z.bank ≤ z.credit := z.price_natMat _
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
   let q4 := Tropic.Step.one q3
   have q5 := @Iff.mp _ (¬Tropic.Cmp q3 (Tropic.Step.two q3) (Scale.v z.G) q4) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
   have q6 := Tropic.Step.cmp_link q3 (Scale.v z.sharp) (Scale.v z.G) q4 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q5)
   let q8 := price z (bank z)
   have q9 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => q8) (Tropic.fork q3 2 (fun h => credit z) fun h => Tropic.Op.sub q3 q8 (credit z)) }) 2 (credit z) 7 rfl rfl
   have q10 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => q8) (Tropic.fork q3 2 (fun h => credit z) fun h => Tropic.Op.sub q3 q8 (credit z)) }) 3 (Tropic.Op.sub q3 q8
     (credit z)) 7 rfl rfl
   have q11 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 q8 (credit z))) (Tropic.Op.leSub q3 q8 (credit z)) h
   have q21 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => q8) (Tropic.fork q3 2 (fun h => credit z) fun h => Tropic.Op.sub q3 q8 (credit z)) }) 0 q4 7 rfl rfl
   have q24 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => q8) (Tropic.fork q3 2 (fun h => credit z) fun h => Tropic.Op.sub q3 q8 (credit z)) }) 1 q8 7 rfl rfl
   have q25 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => q8) (Tropic.fork q3 2 (fun h => credit z) fun h => Tropic.Op.sub q3 q8 (credit z)) }) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
   have q27 := fun (q1 : ¬Cheap z (bank z)) => have q17 := (fun (q14 : Tropic.Good q3 true true q8) => have q15 := (Tropic.Step.sign_zero q3 q8 (price_nonneg z (natMat z (bookingNum z))) q14 :); (Tropic.Step.cmp_z q3 (Scale.v
     (d z)) q8 q4 q1 q15 :) :); have q19 := (fun (q7 : ¬Tropic.Cmp q3 (Tropic.Step.two q3) q8 (credit z)) => have q12 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
     (Tropic.Lin.ofSmall _ _ true _ true _ _ q9 q7) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q10 q11) :); have q13 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 _ _ q8 _
     (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 3 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 2 _ 7 rfl rfl) q8 _ (@Tropic.spot_intro q3 _ 1 q8 7 rfl rfl) (@Tropic.Op.subRow q3 q8 _))) _ q12 :); (Tropic.Lin.finish q3
     ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => q8) (Tropic.fork q3 2 (fun h => credit z) fun h => Tropic.Op.sub q3 q8 (credit z)) }) true q8 true (Tropic.Pack.spot (Nat.pow 7 1))
     (@Tropic.spot_intro q3 _ 1 q8 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q13 0 (@Tropic.checked q3 _ _ 7 rfl rfl) q17 :) :); have q20 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19)
     (Tropic.Step.cmp_z q3 (Scale.v (d z)) q8 q4 q1) :); have q22 := (Tropic.Mag.weak _ _ _ _ _ _ q9 _ _ q21 (And.right (credit_ok z)) q20 (Tropic.Mag.rootMark q3 (Scale.v (d z))) :); have q23 := (Tropic.Mag.plus _ _ _ _ q22 _
     (@Tropic.Mag.weak q3 _ _ _ q8 _ (@Tropic.spot_intro q3 _ 1 q8 7 rfl rfl) _ _ q9 (Classical.byContradiction q19) (Tropic.Step.cmp_z q3 (Scale.v (d z)) q8 q4 q1) (@Tropic.Mag.twoMark q3 _)) :);
     have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ q24 q1 q6 _ q23 q25 :); (Tropic.Mag.finish _ _ q26 :)
   exact Classical.byContradiction q27)

theorem bank_full : z.Full z.bank := by
  apply z.full_scalar
  have p := z.bookingNum_pos
  (suffices q0 : ∀ (capture : Finset Nat.Primes), ∀ (x4 : ℝ), ∀ (x5 : ℕ), (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) (∏ p ∈ capture, p.val ^ ⌈x4 * Nat.cast x5⌉₊)) → ∀ (x7 : StationField), @Not (@Eq x7.K (Nat.cast
     (∏ p ∈ capture, p.val ^ ⌈x4 * Nat.cast x5⌉₊)) 0) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q16 := z.k
      have q38 := fun (q1 : ShelfModel.Stage) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q36 := (fun
        (q2 : ShelfModel.Sample → Finset Nat.Primes) (q3 : Rep q1 z.primes q2) => have q34 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 (floorWide z) q4) => have q32 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) =>
        have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (bookingNum._proof_1 z) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q6 (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2
        (@Transfer.Prog.models_empty q1) q3) q5) q7) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (bookingNum z) _ (fun i => ∏ p ∈ q2 i, p.val ^ ⌈q4 i * Nat.cast (q6 i)⌉₊ :) q8 q9 :);
        have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q10 :); have q31 := (fun (q12 : Reidx q1) (q13 : (∀ (i : ShelfModel.Sample), 0 < ∏ p ∈ q2 (q12.run i), p.val ^ ⌈q4 (q12.run i) * Nat.cast (q6 (q12.run i))⌉₊ :)) =>
        have q18 := (Transfer.Prog.models_push _ (fun ρ => Finset Nat.Primes) (HFinset hPrimes) _ z.primes _ (fun i => q2 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q3 q12) :); have q19 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) (fixed ℝ) _ (floorWide z) _ (fun i => q4 (q12.run i)) q18 (Rep.reidx q5 q12) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q12.run i)) q19 (Rep.reidx q7 q12) :);
        have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (bookingNum._proof_1 z) _ q20 :); have q29 := (fun (q14 : ShelfModel.Sample → StationField) (q15 : Rep q12.stage q16 q14) => have q17 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) (fixed StationField) _ q16 _ q14 (@Transfer.Prog.models_empty q12.stage) q15 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (bookingNum z) _ (fun i => ∏ p ∈ q2 (q12.run i), p.val ^ ⌈q4
        (q12.run i) * Nat.cast (q6 (q12.run i))⌉₊ :) q17 q21 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.nn._proof_1 q16 (bookingNum z)) _ q22 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _
        (NF.instZeroElK._proof_1 q16) _ q17 :); have q25 := (Transfer.tr_eq _ _ (NF.nn q16 (bookingNum z)) _ _ _ q23 q24 :); have q27 := (fun (q26 : ShelfModel.Sample) => q0 _ _ _ (q13 q26) (q14 q26) :); have q28 := (Transfer.finish _ _
        (Transfer.tr_not _ _ q25) q27 :); (Transfer.doneBase q12.stage _ q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage (Type 1) StationField) q29 :) :); (Transfer.dischargeProof _ _ _ p _ q11 q31 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q34 :) :);
        (Transfer.dischargeFixed _ _ (HFinset hPrimes) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type _))) q36 :)
      exact Transfer.doneClose _ _ q38); clear p; intro capture capture capture p capture)
  exact_mod_cast p.ne'

theorem natMat_mul (a b) : z.natMat (a*b) = z.natMat a * z.natMat b := by
  rw [natMat,natMat,natMat,← scalar_mul]
  congr 1
  (suffices q0 : ∀ (capture : StationField) (a b : ℕ), Nat.cast (a * b) = HMul.hMul (α := capture.K) (Nat.cast a) (Nat.cast b) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := z.k
      have q15 := NF.instMulElK._proof_1 q4 (NF.nn q4 a) (NF.nn q4 b)
      have q30 := fun (q1 : ShelfModel.Stage) => have q28 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q4 q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4 _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q26 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 a q5) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a _ q5 (@Transfer.Prog.models_empty q1) q6 :);
        have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.nn._proof_1 q4 a) _ (@Transfer.Prog.models_push q1 _ _ _ _ a _ q5 q9 q6) :); have q17 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × StationField) (fun ρ => ρ.2.K) (NF.K q4)
        (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty q4) (NF.nn q4 a) (fun i => ⟨PUnit.unit, q2 i⟩) (fun i => Nat.cast (q5 i)) q9 q16 :); have q24 := (fun (q7 : ShelfModel.Sample → ℕ)
        (q8 : Rep q1 b q7) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ b _ q7 q10 q8 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat a b) _ q11 :);
        have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (a * b) _ (fun i => q5 i * q7 i) q9 q12 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.nn._proof_1 q4 (a * b)) _ q13 :);
        have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.nn._proof_1 q4 b) _ (@Transfer.Prog.models_push q1 _ _ _ _ b _ q7 q9 q8) :); have q19 := (@Transfer.Prog.models_push q1 ((ρ : (_ : PUnit.{1}) × StationField) × ρ.2.K) (fun ρ =>
        ρ.1.2.K) (NF.K q4) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => ρ.2.K) (NF.K q4) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty q4) (NF.nn q4 a)) (NF.nn q4 b)
        (fun i => ⟨⟨PUnit.unit, q2 i⟩, Nat.cast (q5 i)⟩) (fun i => Nat.cast (q7 i)) q17 q18 :); have q20 := (Transfer.tr_eq _ _ (NF.nn q4 (a * b)) _ _ _ q14 (Transfer.Prog.rep_read _ _ _ _ _ q15 _ q19) :); have q22 := (fun
        (q21 : ShelfModel.Sample) => q0 (q2 q21) (q5 q21) (q7 q21) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q20 q22) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q24 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q28 :)
      exact Transfer.doneClose _ _ q30); clear a b; intro capture a b); simp

end Params

theorem Plates.bank_flies {plain} (z : Plates plain) [FlightPage z] (s p n) (hp : z.Has p) :
    z.FliesV s p (n.twist (-z.booking)) n z.bank := by
  obtain ⟨m,e⟩ := z.bookingNum_dvd p hp
  unfold Params.bank
  rw [e,Params.natMat_mul,← Params.powMat_ofNat]
  refine z.fliesV_mul ?_ ((z.ok_natMat m).flies ..)
  simpa only [neg_neg] using z.flies_twist_neg s p n (-z.booking)

end OAI.NumberTheory.RankCircuits.Square
