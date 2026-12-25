-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
/- Based on seed OAI.NumberTheory.RankCircuits.Rectangle.Rates, changed for OAI.NumberTheory.EllipticRank. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Rates
public import OAI.NumberTheory.RankCircuits.Rectangle.Pages

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096

namespace Params
variable (z : Params)

def coal (p : HPrime) : ℝˢ :=
  @Transfer.Prog.read ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) => @ite ℝ (@Eq ℝ (@diffLog (delta% (delta% ρ.1).2).K _ (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact NF.diff._proof_1 (⟨⟨PUnit.unit, hpb0.fst.snd⟩, hpb0.snd⟩)))) : ∀ (ρ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes), NumberField (StationField.K (delta% (delta% (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × StationField) => Nat.Primes) (Sigma.mk (β := fun (ρ : PUnit.{1}) => StationField) PUnit.unit (delta% (delta% ρ.1).2)) (delta% ρ.2)).1).2))) ρ) (delta% ρ.2)) 0) _ 0 (@HMul.hMul ℝ ℝ ℝ _ (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) _ (by
      (set_option backward.isDefEq.respectTransparency false in
       exact @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0))))) (@HAdd.hAdd ℝ ℝ ℝ _ (@diffLog (delta% (delta% ρ.1).2).K _ (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact NF.diff._proof_1 (⟨⟨PUnit.unit, hpb0.fst.snd⟩, hpb0.snd⟩)))) : ∀ (ρ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes), NumberField (StationField.K (delta% (delta% (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × StationField) => Nat.Primes) (Sigma.mk (β := fun (ρ : PUnit.{1}) => StationField) PUnit.unit (delta% (delta% ρ.1).2)) (delta% ρ.2)).1).2))) ρ) (delta% ρ.2)) (Real.log (Nat.cast (delta% ρ.2).val))))) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) p) (fixed ℝ) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q10 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q4 q7 q5 :);
         have q9 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => if diffLog ρ.1.2.K ρ.2 = 0 then 0 else 2 * (diffLog ρ.1.2.K ρ.2 + Real.log (Nat.cast ρ.2.val))) _ (fixed ℝ) _ q8 (@Transfer.tr_std q1 Type ℝ) :);
         (Transfer.doneBase q1 _ q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q12 :)
       exact Transfer.doneClose _ _ q14))

theorem coal_bounds (p : HPrime) :
    0 ≤ z.coal p ∧ z.coal p ≤ 2 * (z.k.diff p + p.log) := by
  have a := z.k.diff_nonneg p
  have b := p.log_pos
  (suffices q0 : ∀ (capture : StationField), ∀ (x6 : Nat.Primes), (@LE.le ℝ _ 0 (@diffLog capture.K _ (NF.diff._proof_1 ⟨⟨PUnit.unit, capture⟩, x6⟩) x6)) → (0 < Real.log (Nat.cast x6.val)) → @And (@LE.le ℝ _ 0 (@ite ℝ (@Eq ℝ
     (@diffLog capture.K _ (coal._proof_1 ⟨⟨PUnit.unit, capture⟩, x6⟩) x6) 0) _ 0 (@HMul.hMul ℝ ℝ ℝ _ (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) _ coal._proof_2)) (@HAdd.hAdd ℝ ℝ ℝ _ (@diffLog capture.K _ (coal._proof_1
     ⟨⟨PUnit.unit, capture⟩, x6⟩) x6) (Real.log (Nat.cast x6.val)))))) (@LE.le ℝ _ (@ite ℝ (@Eq ℝ (@diffLog capture.K _ (coal._proof_1 ⟨⟨PUnit.unit, capture⟩, x6⟩) x6) 0) _ 0 (@HMul.hMul ℝ ℝ ℝ _ (@OfNat.ofNat ℝ (nat_lit 2)
     (@instOfNatAtLeastTwo ℝ (nat_lit 2) _ coal._proof_2)) (@HAdd.hAdd ℝ ℝ ℝ _ (@diffLog capture.K _ (coal._proof_1 ⟨⟨PUnit.unit, capture⟩, x6⟩) x6) (Real.log (Nat.cast x6.val))))) (@HMul.hMul ℝ ℝ ℝ _ (Nat.cast (nat_lit 2))
     (@HAdd.hAdd ℝ ℝ ℝ _ (@diffLog capture.K _ (NF.diff._proof_1 ⟨⟨PUnit.unit, capture⟩, x6⟩) x6) (Real.log (Nat.cast x6.val))))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := fixed ℝ
      let q11 := NF.diff z.k p
      have q17 := @hnatCast._proof_1 ℝ Real.instNatCast (HPrime.nat p)
      have q33 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q41 := fun (q28 : ShelfModel.Stage) => have q39 := (fun (q29 : ShelfModel.Sample → StationField) (q30 : Rep q28 z.k q29) => have q34 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q29
        (@Transfer.Prog.models_empty q28) q30 :); have q37 := (fun (q31 : ShelfModel.Sample → Nat.Primes) (q32 : Rep q28 p q31) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q31 q34 q32 :);
        have q36 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => if diffLog ρ.1.2.K ρ.2 = 0 then 0 else 2 * (diffLog ρ.1.2.K ρ.2 + Real.log (Nat.cast ρ.2.val))) _ q6 _ q35 (@Transfer.tr_std q28 Type ℝ) :);
        (Transfer.doneBase q28 _ q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 Type Nat.Primes) q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 (Type 1) StationField) q39 :)
      let q47 := q11 + HPrime.log p
      have q49 := @instAddHy._proof_1 ℝ Real.instAdd q11 (HPrime.log p)
      have q70 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q68 := (fun
        (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q66 := (fun
        (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q4 q8 q5 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.diff._proof_2 z.k p) _ q9 :);
        have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q11 _ (fun i => diffLog (q2 i).K (q4 i)) q7 q10 :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q12 :); have q65 := (fun (q14 : Reidx q1)
        (q15 : ∀ (i : ShelfModel.Sample), 0 ≤ diffLog (q2 (q14.run i)).K (q4 (q14.run i))) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q14.stage)
        (@Transfer.tr_std q14.stage ℝ 0) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q5 q14) :);
        have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (HPrime.nat._proof_1 p) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q4 (q14.run i)).val)
        (@Transfer.Prog.models_empty q14.stage) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (HPrime.num p) _ (fun i => Nat.cast (q4 (q14.run i)).val) (@Transfer.Prog.models_empty q14.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q20) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (HPrime.num p)) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (HPrime.log p) _ (fun i => Real.log
        (Nat.cast (q4 (q14.run i)).val)) q16 q22 :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q23 :); have q64 := (fun (q25 : Reidx q14.stage) (q26 : ∀ (i : ShelfModel.Sample), 0 < Real.log (Nat.cast (q4 (q14.run
        (q25.run i))).val)) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q25.stage) (@Transfer.tr_std q25.stage ℝ 0) :); have q42 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run (q25.run i))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx q3 q14) q25) :); have q43 := (Transfer.Prog.models_push _ (fun ρ =>
        Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q25.run i))) q42 (Rep.reidx (Rep.reidx q5 q14) q25) :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q41) _ q43 :); have q45 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q6 _ (coal z p) _ (fun i => if diffLog (q2 (q14.run (q25.run i))).K (q4 (q14.run (q25.run i))) = 0 then 0 else 2 * (diffLog (q2 (q14.run (q25.run i))).K (q4 (q14.run (q25.run i))) + Real.log (Nat.cast (q4 (q14.run
        (q25.run i))).val))) q27 q44 :); have q46 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q45 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ 2 _ (fun i => Nat.cast 2)
        (@Transfer.Prog.models_empty q25.stage) (@Transfer.tr_std q25.stage ℝ (Nat.cast 2)) :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.diff._proof_2 z.k p) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx q3 q14) q25)) (Rep.reidx (Rep.reidx q5 q14) q25)) :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q6 _ q11 _ (fun i => diffLog (q2 (q14.run (q25.run i))).K (q4 (q14.run (q25.run i)))) (@Transfer.Prog.models_empty q25.stage) q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i =>
        (q4 (q14.run (q25.run i))).val) (@Transfer.Prog.models_empty q25.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (HPrime.nat._proof_1 p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q25.stage)
        (Rep.reidx (Rep.reidx q5 q14) q25))) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (HPrime.num p) _ (fun i => Nat.cast (q4 (q14.run (q25.run i))).val) (@Transfer.Prog.models_empty q25.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q52) :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (HPrime.num p)) _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (HPrime.log p) _ (fun i => Real.log
        (Nat.cast (q4 (q14.run (q25.run i))).val)) q51 q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q47 _ (fun i => diffLog (q2 (q14.run (q25.run i))).K (q4 (q14.run (q25.run i))) + Real.log (Nat.cast (q4 (q14.run
        (q25.run i))).val)) q48 (Transfer.Prog.rep_read _ _ _ _ _ q49 _ q55) :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 2 q47) _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _
        (coal z p) _ (fun i => if diffLog (q2 (q14.run (q25.run i))).K (q4 (q14.run (q25.run i))) = 0 then 0 else 2 * (diffLog (q2 (q14.run (q25.run i))).K (q4 (q14.run (q25.run i))) + Real.log (Nat.cast (q4 (q14.run (q25.run i))).val)))
        (@Transfer.Prog.models_empty q25.stage) q44 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (2 * q47) _ (fun i => Nat.cast 2 * (diffLog (q2 (q14.run (q25.run i))).K (q4 (q14.run (q25.run i))) + Real.log (Nat.cast (q4
        (q14.run (q25.run i))).val))) q58 q57 :); have q60 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q59 :); have q62 := (fun (q61 : ShelfModel.Sample) => q0 _ _ (q15 (q25.run q61)) (q26 q61) :);
        have q63 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q46 q60) q62 :); (Transfer.doneBase q25.stage _ q63 :) :); (Transfer.dischargeProof _ _ _ b _ q24 q64 :) :); (Transfer.dischargeProof _ _ _ a _ q13 q65 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q68 :)
      exact Transfer.doneClose _ _ q70); clear p a b; intro capture p a b)
  push_cast
  split <;> constructor <;> linarith

lemma fare_coal (s : Slot) (p : HPrime) :
    z.fare p (z.sepBill s p) ≤ (s.t + 1/z.n) * z.coal p := by
  by_cases h : z.k.diff p = 0
  · (suffices q0 : ∀ (capture : StationField), ∀ (x6 : Nat.Primes), (@Eq ℝ (@diffLog capture.K _ (NF.diff._proof_1 ⟨⟨PUnit.unit, capture⟩, x6⟩) x6) 0) → ∀ (x8 : Stamp), ∀ (x9 : ℕ), @LE.le ℝ _ (@HDiv.hDiv ℝ ℝ ℝ _ (@HMul.hMul ℝ ℝ ℝ _
       (@Int.cast ℝ _ (@Nat.cast ℤ _ (@HMul.hMul ℕ ℕ ℕ _ (Nat.cast (nat_lit 2) * Stamp.m x8 x9) (@Nat.ceil ℝ _ _ _ (@HDiv.hDiv ℝ ℝ ℝ _ (@diffLog capture.K _ (sepBill._proof_1 ⟨⟨PUnit.unit, capture⟩, x6⟩) x6) (Real.log
       (Nat.cast x6.val))))))) (Real.log (Nat.cast x6.val))) (Nat.cast x9)) (@HMul.hMul ℝ ℝ ℝ _ (x8.t + 1 / Nat.cast x9) (@ite ℝ (@Eq ℝ (@diffLog capture.K _ (coal._proof_1 ⟨⟨PUnit.unit, capture⟩, x6⟩) x6) 0) _ 0 (@HMul.hMul ℝ ℝ ℝ _
       (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) _ coal._proof_2)) (@HAdd.hAdd ℝ ℝ ℝ _ (@diffLog capture.K _ (coal._proof_1 ⟨⟨PUnit.unit, capture⟩, x6⟩) x6) (Real.log (Nat.cast x6.val)))))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q16 := z.n
        let q17 := fixed ℝ
        let q18 : (Hy ℤ) := hnatCast (sepBill z s p)
        let q19 : (Hy ℝ) := hintCast q18
        let q20 := q19 * HPrime.log p
        let q21 : (Hy ℝ) := hnatCast q16
        have q22 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q20 q21
        have q23 := @instMulHy._proof_1 ℝ Real.instMul q19 (HPrime.log p)
        have q24 := @hnatCast._proof_1 ℤ instNatCastInt (sepBill z s p)
        let q25 := Slot.m s q16
        have q26 := sepBill._proof_2 z p
        let q27 := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fun ρ => ⌈diffLog ρ.1.2.K ρ.2 / Real.log (Nat.cast ρ.2.val)⌉₊) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ =>
          Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) (fixed ℕ) q26
        have q40 := @hnatCast._proof_1 ℝ Real.instNatCast (HPrime.nat p)
        let q52 := 1 / q21
        let q53 := Slot.t s + q52
        have q54 := @instMulHy._proof_1 ℝ Real.instMul q53 (coal z p)
        have q55 := @instAddHy._proof_1 ℝ Real.instAdd (Slot.t s) q52
        have q59 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv 1 q21
        have q68 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have q76 := fun (q63 : ShelfModel.Stage) => have q74 := (fun (q64 : ShelfModel.Sample → StationField) (q65 : Rep q63 z.k q64) => have q69 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q64
          (@Transfer.Prog.models_empty q63) q65 :); have q72 := (fun (q66 : ShelfModel.Sample → Nat.Primes) (q67 : Rep q63 p q66) => have q70 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q66 q69 q67 :);
          have q71 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => if diffLog ρ.1.2.K ρ.2 = 0 then 0 else 2 * (diffLog ρ.1.2.K ρ.2 + Real.log (Nat.cast ρ.2.val))) _ q17 _ q70 (@Transfer.tr_std q63 Type ℝ) :);
          (Transfer.doneBase q63 _ q71 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q63 Type Nat.Primes) q72 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q63 (Type 1) StationField) q74 :)
        have q93 := fun (q1 : ShelfModel.Stage) => have q91 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q89 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q4 q6 q5 :);
          have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.diff._proof_2 z.k p) _ q7 :); have q9 := (Transfer.tr_eq _ _ (NF.diff z.k p) _ _ _ q8 (@Transfer.tr_std q1 ℝ 0) :); have q88 := (fun (q10 : Reidx q1)
          (q11 : ∀ (i : ShelfModel.Sample), diffLog (q2 (q10.run i)).K (q4 (q10.run i)) = 0) => have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q10.stage)
          (@Transfer.tr_std q10.stage ℕ (Nat.cast 2)) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ q26 _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
          (@Transfer.Prog.models_empty q10.stage) (@Rep.reidx q1 _ _ _ q2 q3 q10)) (@Rep.reidx q1 _ _ p q4 q5 q10)) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q10.run i))
          (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q5 q10) :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (HPrime.nat._proof_1 p) _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _
          (fun i => (q4 (q10.run i)).val) (@Transfer.Prog.models_empty q10.stage) q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q17 _ (HPrime.num p) _ (fun i => Nat.cast (q4 (q10.run i)).val)
          (@Transfer.Prog.models_empty q10.stage) (Transfer.Prog.rep_read _ _ _ _ _ q40 _ q43) :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (HPrime.num p)) _ q44 :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q76) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q10.stage) (@Rep.reidx q1 _ _ _ q2 q3 q10)) (Rep.reidx q5 q10)) :);
          have q86 := (fun (q12 : ShelfModel.Sample → Stamp) (q13 : Rep q10.stage s q12) => have q56 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q12 (@Transfer.Prog.models_empty q10.stage) q13 :);
          have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.t._proof_1 s) _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q17 _ (Slot.t s) _ (fun i => (q12 i).t) (@Transfer.Prog.models_empty q10.stage) q57 :);
          have q84 := (fun (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q10.stage q16 q14) => have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.m._proof_1 s q16) _ (@Transfer.Prog.models_push _ _ _ _ _ q16 _ q14 (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ s _ q12 (@Transfer.Prog.models_empty q10.stage) q13) q15) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q25 _ (fun i => Stamp.m (q12 i) (q14 i)) q28 q29 :);
          have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 q25) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 * q25) _ (fun i => Nat.cast 2 * Stamp.m (q12 i) (q14 i))
          (@Transfer.Prog.models_empty q10.stage) q31 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q27 _ (fun i => ⌈diffLog (q2 (q10.run i)).K (q4 (q10.run i)) / Real.log (Nat.cast (q4
          (q10.run i)).val)⌉₊) q32 q33 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat (2 * q25) q27) _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (sepBill z s p) _
          (fun i => Nat.cast 2 * Stamp.m (q12 i) (q14 i) * ⌈diffLog (q2 (q10.run i)).K (q4 (q10.run i)) / Real.log (Nat.cast (q4 (q10.run i)).val)⌉₊) (@Transfer.Prog.models_empty q10.stage) q35 :); have q37 := (Transfer.Prog.models_push _
          (fun ρ => ℤ) (fixed ℤ) _ q18 _ (fun i => Nat.cast (Nat.cast 2 * Stamp.m (q12 i) (q14 i) * ⌈diffLog (q2 (q10.run i)).K (q4 (q10.run i)) / Real.log (Nat.cast (q4 (q10.run i)).val)⌉₊)) (@Transfer.Prog.models_empty q10.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q24 _ q36) :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast q18) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q17 _ q19 _ (fun i =>
          Int.cast (Nat.cast (Nat.cast 2 * Stamp.m (q12 i) (q14 i) * ⌈diffLog (q2 (q10.run i)).K (q4 (q10.run i)) / Real.log (Nat.cast (q4 (q10.run i)).val)⌉₊))) (@Transfer.Prog.models_empty q10.stage) q38 :);
          have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q17 _ (HPrime.log p) _ (fun i => Real.log (Nat.cast (q4 (q10.run i)).val)) q39 q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q17 _ q20 _ (fun i => Int.cast
          (Nat.cast (Nat.cast 2 * Stamp.m (q12 i) (q14 i) * ⌈diffLog (q2 (q10.run i)).K (q4 (q10.run i)) / Real.log (Nat.cast (q4 (q10.run i)).val)⌉₊)) * Real.log (Nat.cast (q4 (q10.run i)).val)) (@Transfer.Prog.models_empty q10.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q23 _ q46) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16 _ q14 (@Transfer.Prog.models_empty q10.stage) q15 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℝ Real.instNatCast q16) _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q17 _ q21 _ (fun i => Nat.cast (q14 i)) q47 q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q17 _
          (fare z p q18) _ (fun i => Int.cast (Nat.cast (Nat.cast 2 * Stamp.m (q12 i) (q14 i) * ⌈diffLog (q2 (q10.run i)).K (q4 (q10.run i)) / Real.log (Nat.cast (q4 (q10.run i)).val)⌉₊)) * Real.log (Nat.cast (q4
          (q10.run i)).val) / Nat.cast (q14 i)) (@Transfer.Prog.models_empty q10.stage) (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q50) :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ q59 _ (@Transfer.Prog.models_push _ _ _ q17 _ q21 _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ q17 _ _ _ _ (@Transfer.Prog.models_empty q10.stage) (@Transfer.tr_std _ ℝ _)) q49) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q17 _ q52 _ (fun i => 1 / Nat.cast
          (q14 i)) q58 q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q17 _ q53 _ (fun i => (q12 i).t + 1 / Nat.cast (q14 i)) (@Transfer.Prog.models_empty q10.stage) (Transfer.Prog.rep_read _ _ _ _ _ q55 _ q61) :);
          have q78 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q17 _ (coal z p) _ (fun i => if diffLog (q2 (q10.run i)).K (q4 (q10.run i)) = 0 then 0 else 2 * (diffLog (q2 (q10.run i)).K (q4 (q10.run i)) + Real.log (Nat.cast (q4
          (q10.run i)).val))) q62 q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q17 _ (q53 * coal z p) _ (fun i => ((q12 i).t + 1 / Nat.cast (q14 i)) * if diffLog (q2 (q10.run i)).K (q4
          (q10.run i)) = 0 then 0 else 2 * (diffLog (q2 (q10.run i)).K (q4 (q10.run i)) + Real.log (Nat.cast (q4 (q10.run i)).val))) q51 (Transfer.Prog.rep_read _ _ _ _ _ q54 _ q78) :); have q80 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q79 :); have q82 := (fun (q81 : ShelfModel.Sample) => q0 _ _ (q11 q81) (q12 q81) (q14 q81) :); (Transfer.doneBase q10.stage _ (Transfer.finish _ _ q80 q82) :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q10.stage Type ℕ) q84 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage Type Stamp) q86 :) :); (Transfer.dischargeProof _ _ _ h _ q9 q88 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q1 Type Nat.Primes) q89 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q91 :)
        exact Transfer.doneClose _ _ q93); clear s p h; intro capture p h s capture); simp [h]
  · exact le_trans (z.sepBill_le s p).2 (by
      (suffices q0 : ∀ (capture : StationField), ∀ (x6 : Nat.Primes), (@Not (@Eq ℝ (@diffLog capture.K _ (NF.diff._proof_1 ⟨⟨PUnit.unit, capture⟩, x6⟩) x6) 0)) → ∀ (x8 : Stamp), ∀ (x9 : ℕ), @LE.le ℝ Real.instPreorder.toLE
         (@HMul.hMul ℝ ℝ ℝ _ (Nat.cast (nat_lit 2) * (x8.t + OfNat.ofNat (nat_lit 1) / Nat.cast x9)) (@HAdd.hAdd ℝ ℝ ℝ _ (@diffLog capture.K _ (NF.diff._proof_1 ⟨⟨PUnit.unit, capture⟩, x6⟩) x6) (Real.log (Nat.cast x6.val))))
         (@HMul.hMul ℝ ℝ ℝ _ (x8.t + 1 / Nat.cast x9) (@ite ℝ (@Eq ℝ (@diffLog capture.K _ (coal._proof_1 ⟨⟨PUnit.unit, capture⟩, x6⟩) x6) 0) _ 0 (@HMul.hMul ℝ ℝ ℝ _ (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ
         (nat_lit 2) _ coal._proof_2)) (@HAdd.hAdd ℝ ℝ ℝ _ (@diffLog capture.K _ (coal._proof_1 ⟨⟨PUnit.unit, capture⟩, x6⟩) x6) (Real.log (Nat.cast x6.val)))))) from (by
          set_option backward.isDefEq.respectTransparency false in
          let q9 := NF.diff z.k p
          let q18 := fixed ℝ
          have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
          let q20 : (Hy ℝ) := hnatCast z.n
          let q21 := 1 / q20
          let q22 := Slot.t s + q21
          let q23 := 2 * q22
          let q24 := q9 + HPrime.log p
          have q26 := @instAddHy._proof_1 ℝ Real.instAdd (Slot.t s) q21
          have q30 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv 1 q20
          have q39 := @instAddHy._proof_1 ℝ Real.instAdd q9 (HPrime.log p)
          have q42 := @hnatCast._proof_1 ℝ Real.instNatCast (HPrime.nat p)
          have q52 := @instMulHy._proof_1 ℝ Real.instMul q22 (coal z p)
          have q65 := fun (q53 : ShelfModel.Stage) => have q63 := (fun (q54 : ShelfModel.Sample → StationField) (q55 : Rep q53 z.k q54) => have q58 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q54
            (@Transfer.Prog.models_empty q53) q55 :); have q61 := (fun (q56 : ShelfModel.Sample → Nat.Primes) (q57 : Rep q53 p q56) => have q59 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q56 q58 q57 :);
            have q60 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => if diffLog ρ.1.2.K ρ.2 = 0 then 0 else 2 * (diffLog ρ.1.2.K ρ.2 + Real.log (Nat.cast ρ.2.val))) _ q18 _ q59 (@Transfer.tr_std q53 Type ℝ) :);
            (Transfer.doneBase q53 _ q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q53 Type Nat.Primes) q61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q53 (Type 1) StationField) q63 :)
          have q84 := fun (q1 : ShelfModel.Stage) => have q82 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
            (@Transfer.Prog.models_empty q1) q3 :); have q80 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q4 q6 q5 :);
            have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.diff._proof_2 z.k p) _ q7 :); have q10 := (Transfer.tr_eq _ _ q9 _ _ _ q8 (@Transfer.tr_std q1 ℝ 0) :);
            have q78 : (∀ (q11 : Reidx q1), (∀ (i : ShelfModel.Sample), ¬diffLog (q2 (q11.run i)).K (q4 (q11.run i)) = 0) → Transfer.Need q11.stage (Transfer.charge (Transfer.charge ShelfModel.Stage.first (std ℕ) z.n) (std Stamp) s)
              (Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun ρ => ρ.fst.snd ≤ ρ.snd) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun ρ => ℝ) q18 (Transfer.Prog.push Unit (fun ρ => ℝ) q18 Transfer.Prog.empty (q23 * q24))
              (q22 * coal z p)))) := (fun (q11 : Reidx q1) (q12 : ∀ (i : ShelfModel.Sample), ¬diffLog (q2 (q11.run i)).K (q4 (q11.run i)) = 0) => let q13 := (q11.stage :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ 2 _
            (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q13) (@Transfer.tr_std q13 ℝ (Nat.cast 2)) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q13)
            (@Transfer.tr_std q13 ℝ 1) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.diff._proof_2 z.k p) _ (@Transfer.Prog.models_push q13 _ _ _ _ p _ _ (@Transfer.Prog.models_push q13 (PUnit.{1}) _ _ _ _ _ _
            (@Transfer.Prog.models_empty q13) (@Rep.reidx q1 _ _ _ q2 q3 q11)) (@Rep.reidx q1 _ _ p q4 q5 q11)) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ q9 _ (fun i => diffLog (q2 (q11.run i)).K (q4 (q11.run i)))
            (@Transfer.Prog.models_empty q13) q40 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q11.run i)) (@Transfer.Prog.models_empty q13) (Rep.reidx q5 q11) :);
            have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (HPrime.nat._proof_1 p) _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q4 (q11.run i)).val)
            (@Transfer.Prog.models_empty q13) q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ (HPrime.num p) _ (fun i => Nat.cast (q4 (q11.run i)).val) (@Transfer.Prog.models_empty q13)
            (Transfer.Prog.rep_read _ _ _ _ _ q42 _ q45) :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (HPrime.num p)) _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ (HPrime.log p) _ (fun i =>
            Real.log (Nat.cast (q4 (q11.run i)).val)) q41 q47 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q65) _ (@Transfer.Prog.models_push q13 _ _ _ _ p _ _ (@Transfer.Prog.models_push q13
            (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q13) (@Rep.reidx q1 _ _ _ q2 q3 q11)) (Rep.reidx q5 q11)) :); have q76 := (fun (q14 : ShelfModel.Sample → Stamp) (q15 : Rep q13 s q14) =>
            have q27 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q14 (@Transfer.Prog.models_empty q13) q15 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.t._proof_1 s) _ q27 :);
            have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ (Slot.t s) _ (fun i => (q14 i).t) (@Transfer.Prog.models_empty q13) q28 :); have q74 := (fun (q16 : ShelfModel.Sample → ℕ) (q17 : Rep q13 z.n q16) =>
            have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q16 (@Transfer.Prog.models_empty q13) q17 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ q32 :);
            have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ q20 _ (fun i => Nat.cast (q16 i)) q31 q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ q21 _ (fun i => 1 / Nat.cast (q16 i)) q29
            (Transfer.Prog.rep_read _ _ _ _ _ q30 _ q34) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ q22 _ (fun i => (q14 i).t + 1 / Nat.cast (q16 i)) q25 (Transfer.Prog.rep_read _ _ _ _ _ q26 _ q35) :);
            have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 2 q22) _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ q23 _ (fun i => Nat.cast 2 * ((q14 i).t + 1 / Nat.cast (q16 i)))
            (@Transfer.Prog.models_empty q13) q37 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ q24 _ (fun i => diffLog (q2 (q11.run i)).K (q4 (q11.run i)) + Real.log (Nat.cast (q4 (q11.run i)).val)) q38
            (Transfer.Prog.rep_read _ _ _ _ _ q39 _ q48) :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q23 q24) _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ (q23 * q24) _
            (fun i => Nat.cast 2 * ((q14 i).t + 1 / Nat.cast (q16 i)) * (diffLog (q2 (q11.run i)).K (q4 (q11.run i)) + Real.log (Nat.cast (q4 (q11.run i)).val))) (@Transfer.Prog.models_empty q13) q50 :);
            have q67 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ q22 _ (fun i => (q14 i).t + 1 / Nat.cast (q16 i)) (@Transfer.Prog.models_empty q13) (Transfer.Prog.rep_read _ _ _ _ _ q26 _ q35) :);
            have q68 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ (coal z p) _ (fun i => if diffLog (q2 (q11.run i)).K (q4 (q11.run i)) = 0 then 0 else 2 * (diffLog (q2 (q11.run i)).K (q4 (q11.run i)) + Real.log (Nat.cast (q4
            (q11.run i)).val))) q67 q66 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ (q22 * coal z p) _ (fun i => ((q14 i).t + 1 / Nat.cast (q16 i)) * if diffLog (q2 (q11.run i)).K (q4
            (q11.run i)) = 0 then 0 else 2 * (diffLog (q2 (q11.run i)).K (q4 (q11.run i)) + Real.log (Nat.cast (q4 (q11.run i)).val))) q51 (Transfer.Prog.rep_read _ _ _ _ _ q52 _ q68) :); have q70 := (Transfer.Prog.tr_readProp _ (fun ρ =>
            ρ.1.2 ≤ ρ.2) _ _ q69 :); have q72 := (fun (q71 : ShelfModel.Sample) => q0 _ _ (q12 q71) (q14 q71) (q16 q71) :); (Transfer.doneBase q13 _ (Transfer.finish _ _ q70 q72) :) :); (Transfer.dischargeFixed _ _ _ _ _
            (@Transfer.tr_std q13 Type ℕ) q74 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 Type Stamp) q76 :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_not _ _ q10) q78 :) :); (Transfer.dischargeFixed _ _ _ _ _
            (@Transfer.tr_std q1 Type Nat.Primes) q80 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q82 :)
          exact Transfer.doneClose _ _ q84); clear s p h; intro capture p h s capture)
      rw [if_neg h]
      exact le_of_eq (by ring))

end Params

namespace Factory
variable (z : Factory) {s : Slot} {p : HPrime}
variable (hs : z.Live s) (hp : z.Has p)
include hs hp

set_option maxHeartbeats 4000000 in
theorem cost_sep_le :
    z.cost s p .sep ≤ z.G.res (s.t * s.nu * z.coal p) := by
  have he : z.d.Mod (z.load (z.sepBill s p)) := by (set_option backward.isDefEq.respectTransparency false in
                                                    let q2 := z.toParams
                                                    let q3 := Params.d q2
                                                    let q4 : (Hy ℤ) := hnatCast (Params.sepBill q2 s p)
                                                    have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                    let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                    let q8 := Tropic.Step.two q7
                                                    let q9 := q2.k
                                                    let q10 := NF.diff q9 p
                                                    let q11 := HPrime.log p
                                                    let q12 := q10 + q11
                                                    let q13 := NF.rd q9
                                                    let q14 := q2.toSettings
                                                    let q15 := Scale.v q14.G
                                                    let q16 := Tropic.Step.one q7
                                                    have q17 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q15 q16) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                                    let q18 := Scale.v q14.sharp
                                                    have q19 := Tropic.Step.cmp_link q7 q18 q15 q16 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q17)
                                                    let q21 : (Hy ℝ) := hintCast q4
                                                    let q22 := Scale.v q3
                                                    let q23 : (Hy ℝ) := hnatCast q14.n
                                                    have q27 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                    let q28 := Tropic.Op.inv q7 2
                                                    have q29 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q7 q16 2) (Tropic.Op.oneRow q7)
                                                    let q30 := Tropic.Op.sub q7 q10 q13
                                                    let q31 := q21 * q11
                                                    let q32 := q31 / q23
                                                    let q33 := 2 * (Slot.t s + 1 / q23)
                                                    let q34 := Params.slotCap q2
                                                    let q35 := Tropic.Op.sub q7 (Slot.t s) q34
                                                    let q36 := Tropic.Op.inv q7 q23
                                                    let q37 := Params.floorWide q2
                                                    let q38 := Tropic.Op.sub q7 (HB.b (Slot.I s)) q34
                                                    let q39 := Tropic.Op.sub q7 (HB.b (Slot.I s)) (HB.a (Slot.I s))
                                                    let q40 := Tropic.Op.sub q7 (HB.b (Slot.I s)) (2 * Slot.a s)
                                                    let q41 := Scale.v q14.h
                                                    let q42 := Tropic.Op.sub q7 q34 q16
                                                    let q43 : (Tropic.Basis q7) := { base := 63, env := Tropic.fork q7 19 (Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q13) fun h => q12) (Tropic.fork q7 2
                                                                                       (fun h => q30) (Tropic.fork q7 3 (fun h => Tropic.Op.sub q7 q32 (q33 * q12)) fun h => q33 * q12))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => q32)
                                                                                       fun h => 1 / 2) (Tropic.fork q7 7 (fun h => q28) (Tropic.fork q7 8 (fun h => Tropic.Op.sub q7 (1 / 2) q11) fun h => q11)))) (Tropic.fork q7 14
                                                                                       (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => q35) fun h => q34) (Tropic.fork q7 12 (fun h => Slot.t s) (Tropic.fork q7 13 (fun h => q16) fun h =>
                                                                                       q21 / q23))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => q21) fun h => q36) (Tropic.fork q7 17 (fun h => q31) (Tropic.fork q7 18 (fun h => q33)
                                                                                       fun h => Tropic.Step.cost q7 q34))))) (Tropic.fork q7 29 (Tropic.fork q7 24 (Tropic.fork q7 21 (Tropic.fork q7 20 (fun h => q37) fun h =>
                                                      Tropic.Step.cost q7 q37) (Tropic.fork q7 22 (fun h => q22) (Tropic.fork q7 23 (fun h => Tropic.Step.cost q7 q22) fun h => q38))) (Tropic.fork q7 26 (Tropic.fork q7 25 (fun h => HB.b
                                                      (Slot.I s)) fun h => q39) (Tropic.fork q7 27 (fun h => HB.a (Slot.I s)) (Tropic.fork q7 28 (fun h => 2 * Slot.a s) fun h => q40)))) (Tropic.fork q7 34 (Tropic.fork q7 31
                                                      (Tropic.fork q7 30 (fun h => 1 / q23) fun h => Slot.t s + 1 / q23) (Tropic.fork q7 32 (fun h => hnatCast q14.T ^ 4) (Tropic.fork q7 33 (fun h => q23) fun h => hnatCast q14.T)))
                                                      (Tropic.fork q7 37 (Tropic.fork q7 35 (fun h => q14.bar) (Tropic.fork q7 36 (fun h => q41) fun h => Tropic.Step.cost q7 q41)) (Tropic.fork q7 38 (fun h => q15) (Tropic.fork q7 39
                                                      (fun h => q10) fun h => q42))))) }
                                                    have q44 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q43 6 (1 / 2) 63 rfl rfl) _ _ (Tropic.spot_intro q7 q43 7 q28 63 rfl rfl) _ _ q29
                                                    have q45 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q7 q43 8 _ 63 rfl rfl) _ _ (Tropic.spot_intro q7 q43 9 q11 63 rfl rfl) _ _ (Tropic.spot_intro q7 q43 6 (1 / 2) 63 rfl rfl)
                                                      (Tropic.Op.subRow q7 (1 / 2) q11)
                                                    have q46 := Tropic.Lin.ofZero _ _ true q28 _ (Tropic.Lin.rzPlus _ _ _ q44 _ q45)
                                                    have q48 := Tropic.spot_intro q7 q43 8 (Tropic.Op.sub q7 (1 / 2) q11) 63 rfl rfl
                                                    have q49 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (1 / 2) q11)) (Tropic.Op.leSub q7 (1 / 2) q11) (And.left (HPrime.log_bounds p))
                                                    have q51 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 2)
                                                    have q53 := fun (q26 : ¬Tropic.Promo q7 true q28 q11) => have q47 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q43 9 q11 63 rfl rfl) q26 :);
                                                      have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 9))) q47 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 8)))
                                                      (Tropic.Lin.ofGood _ _ _ q28 _ _ _ q48 q49) :); (Tropic.Lin.finish q7 q43 true q28 true (Tropic.Pack.spot (Nat.pow 63 7)) (@Tropic.spot_intro q7 _ 7 q28 63 rfl rfl) (Tropic.Pack.plus
                                                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                         (Tropic.Pack.spot (Nat.pow 63 7)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 8)) (Tropic.Pack.spot
                                                                                                         (Nat.pow 63 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                         (Nat.pow 63 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 8))))) (Tropic.Lin.plus _ _ _ _ _ q46 _ q50) 0
                                                                                                         (@Tropic.checked q7 q43 _ 63 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q51) :)
                                                    have q54 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q53)
                                                    have q57 := fun (q55 : Tropic.Good q7 false false q28) => Tropic.Op.scalePos _ _ _ _ q51 (Tropic.Step.of_zero _ _ true q55)
                                                    let q60 := Scale.v q14.u
                                                    let q61 := Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q22 q34) q37) q60
                                                    have q66 := @Iff.mp _ (¬Tropic.Cmp q7 q18 q23 (hnatCast q14.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q14))
                                                    have q68 := fun (q65 : Tropic.Good q7 false false q36) => have q67 := (Iff.mp (Tropic.Step.inv_good q7 q23 q36 rfl false false) q65 :); (Tropic.Step.cmp_z _ _ _ _ q66 q67 :)
                                                    have q73 := Tropic.spot_intro q7 q43 3 (Tropic.Op.sub q7 q32 (q33 * q12)) 63 rfl rfl
                                                    have q74 := @Iff.mp (Params.fare q2 p q4 ≤ q33 * q12) (Tropic.Good q7 true true (Tropic.Op.sub q7 q32 (q33 * q12))) (@Tropic.Op.leSub q7 q32 _) (@And.right _ _ (@Params.sepBill_le q2 s p))
                                                    have q80 := fun (q78 : ¬Tropic.Good q7 true false q11) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q53) (Tropic.Step.sign_cover _ _ q78)
                                                    have q81 := Tropic.Step.prod_sign q7 q21 q11 q31 rfl false false (@And.left _ _ (@Params.sepBill_le q2 s p)) (Classical.byContradiction q80)
                                                    have q84 := fun (q82 : ¬Tropic.Good q7 true false q36) => @Iff.mp (q23 > 0) (¬Tropic.Good q7 true true q23) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q23) (@And.left _ _
                                                      (@Settings.on_n q14)) (@Iff.mp _ _ (@Tropic.Step.inv_good q7 q23 q36 rfl _ _) (@Tropic.Step.sign_cover q7 q36 q82))
                                                    have q85 := Tropic.Step.prod_sign q7 q31 q36 q32 (Tropic.Op.divRow q7 q31 q23) false false q81 (Classical.byContradiction q84)
                                                    have q92 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q7 q61 _ q37 (@Tropic.Mag.leftMark q7 q61 _ q60 (@Tropic.Mag.rootMark q7 q61)))
                                                    have q93 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q43 19 _ 63 rfl rfl) q92
                                                    have q96 := @Iff.mp _ (¬Tropic.Cmp q7 q60 q34 q16) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                    have q97 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q43 11 q34 63 rfl rfl) _ _ (@Tropic.spot_intro q7 q43 19 _ 63 rfl rfl) (Tropic.Step.cost_lb q7 q34)
                                                      (Tropic.Step.cmp_z _ _ _ _ q96) (Tropic.Mag.twoMark q7 q61)
                                                    have q103 := Tropic.Lin.ofZero _ _ true q16 _ (@Tropic.Lin.rzPlus q7 q43 _ (@Tropic.Lin.rscale q7 q43 q28 _ (Tropic.spot_intro q7 q43 7 q28 63 rfl rfl) q16 _
                                                      (Tropic.spot_intro q7 q43 13 q16 63 rfl rfl) 2 1 q51) _ (@Tropic.Lin.rzPlus q7 q43 _ (@Tropic.Lin.rzTimes q7 q43 _ q44 2) _ (@Tropic.Lin.rzTimes q7 q43 _ q45 2)))
                                                    have q106 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 8))) (@Tropic.Lin.ofGood q7 q43 _ q16 _ _ _ q48 q49) 2
                                                    have q109 := fun (q102 : ¬Tropic.Cmp q7 q8 q16 q11) => have q104 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q43 9 q11 63 rfl rfl) q102 :);
                                                      have q105 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 9))) q104 2 :); have q107 := (Tropic.Lin.plus _ _ _ _ _ q103 _
                                                      (Tropic.Lin.plus _ _ _ _ _ q105 _ q106) :); (Tropic.Lin.finish q7 q43 true q16 true (Tropic.Pack.spot (Nat.pow 63 13)) (Tropic.spot_intro q7 q43 13 q16 63 rfl rfl) (Tropic.Pack.plus
                                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 7)) 2) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                     (Tropic.Pack.spot (Nat.pow 63 13)) 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                     (Nat.pow 63 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 7)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus
                                                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 8)) (Tropic.Pack.spot (Nat.pow 63 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                     (Nat.pow 63 6)))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 9))) 2) (Tropic.Pack.times
                                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 8))) 2))) q107 0 (@Tropic.checked q7 q43 _ 63 rfl rfl) (Tropic.Step.pos_one q7) :)
                                                    have q110 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q43 13 q16 63 rfl rfl) _ _ (Tropic.spot_intro q7 q43 9 q11 63 rfl rfl) (Classical.byContradiction q109) q19
                                                      (Tropic.Mag.twoMark q7 q61)
                                                    have q113 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q7 q43 _ (@Tropic.Lin.radd q7 q43 q38 _ (@Tropic.spot_intro q7 q43 24 q38 63 rfl rfl) q34 _
                                                      (Tropic.spot_intro q7 q43 11 q34 63 rfl rfl) _ _ (@Tropic.spot_intro q7 q43 25 _ 63 rfl rfl) (@Tropic.Op.subRow q7 _ q34))) 2
                                                    have q114 := Tropic.Lin.rzPlus _ _ _ q113 _ (@Tropic.Lin.rzTimes q7 q43 _ (@Tropic.Lin.radd q7 q43 q35 _ (@Tropic.spot_intro q7 q43 10 q35 63 rfl rfl) q34 _
                                                      (Tropic.spot_intro q7 q43 11 q34 63 rfl rfl) _ _ (@Tropic.spot_intro q7 q43 12 _ 63 rfl rfl) (@Tropic.Op.subRow q7 _ q34)) 2)
                                                    have q115 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q7 q43 _ _ (@Tropic.spot_intro q7 q43 30 _ 63 rfl rfl) q36 _ (Tropic.spot_intro q7 q43 16 q36 63 rfl rfl) 1 1
                                                      (@Tropic.Op.scaleMul q7 q16 q36 _ 1 1 (@Tropic.Op.divRow q7 q16 q23) (Tropic.Op.oneRow q7)))
                                                    have q116 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q115 2) _ (@Tropic.Lin.rzTimes q7 q43 _ (@Tropic.Lin.radd q7 q43 _ _ (@Tropic.spot_intro q7 q43 12 _ 63 rfl rfl) _ _
                                                      (@Tropic.spot_intro q7 q43 30 _ 63 rfl rfl) _ _ (@Tropic.spot_intro q7 q43 31 _ 63 rfl rfl) rfl) 2)
                                                    have q117 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q43 _ (@Tropic.Lin.rscale q7 q43 q33 _ (Tropic.spot_intro q7 q43 18 q33 63 rfl rfl) _ _
                                                      (@Tropic.spot_intro q7 q43 31 _ 63 rfl rfl) 1 2 (@Tropic.Op.scaleMul q7 _ _ q33 1 2 rfl (Tropic.Op.castRow q7 2)))) _ (@Tropic.Lin.rzTimes q7 q43 _ (@Tropic.Lin.radd q7 q43 q39 _
                                                      (@Tropic.spot_intro q7 q43 26 q39 63 rfl rfl) _ _ (@Tropic.spot_intro q7 q43 27 _ 63 rfl rfl) _ _ (@Tropic.spot_intro q7 q43 25 _ 63 rfl rfl) (@Tropic.Op.subRow q7 _ _)) 4)
                                                    have q118 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q7 q43 _ (@Tropic.Lin.radd q7 q43 q40 _ (Tropic.spot_intro q7 q43 29 q40 63 rfl rfl) _ _
                                                      (@Tropic.spot_intro q7 q43 28 _ 63 rfl rfl) _ _ (@Tropic.spot_intro q7 q43 25 _ 63 rfl rfl) (@Tropic.Op.subRow q7 _ _))) 2
                                                    have q119 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q7 q43 _ (@Tropic.Lin.rscale q7 q43 _ _ (@Tropic.spot_intro q7 q43 28 _ 63 rfl rfl) _ _
                                                      (@Tropic.spot_intro q7 q43 27 _ 63 rfl rfl) 1 2 (@Tropic.Op.scaleMul q7 _ _ _ 1 2 rfl (Tropic.Op.castRow q7 2))) 2) _ q118
                                                    have q120 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q114 _ q116) _ (Tropic.Lin.rzPlus _ _ _ q117 _ q119)
                                                    have q123 := @Iff.mp _ (¬Tropic.Cmp q7 q18 (hnatCast q14.T) q16) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q14))
                                                    have q125 := fun (q122 : (Tropic.Good q7 false false (hnatCast q14.T ^ 4) :)) => have q124 := (@Iff.mp (Tropic.Good q7 false false (hnatCast q14.T ^ 4) :) (Tropic.Good q7 false false
                                                      (hnatCast q14.T)) (@Tropic.Step.pow_zero_link q7 _ _ 3 rfl) q122 :); (Tropic.Step.cmp_z _ _ _ _ q123 q124 :)
                                                    have q126 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q43 33 q23 63 rfl rfl) _ _ (Tropic.spot_intro q7 q43 16 q36 63 rfl rfl) rfl (@Tropic.Step.cmp_z q7 q18 q23 _ q66)
                                                    let q127 := Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q18 q60) q22) (Scale.v q14.r)) q41
                                                    have q128 := Tropic.Mag.ofUnit _ _ q127 _ (Tropic.Mag.negUnit _ _ _ q126)
                                                    have q132 := Tropic.Mag.ofUnit _ _ q127 _ (@Tropic.Mag.negUnit q7 q43 _ (@Tropic.Mag.ofPow q7 q43 _ _ (@Tropic.spot_intro q7 q43 34 _ 63 rfl rfl) _ _
                                                      (@Tropic.spot_intro q7 q43 32 _ 63 rfl rfl) 4 rfl (@Tropic.Step.cmp_z q7 q18 _ q16 q123)))
                                                    have q133 := Tropic.Mag.plus _ _ _ _ q132 _ (@Tropic.Mag.times q7 q43 q127 _ (@Tropic.Mag.strong q7 q43 q127 q18 q16 _ (Tropic.spot_intro q7 q43 13 q16 63 rfl rfl) _ _
                                                      (@Tropic.spot_intro q7 q43 34 _ 63 rfl rfl) q123 q19) 4)
                                                    have q135 := Tropic.Lin.ofGood _ _ true q30 false _ _ (Tropic.spot_intro q7 q43 39 q10 63 rfl rfl) (NF.diff_nonneg q9 p)
                                                    have q141 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q43 _ (@Tropic.Lin.radd q7 q43 q10 _ (Tropic.spot_intro q7 q43 39 q10 63 rfl rfl) q11 _
                                                      (Tropic.spot_intro q7 q43 9 q11 63 rfl rfl) q12 _ (Tropic.spot_intro q7 q43 1 q12 63 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q7 q43 _ (@Tropic.Lin.radd q7 q43 q30 _
                                                      (Tropic.spot_intro q7 q43 2 q30 63 rfl rfl) q13 _ (Tropic.spot_intro q7 q43 0 q13 63 rfl rfl) q10 _ (Tropic.spot_intro q7 q43 39 q10 63 rfl rfl) (@Tropic.Op.subRow q7 q10 q13)))
                                                    have q143 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q43 13 q16 63 rfl rfl)
                                                    have q144 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q143) 5
                                                    have q147 := Tropic.Mag.ofUnit _ _ q18 _ (@Tropic.Mag.negUnit q7 q43 _ (@Tropic.Mag.ofPow q7 q43 _ _ (@Tropic.spot_intro q7 q43 34 _ 63 rfl rfl) _ _
                                                      (@Tropic.spot_intro q7 q43 32 _ 63 rfl rfl) 4 rfl (@Tropic.Step.cmp_z q7 q18 _ q16 q123)))
                                                    have q148 := Tropic.Mag.plus _ _ _ _ q147 _ (@Tropic.Mag.times q7 q43 q18 _ (@Tropic.Mag.strong q7 q43 q18 q18 q16 _ (Tropic.spot_intro q7 q43 13 q16 63 rfl rfl) _ _
                                                      (@Tropic.spot_intro q7 q43 34 _ 63 rfl rfl) q123 q19) 4)
                                                    have q162 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q7 q127 _ _ (@Tropic.Mag.leftMark q7 q127 _ q41 (@Tropic.Mag.rootMark q7 q127)))
                                                    have q169 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q7 q127 _ _ (@Tropic.Mag.leftMark q7 q127 _ q41 (@Tropic.Mag.rootMark q7 q127)))
                                                    have q170 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q43 23 _ 63 rfl rfl) q169
                                                    have q171 := @Iff.mp _ (¬Tropic.Cmp q7 q37 q22 q16) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                    have q172 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q43 22 q22 63 rfl rfl) _ _ (@Tropic.spot_intro q7 q43 23 _ 63 rfl rfl) (Tropic.Step.cost_lb q7 q22)
                                                      (Tropic.Step.cmp_z _ _ _ _ q171) (Tropic.Mag.twoMark q7 q127)
                                                    have q173 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q127 _ q143) _ (Tropic.Mag.plus _ _ _ _ q170 _ q172)
                                                    have q174 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q43 13 q16 63 rfl rfl) _ _ (Tropic.spot_intro q7 q43 22 q22 63 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                      (@Params.gaps_d q2))) q19 _ q173 (@Tropic.checked q7 q43 _ 63 rfl rfl)
                                                    have q175 := @Iff.mp _ (¬Tropic.Cmp q7 q60 q14.bar q16) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q14)))
                                                    have q176 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q7 q43 35 _ 63 rfl rfl) _ _ (Tropic.spot_intro q7 q43 13 q16 63 rfl rfl) (@And.right _ _ (@Settings.on_r q14))
                                                      (Tropic.Step.cmp_z _ _ _ _ q175) (@Tropic.Mag.rightMark q7 q127 _ _ (@Tropic.Mag.leftMark q7 q127 _ q41 (@Tropic.Mag.rootMark q7 q127)))
                                                    have q177 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q43 13 q16 63 rfl rfl) _ _ (@Tropic.spot_intro q7 q43 35 _ 63 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                      (@Params.gaps_d q2))) q19 _ q176 (@Tropic.checked q7 q43 _ 63 rfl rfl)
                                                    have q179 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q43 37 _ 63 rfl rfl) (@Tropic.Mag.rightMark q7 q127 _ q41 (@Tropic.Mag.rootMark q7 q127))
                                                    have q180 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q14.r) q41 q16) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q14))
                                                    have q181 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q43 36 q41 63 rfl rfl) _ _ (@Tropic.spot_intro q7 q43 37 _ 63 rfl rfl) (Tropic.Step.cost_lb q7 q41)
                                                      (Tropic.Step.cmp_z _ _ _ _ q180) (Tropic.Mag.twoMark q7 q127)
                                                    have q182 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q127 _ q143) _ (Tropic.Mag.plus _ _ _ _ q179 _ q181)
                                                    have q183 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q43 13 q16 63 rfl rfl) _ _ (Tropic.spot_intro q7 q43 36 q41 63 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                      (@Settings.on_h q14))) q19 _ q182 (@Tropic.checked q7 q43 _ 63 rfl rfl)
                                                    have q184 := @Iff.mp _ (¬Tropic.Cmp q7 q41 q15 q16) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.on_G q14)))
                                                    have q185 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q43 38 q15 63 rfl rfl) _ _ (Tropic.spot_intro q7 q43 13 q16 63 rfl rfl) (@And.right _ _ (@And.right _ _
                                                      (@Settings.on_G q14))) (Tropic.Step.cmp_z _ _ _ _ q17) (Tropic.Mag.leftMark _ _ _ _ q162)
                                                    have q186 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q43 13 q16 63 rfl rfl) _ _ (Tropic.spot_intro q7 q43 38 q15 63 rfl rfl) q184 q19 _ q185
                                                      (@Tropic.checked q7 q43 _ 63 rfl rfl)
                                                    have q202 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q43 13 q16 63 rfl rfl) _ _ (Tropic.spot_intro q7 q43 9 q11 63 rfl rfl) (Classical.byContradiction q109) q19
                                                      (Tropic.Mag.twoMark q7 q127)
                                                    have q223 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q43 _ q60 q11 _ (Tropic.spot_intro q7 q43 9 q11 63 rfl rfl) q16 _ (Tropic.spot_intro q7 q43 13 q16 63 rfl rfl)
                                                      (@Tropic.Op.impApp _ _ (@Settings.on_p q14 p) hp) (Tropic.Step.cmp_link _ q8 _ _ q54 q57) (@Tropic.Mag.rightMark q7 _ q22 q60 (@Tropic.Mag.rootMark q7 _))) _
                                                      (@Tropic.Mag.weak q7 q43 _ q8 q28 _ (Tropic.spot_intro q7 q43 7 q28 63 rfl rfl) q11 _ (Tropic.spot_intro q7 q43 9 q11 63 rfl rfl) q54 q57 (@Tropic.Mag.twoMark q7 _))
                                                    have q225 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q7 q43 _ (@Tropic.Lin.radd q7 q43 q35 _ (@Tropic.spot_intro q7 q43 10 q35 63 rfl rfl) q34 _
                                                      (Tropic.spot_intro q7 q43 11 q34 63 rfl rfl) _ _ (@Tropic.spot_intro q7 q43 12 _ 63 rfl rfl) (@Tropic.Op.subRow q7 _ q34)) 2) _ q116
                                                    have q226 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q7 q43 _ (@Tropic.Lin.radd q7 q43 q42 _ (@Tropic.spot_intro q7 q43 40 q42 63 rfl rfl) q16 _
                                                      (Tropic.spot_intro q7 q43 13 q16 63 rfl rfl) q34 _ (Tropic.spot_intro q7 q43 11 q34 63 rfl rfl) (@Tropic.Op.subRow q7 q34 q16)) 2) _ (@Tropic.Lin.rzTimes q7 q43 _
                                                      (@Tropic.Lin.rscale q7 q43 q28 _ (Tropic.spot_intro q7 q43 7 q28 63 rfl rfl) q16 _ (Tropic.spot_intro q7 q43 13 q16 63 rfl rfl) 2 1 q51) 2)
                                                    have q227 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q43 _ (@Tropic.Lin.rscale q7 q43 q33 _ (Tropic.spot_intro q7 q43 18 q33 63 rfl rfl) _ _
                                                      (@Tropic.spot_intro q7 q43 31 _ 63 rfl rfl) 1 2 (@Tropic.Op.scaleMul q7 _ _ q33 1 2 rfl (Tropic.Op.castRow q7 2)))) _ q226
                                                    have q228 := Tropic.Lin.ofZero _ _ false q33 _ (Tropic.Lin.rzPlus _ _ _ q225 _ q227)
                                                    have q230 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q7 (Tropic.Mag.join q7 q22 q34) q37) _ q143
                                                    have q233 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q43 19 _ 63 rfl rfl) (@Tropic.Mag.rightMark q7 _ q22 q34 (@Tropic.Mag.leftMark q7 _ _ q37 (@Tropic.Mag.rootMark q7 _)))
                                                    have q237 := Tropic.spot_intro q7 q43 12 (Slot.t s) 63 rfl rfl
                                                    have q239 := Tropic.Op.ltNot q7 (Tropic.Step.zero q7) (Slot.t s)
                                                    have q241 := fun (q238 : ¬Tropic.Good q7 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q7 true true (Slot.t s)) q239 (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q238)
                                                    have q242 := Tropic.Lin.ofGood _ _ _ q35 _ _ _ q237 (Classical.byContradiction q241)
                                                    have q251 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q22 q34) q37)
                                                    have q257 := @Iff.mp _ (¬Tropic.Cmp q7 q34 q37 q16) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                    have q258 := @Iff.mp _ (¬Tropic.Cmp q7 q60 q37 q16) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                    have q259 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q43 20 q37 63 rfl rfl) _ _ (@Tropic.spot_intro q7 q43 21 _ 63 rfl rfl) (Tropic.Step.cost_lb q7 q37)
                                                      (Tropic.Step.cmp_z _ _ _ _ q258) q251
                                                    have q260 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q43 _ q37 _ (@Tropic.spot_intro q7 q43 21 _ 63 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ q37 (@Tropic.Mag.rootMark q7 _))) _ q259
                                                    have q261 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q43 13 q16 63 rfl rfl) _ _ (Tropic.spot_intro q7 q43 20 q37 63 rfl rfl) q257 q19 _ (Tropic.Mag.plus _ _ _ _ q230 _ q260)
                                                      (@Tropic.checked q7 q43 _ 63 rfl rfl)
                                                    have q262 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q43 23 _ 63 rfl rfl) (@Tropic.Mag.leftMark q7 _ q22 q34 (@Tropic.Mag.leftMark q7 _ _ q37 (@Tropic.Mag.rootMark q7 _)))
                                                    have q263 := Tropic.Mag.plus _ _ _ _ q262 _ (@Tropic.Mag.weak q7 q43 _ q8 q22 _ (Tropic.spot_intro q7 q43 22 q22 63 rfl rfl) _ _ (@Tropic.spot_intro q7 q43 23 _ 63 rfl rfl)
                                                      (Tropic.Step.cost_lb q7 q22) (Tropic.Step.cmp_z _ _ _ _ q171) q251)
                                                    have q264 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q43 13 q16 63 rfl rfl) _ _ (Tropic.spot_intro q7 q43 22 q22 63 rfl rfl) q171 q19 _ (Tropic.Mag.plus _ _ _ _ q230 _ q263)
                                                      (@Tropic.checked q7 q43 _ 63 rfl rfl)
                                                    have q271 := Tropic.Lin.ofZero _ _ true q42 _ (@Tropic.Lin.rzNeg q7 q43 _ (@Tropic.Lin.radd q7 q43 q42 _ (Tropic.spot_intro q7 q43 40 q42 63 rfl rfl) q16 _
                                                      (Tropic.spot_intro q7 q43 13 q16 63 rfl rfl) q34 _ (Tropic.spot_intro q7 q43 11 q34 63 rfl rfl) (@Tropic.Op.subRow q7 q34 q16)))
                                                    have q274 := fun (q272 : ¬Tropic.Good q7 true false q16) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q272)
                                                    have q275 := Tropic.Lin.ofGood _ _ _ q42 _ _ _ (Tropic.spot_intro q7 q43 13 q16 63 rfl rfl) (Classical.byContradiction q274)
                                                    have q280 := fun (q278 : Tropic.Good q7 true true q42) => @Iff.mp (1 < q34) _ (Tropic.Op.ltNot q7 q16 q34) (@And.left _ _ (@Params.gaps_slotCap q2)) (@Iff.mpr _ _
                                                      (@Tropic.Op.leSub q7 q34 q16) q278)
                                                    have q282 := fun (q270 : ¬Tropic.Promo q7 true q42 q34) => have q276 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q43 11 q34 63 rfl rfl) q270 :);
                                                      have q277 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 13)) q275 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 11))) q276 :);
                                                      (Tropic.Lin.finish q7 q43 true q42 true (Tropic.Pack.spot (Nat.pow 63 40)) (Tropic.spot_intro q7 q43 40 q42 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 40)) (Tropic.Pack.spot (Nat.pow 63 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 11))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                         (Nat.pow 63 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 11))))) (Tropic.Lin.plus _ _ _ _ _ q271 _ q277) 0 (@Tropic.checked q7 q43 _ 63 rfl rfl) q280 :)
                                                    have q283 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q282)
                                                    have q287 := fun (q284 : Tropic.Good q7 false false q42) => have q285 := (@Iff.mpr _ (Tropic.Good q7 true true q42) (Tropic.Op.leSub q7 q34 q16) (Tropic.Step.of_zero _ _ true q284) :);
                                                      (@Iff.mp (1 < q34) _ (Tropic.Op.ltNot q7 q16 q34) (And.left (Params.gaps_slotCap q2)) q285 :)
                                                    have q288 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q43 40 q42 63 rfl rfl) _ _ (Tropic.spot_intro q7 q43 11 q34 63 rfl rfl) q283 q287 q251
                                                    have q303 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 q22 q60)
                                                    have q309 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q43 _ q22 _ (@Tropic.spot_intro q7 q43 23 _ 63 rfl rfl) (@Tropic.Mag.leftMark q7 _ q22 q60 (@Tropic.Mag.rootMark q7 _))) _
                                                      (@Tropic.Mag.weak q7 q43 _ q8 q22 _ (Tropic.spot_intro q7 q43 22 q22 63 rfl rfl) _ _ (@Tropic.spot_intro q7 q43 23 _ 63 rfl rfl) (Tropic.Step.cost_lb q7 q22)
                                                      (Tropic.Step.cmp_z _ _ _ _ q171) q303)
                                                    have q310 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q43 _ _ q143) _ q309
                                                    have q311 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q43 13 q16 63 rfl rfl) _ _ (Tropic.spot_intro q7 q43 22 q22 63 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                      (@Params.gaps_d q2))) q19 _ q310 (@Tropic.checked q7 q43 _ 63 rfl rfl)
                                                    have q321 := Tropic.spot_intro q7 q43 25 (HB.b (Slot.I s)) 63 rfl rfl
                                                    have q322 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q43 24 q38 63 rfl rfl) _ _ (Tropic.spot_intro q7 q43 11 q34 63 rfl rfl) _ _ q321 (Tropic.Op.subRow q7 (HB.b (Slot.I s)) q34)
                                                    have q323 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q7 q43 _ (@Tropic.Lin.radd q7 q43 q39 _ (@Tropic.spot_intro q7 q43 26 q39 63 rfl rfl) _ _
                                                      (@Tropic.spot_intro q7 q43 27 _ 63 rfl rfl) _ _ q321 (@Tropic.Op.subRow q7 _ _))) 2
                                                    have q324 := Tropic.spot_intro q7 q43 28 (2 * Slot.a s) 63 rfl rfl
                                                    have q325 := Tropic.Op.subRow q7 (HB.b (Slot.I s)) (2 * Slot.a s)
                                                    have q326 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q43 29 q40 63 rfl rfl) _ _ q324 _ _ q321 q325
                                                    have q327 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q43 _ (@Tropic.Lin.rscale q7 q43 _ _ (@Tropic.spot_intro q7 q43 28 _ 63 rfl rfl) _ _
                                                      (@Tropic.spot_intro q7 q43 27 _ 63 rfl rfl) 1 2 (@Tropic.Op.scaleMul q7 _ _ _ 1 2 rfl (Tropic.Op.castRow q7 2)))) _ q326
                                                    have q328 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q322 _ q323) _ q327
                                                    have q332 := Tropic.Op.ltNot q7 (HB.a (Slot.I s)) (HB.b (Slot.I s))
                                                    have q334 := fun (q331 : ¬Tropic.Good q7 true false q39) => Iff.mp q332 (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 _ _) (@Tropic.Step.sign_cover q7 q39 q331))
                                                    have q335 := Tropic.Lin.ofGood _ _ _ q38 _ _ _ (Tropic.spot_intro q7 q43 26 q39 63 rfl rfl) (Classical.byContradiction q334)
                                                    have q336 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 26)) q335 2
                                                    have q337 := Tropic.Op.leSub q7 (HB.b (Slot.I s)) (2 * Slot.a s)
                                                    have q338 := @Iff.mp _ (Tropic.Good q7 true true q40) q337 (Params.b_le s)
                                                    have q339 := Tropic.Lin.ofGood _ _ _ q38 _ _ _ (Tropic.spot_intro q7 q43 29 q40 63 rfl rfl) q338
                                                    have q340 := Tropic.Lin.plus _ _ _ _ _ q336 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 29))) q339
                                                    have q350 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q43 21 _ 63 rfl rfl) (@Tropic.Mag.rightMark q7 q61 _ q37 (@Tropic.Mag.leftMark q7 q61 _ q60 (@Tropic.Mag.rootMark q7 q61)))
                                                    have q351 := Tropic.Mag.plus _ _ _ _ q350 _ (@Tropic.Mag.weak q7 q43 q61 q8 q37 _ (Tropic.spot_intro q7 q43 20 q37 63 rfl rfl) _ _ (@Tropic.spot_intro q7 q43 21 _ 63 rfl rfl)
                                                      (Tropic.Step.cost_lb q7 q37) (Tropic.Step.cmp_z _ _ _ _ q258) (Tropic.Mag.twoMark q7 q61))
                                                    have q352 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q61 _ q143) _ q351
                                                    have q353 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q43 13 q16 63 rfl rfl) _ _ (Tropic.spot_intro q7 q43 20 q37 63 rfl rfl) q257 q19 _ q352
                                                      (@Tropic.checked q7 q43 _ 63 rfl rfl)
                                                    have q354 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q7 q61 _ q37 (@Tropic.Mag.leftMark q7 q61 _ q60 (@Tropic.Mag.rootMark q7 q61)))
                                                    have q355 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q43 23 _ 63 rfl rfl) q354
                                                    have q356 := Tropic.Mag.plus _ _ _ _ q355 _ (@Tropic.Mag.weak q7 q43 q61 q8 q22 _ (Tropic.spot_intro q7 q43 22 q22 63 rfl rfl) _ _ (@Tropic.spot_intro q7 q43 23 _ 63 rfl rfl)
                                                      (Tropic.Step.cost_lb q7 q22) (Tropic.Step.cmp_z _ _ _ _ q171) (Tropic.Mag.twoMark q7 q61))
                                                    have q357 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q61 _ q143) _ q356
                                                    have q358 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q43 13 q16 63 rfl rfl) _ _ (Tropic.spot_intro q7 q43 22 q22 63 rfl rfl) q171 q19 _ q357
                                                      (@Tropic.checked q7 q43 _ 63 rfl rfl)
                                                    have q360 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q43 13 q16 63 rfl rfl) _ _ (Tropic.spot_intro q7 q43 22 q22 63 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                      (@Params.gaps_d q2))) q19 _ q357 (@Tropic.checked q7 q43 _ 63 rfl rfl)
                                                    have q410 := @Iff.mp _ (Tropic.Good q7 true true q38) (Tropic.Op.leSub q7 (HB.b (Slot.I s)) q34) (@And.left _ _ hs)
                                                    have q411 := Tropic.Lin.ofGood _ _ _ q39 _ _ _ (Tropic.spot_intro q7 q43 24 q38 63 rfl rfl) q410
                                                    have q412 := Tropic.Lin.ofGood _ _ _ q39 _ _ _ (Tropic.spot_intro q7 q43 29 q40 63 rfl rfl) q338
                                                    have q413 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 24))) q411 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 29))) q412
                                                    have q418 := fun (q416 : Tropic.Good q7 true true q39) => Iff.mp q332 (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 _ _) q416)
                                                    have q420 := fun (q409 : ¬Tropic.Cmp q7 q8 q39 q34) => have q414 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q43 11 q34 63 rfl rfl) q409 :);
                                                      have q415 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q43 _ q39 _ q328) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 11))) q414 :);
                                                      (Tropic.Lin.finish q7 q43 true q39 true (Tropic.Pack.spot (Nat.pow 63 26)) (Tropic.spot_intro q7 q43 26 q39 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 24)) (Tropic.Pack.spot (Nat.pow 63 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 25))))
                                                         (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 26)) (Tropic.Pack.spot (Nat.pow 63 27))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 63 25))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 28)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                         (Tropic.Pack.spot (Nat.pow 63 27)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 29)) (Tropic.Pack.spot (Nat.pow 63 28))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 63 25)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 24))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 63 29))))) (Tropic.Lin.plus _ _ _ _ _ q415 _ q413) 1 (@Tropic.checked q7 q43 _ 63 rfl rfl) q418 :)
                                                    have q422 := Tropic.Op.leSub q7 (HB.b (Slot.I s)) (HB.a (Slot.I s))
                                                    have q424 := fun (q421 : Tropic.Good q7 false false q39) => have q423 := (@Iff.mpr _ (Tropic.Good q7 true true q39) q422 (Tropic.Step.of_zero _ _ true q421) :);
                                                      (Iff.mp q332 (HB.lt (Slot.I s)) q423 :)
                                                    have q425 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q43 26 q39 63 rfl rfl) _ _ (Tropic.spot_intro q7 q43 11 q34 63 rfl rfl) (Classical.byContradiction q420) q424
                                                      (Tropic.Mag.twoMark q7 q61)
                                                    have q441 := Tropic.Lin.ofGood _ _ _ q40 _ _ _ (Tropic.spot_intro q7 q43 24 q38 63 rfl rfl) q410
                                                    have q442 := Tropic.Lin.ofGood _ _ _ q40 _ _ _ (Tropic.spot_intro q7 q43 26 q39 63 rfl rfl) (Classical.byContradiction q334)
                                                    have q443 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 26)) q442 2
                                                    have q444 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 24))) q441 _ q443
                                                    have q456 := Tropic.spot_intro q7 q43 14 (q21 / q23) 63 rfl rfl
                                                    have q457 := Tropic.checked q7 q43 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 13)))) (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 13)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 15)) (Tropic.Pack.spot
                                                      (Nat.pow 63 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 14)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 15)) (Tropic.Pack.spot
                                                      (Nat.pow 63 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 17))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 17))
                                                      (Tropic.Pack.spot (Nat.pow 63 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 18))
                                                      (Tropic.Pack.spot (Nat.pow 63 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 4)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 19)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 13))
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 13)))))) (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 0))
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 29)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 18))))
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 29))))))))) 63 rfl rfl
                                                    have q471 := Tropic.checked q7 q43 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                      (Nat.pow 63 39)) (Tropic.Pack.spot (Nat.pow 63 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 1))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                      (Nat.pow 63 2)) (Tropic.Pack.spot (Nat.pow 63 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 39)))))) (Tropic.Pack.spot (Nat.pow 63 9))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                      (Nat.pow 63 0)) (Tropic.Pack.spot (Nat.pow 63 2)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 1)) 1))) 63 rfl rfl
                                                    have q482 := fun (q1 : ¬Scale.Mod q3 (Params.load q2 q4)) => have q25 := (fun (q20 : Tropic.Good q7 false false q21) => Tropic.Step.cmp_z q7 q22 (q21 / q23) q16 q1
                                                      (@Tropic.Step.prod_left q7 q21 _ _ (@Tropic.Op.divRow q7 q21 _) q20) :); have q58 := (Tropic.Step.prod_nz q7 q21 q11 q31 rfl q25 (Tropic.Step.cmp_link _ q8 _ _ q54 q57) :);
                                                      have q59 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q43 15 q21 63 rfl rfl) _ _ (Tropic.spot_intro q7 q43 9 q11 63 rfl rfl) _ _ (Tropic.spot_intro q7 q43 17 q31 63 rfl rfl)
                                                      (@Eq.refl (NSA.Obj.El (fixed ℝ)) q31) q58 :); have q62 := (Tropic.Mag.ofUnit _ _ q61 _ (Tropic.Mag.negUnit _ _ _ q59) :); have q63 := (Tropic.Mag.ofUnit _ _ q61 _
                                                      (@Tropic.Mag.ofMul q7 q43 q21 _ (Tropic.spot_intro q7 q43 15 q21 63 rfl rfl) q36 _ (@Tropic.spot_intro q7 q43 16 q36 63 rfl rfl) _ _ (@Tropic.spot_intro q7 q43 14 _ 63 rfl rfl)
                                                      (@Tropic.Op.divRow q7 q21 q23) (@Tropic.Step.cmp_z q7 q22 _ q16 q1)) :); have q64 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _
                                                      (@Tropic.spot_intro q7 _ 13 q16 63 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q63 _ q62) :); have q69 := (Tropic.Step.prod_nz _ q31 _ q32 (Tropic.Op.divRow q7 q31 q23) q58 q68 :);
                                                      have q70 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q43 17 q31 63 rfl rfl) _ _ (Tropic.spot_intro q7 q43 16 q36 63 rfl rfl) _ _ (Tropic.spot_intro q7 q43 5 q32 63 rfl rfl)
                                                      (Tropic.Op.divRow q7 q31 q23) q69 :); have q71 := (Tropic.Mag.ofUnit _ _ q61 _ (Tropic.Mag.negUnit _ _ _ q70) :); have q87 := (fun (q77 : Tropic.Good q7 true true q32) =>
                                                      Tropic.Step.prod_nz _ q31 _ _ (Tropic.Op.divRow q7 q31 q23) q58 q68 (Tropic.Step.sign_zero _ _ q85 q77) :); have q89 := (fun (q72 : ¬Tropic.Promo q7 true q32 (q33 * q12)) =>
                                                      have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 4))) (@Tropic.Lin.ofNotPromo q7 q43 q32 _ _ _ (@Tropic.spot_intro q7 q43 4 _ 63 rfl rfl) q72)
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 3))) (Tropic.Lin.ofGood _ _ _ q32 _ _ _ q73 q74) :); have q76 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q43 _ q32 _
                                                      (@Tropic.Lin.radd q7 q43 _ _ (@Tropic.spot_intro q7 q43 3 _ 63 rfl rfl) _ _ (@Tropic.spot_intro q7 q43 4 _ 63 rfl rfl) q32 _ (Tropic.spot_intro q7 q43 5 q32 63 rfl rfl)
                                                      (@Tropic.Op.subRow q7 q32 _))) _ q75 :); (Tropic.Lin.finish q7 q43 true q32 true (Tropic.Pack.spot (Nat.pow 63 5)) (Tropic.spot_intro q7 q43 5 q32 63 rfl rfl) (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 3)) (Tropic.Pack.spot (Nat.pow 63 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 5)))) (Tropic.Pack.plus
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 3))))) q76 0 (@Tropic.checked q7 q43 _ 63 rfl rfl) q87 :) :);
                                                      have q90 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q89) :); have q91 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q43 18 q33 63 rfl rfl) _ _
                                                      (Tropic.spot_intro q7 q43 1 q12 63 rfl rfl) _ _ (@Tropic.spot_intro q7 q43 4 _ 63 rfl rfl) rfl (Tropic.Step.cmp_link _ q8 _ _ q90 q69) :); have q94 := (Tropic.Mag.plus _ _ _ _
                                                      (Tropic.Mag.ofUnit _ _ q61 _ q91) _ q93 :); have q95 := (Tropic.Mag.plus _ _ _ _ q64 _ (Tropic.Mag.plus _ _ _ _ q71 _ q94) :); have q100 := (fun (q98 : Tropic.Good q7 false false q12) =>
                                                      Tropic.Step.cmp_link _ q8 _ _ q90 q69 (@Tropic.Step.prod_right q7 q33 q12 _ rfl q98) :); have q129 := (Tropic.Mag.plus _ _ _ _ q128 _ (@Tropic.Mag.ofUnit q7 q43 q127 _
                                                      (@Tropic.Mag.ofMul q7 q43 q21 _ (Tropic.spot_intro q7 q43 15 q21 63 rfl rfl) q36 _ (Tropic.spot_intro q7 q43 16 q36 63 rfl rfl) _ _ (@Tropic.spot_intro q7 q43 14 _ 63 rfl rfl)
                                                      (@Tropic.Op.divRow q7 q21 q23) (@Tropic.Step.cmp_z q7 q22 _ q16 q1))) :); have q130 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q43 _ _ (@Tropic.Mag.ofUnit q7 q43 _ _
                                                      (@Tropic.Mag.ofOne q7 q43 _ (Tropic.spot_intro q7 q43 13 q16 63 rfl rfl))) 5) _ q129 :); have q131 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q43 q127 _
                                                      (@Tropic.Mag.strong q7 q43 q127 q22 q16 _ (Tropic.spot_intro q7 q43 13 q16 63 rfl rfl) _ _ (@Tropic.spot_intro q7 q43 14 _ 63 rfl rfl) q1 q19) _ (@Tropic.Mag.ofUnit q7 q43 q127 _
                                                      (Tropic.Mag.negUnit _ _ _ q59))) _ (@Tropic.Mag.plus q7 q43 q127 _ (@Tropic.Mag.ofUnit q7 q43 q127 _ (Tropic.Mag.negUnit _ _ _ q70)) _ (@Tropic.Mag.ofUnit q7 q43 q127 _ q91)) :);
                                                      have q145 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q43 q18 _ (Tropic.Mag.negUnit _ _ _ q126)) _ (@Tropic.Mag.ofUnit q7 q43 q18 _ (@Tropic.Mag.ofMul q7 q43 q21 _
                                                      (Tropic.spot_intro q7 q43 15 q21 63 rfl rfl) q36 _ (Tropic.spot_intro q7 q43 16 q36 63 rfl rfl) _ _ (@Tropic.spot_intro q7 q43 14 _ 63 rfl rfl) (@Tropic.Op.divRow q7 q21 q23)
                                                      (@Tropic.Step.cmp_z q7 q22 _ q16 q1))) :); have q146 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q144 _ q145) _ (@Tropic.Mag.plus q7 q43 q18 _
                                                      (@Tropic.Mag.strong q7 q43 q18 q22 q16 _ (Tropic.spot_intro q7 q43 13 q16 63 rfl rfl) _ _ (@Tropic.spot_intro q7 q43 14 _ 63 rfl rfl) q1 q19) _ (@Tropic.Mag.plus q7 q43 q18 _
                                                      (@Tropic.Mag.ofUnit q7 q43 q18 _ (Tropic.Mag.negUnit _ _ _ q59)) _ (@Tropic.Mag.ofUnit q7 q43 q18 _ (Tropic.Mag.negUnit _ _ _ q70)))) :); have q149 := (Tropic.Mag.plus _ _ _ _
                                                      (@Tropic.Mag.ofUnit q7 q43 q18 _ q91) _ q148 :); have q152 := (fun (q150 : Tropic.Good q7 false false q33) => Tropic.Step.cmp_link _ q8 _ _ q90 q69
                                                      (@Tropic.Step.prod_left q7 q33 q12 _ rfl q150) :); have q209 := (fun (q121 : Tropic.Cmp q7 q8 q33 q36) => have q153 := (Tropic.Mag.weak _ _ _ _ _ _
                                                      (Tropic.spot_intro q7 q43 18 q33 63 rfl rfl) _ _ (Tropic.spot_intro q7 q43 16 q36 63 rfl rfl) q121 q152 (Tropic.Mag.twoMark q7 q18) :); have q158 := (fun
                                                      (q142 : Tropic.Cmp q7 q8 q12 q11) => have q154 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q43 1 q12 63 rfl rfl) _ _ (Tropic.spot_intro q7 q43 9 q11 63 rfl rfl) q142 q100
                                                      (Tropic.Mag.twoMark q7 q18) :); have q155 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q43 q18 q8 q32 _ (Tropic.spot_intro q7 q43 5 q32 63 rfl rfl) _ _
                                                      (@Tropic.spot_intro q7 q43 4 _ 63 rfl rfl) q90 q69 (@Tropic.Mag.twoMark q7 q18)) _ (Tropic.Mag.plus _ _ _ _ q153 _ q154) :); have q156 := (Tropic.Mag.plus _ _ _ _ q146 _
                                                      (Tropic.Mag.plus _ _ _ _ q149 _ q155) :); have q157 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 q43 32 _ 63 rfl rfl) _ _
                                                      (Tropic.spot_intro q7 q43 33 q23 63 rfl rfl) q66 q125 _ q156 (@Tropic.checked q7 q43 _ 63 rfl rfl) :); (Tropic.Mag.finish _ _ q157 :) :);
                                                      have q159 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q43 9 q11 63 rfl rfl) q158 :); have q160 := (Tropic.Lin.plus _ _ _ _ _
                                                      (Tropic.Lin.ofZero _ _ false q12 _ q141) (Tropic.Pack.spot (Nat.pow 63 9)) q159 :); have q188 := (fun (q161 : Tropic.Cmp q7 q8 q12 q13) => have q163 := (Tropic.Mag.weak _ _ _ _ _ _
                                                      (Tropic.spot_intro q7 q43 0 q13 63 rfl rfl) _ _ (Tropic.spot_intro q7 q43 13 q16 63 rfl rfl) (Params.mod_rd q2) (Tropic.Step.cmp_link _ _ _ _ q161 q100)
                                                      (Tropic.Mag.rightMark _ _ _ _ q162) :); have q164 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q43 q127 _ (@Tropic.Mag.strong q7 q43 q127 q18 q16 _
                                                      (Tropic.spot_intro q7 q43 13 q16 63 rfl rfl) _ _ (@Tropic.spot_intro q7 q43 34 _ 63 rfl rfl) q123 q19) 4) _ q163 :); have q165 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q43 q127 _
                                                      (@Tropic.Mag.weak q7 q43 q127 q8 q16 _ (Tropic.spot_intro q7 q43 13 q16 63 rfl rfl) q11 _ (Tropic.spot_intro q7 q43 9 q11 63 rfl rfl) (Classical.byContradiction q109) q19
                                                      (@Tropic.Mag.twoMark q7 q127)) _ (@Tropic.Mag.weak q7 q43 q127 q8 q32 _ (Tropic.spot_intro q7 q43 5 q32 63 rfl rfl) _ _ (@Tropic.spot_intro q7 q43 4 _ 63 rfl rfl) q90 q69
                                                      (@Tropic.Mag.twoMark q7 q127))) _ (@Tropic.Mag.plus q7 q43 q127 _ (@Tropic.Mag.weak q7 q43 q127 q8 q33 _ (Tropic.spot_intro q7 q43 18 q33 63 rfl rfl) q36 _
                                                      (Tropic.spot_intro q7 q43 16 q36 63 rfl rfl) q121 q152 (@Tropic.Mag.twoMark q7 q127)) _ (@Tropic.Mag.weak q7 q43 q127 q8 q12 _ (Tropic.spot_intro q7 q43 1 q12 63 rfl rfl) q13 _
                                                      (Tropic.spot_intro q7 q43 0 q13 63 rfl rfl) q161 q100 (@Tropic.Mag.twoMark q7 q127))) :); have q166 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q132 _ q164) _ q165 :);
                                                      have q167 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q130 _ q131) _ q166 :); have q168 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 q43 32 _ 63 rfl rfl) _ _
                                                      (Tropic.spot_intro q7 q43 33 q23 63 rfl rfl) q66 q125 _ q167 (@Tropic.checked q7 q43 _ 63 rfl rfl) :); have q178 := (Tropic.Mag.joinOut _ _ _ _
                                                      (Tropic.Mag.joinOut _ _ _ _ q168 q174) q177 :); have q187 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q178 q183) q186 :); (Tropic.Mag.finish _ _ q187 :) :);
                                                      have q189 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q43 0 q13 63 rfl rfl) q188 :); have q193 := (fun (q140 : ¬Tropic.Cmp q7 q8 q12 q30) =>
                                                      have q190 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q43 2 q30 63 rfl rfl) q140 :); have q191 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 0)) q189
                                                      (Tropic.Pack.spot (Nat.pow 63 2)) q190 :); (Tropic.Lin.finish q7 q43 false q12 false (Tropic.Pack.spot (Nat.pow 63 1)) (Tropic.spot_intro q7 q43 1 q12 63 rfl rfl) (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 39)) (Tropic.Pack.spot (Nat.pow 63 9))) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 63 1))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 2)) (Tropic.Pack.spot (Nat.pow 63 0))) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 63 39)))))) (Tropic.Pack.spot (Nat.pow 63 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 0)) (Tropic.Pack.spot (Nat.pow 63 2))))
                                                      (Tropic.Lin.plus _ _ _ _ _ q160 _ q191) 0 (@Tropic.checked q7 q43 _ 63 rfl rfl) q100 :) :); have q196 := (fun (q139 : Tropic.Good q7 true false q30) =>
                                                      have q194 := (Tropic.Step.sign_zero _ _ q139 (@Iff.mp _ _ (@Tropic.Op.leSub q7 q10 q13) (@Params.diff_le q2 p)) :); (Tropic.Step.cmp_link _ _ _ _
                                                      (Classical.byContradiction q193) q100 q194 :) :); have q198 := (fun (q134 : ¬Tropic.Cmp q7 q8 q30 q13) => have q136 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                      (Tropic.spot_intro q7 q43 0 q13 63 rfl rfl) q134 :); have q137 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 39)) q135 (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 63 0))) q136 :); have q138 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q43 _ q30 _ (@Tropic.Lin.radd q7 q43 q30 _ (Tropic.spot_intro q7 q43 2 q30 63 rfl rfl) q13 _
                                                      (Tropic.spot_intro q7 q43 0 q13 63 rfl rfl) q10 _ (@Tropic.spot_intro q7 q43 39 q10 63 rfl rfl) (@Tropic.Op.subRow q7 q10 q13))) _ q137 :); (Tropic.Lin.finish q7 q43 true q30 false
                                                      (Tropic.Pack.spot (Nat.pow 63 2)) (Tropic.spot_intro q7 q43 2 q30 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 2)) (Tropic.Pack.spot
                                                      (Nat.pow 63 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 39)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 39)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 0))))) q138 0
                                                      (@Tropic.checked q7 q43 _ 63 rfl rfl) q196 :) :); have q199 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q193) q100 :); have q200 := (Tropic.Step.cmp_link _ _ _ _
                                                      (Classical.byContradiction q198) q199 :); have q201 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q43 0 q13 63 rfl rfl) _ _ (Tropic.spot_intro q7 q43 13 q16 63 rfl rfl)
                                                      (Params.mod_rd q2) q200 (Tropic.Mag.rightMark _ _ _ _ q162) :); have q203 := (Tropic.Mag.plus _ _ _ _ q133 _ (Tropic.Mag.plus _ _ _ _ q201 _ q202) :);
                                                      have q204 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q43 q127 _ (@Tropic.Mag.weak q7 q43 q127 q8 q32 _ (Tropic.spot_intro q7 q43 5 q32 63 rfl rfl) _ _
                                                      (@Tropic.spot_intro q7 q43 4 _ 63 rfl rfl) q90 q69 (Tropic.Mag.twoMark q7 q127)) _ (@Tropic.Mag.weak q7 q43 q127 q8 q33 _ (Tropic.spot_intro q7 q43 18 q33 63 rfl rfl) q36 _
                                                      (Tropic.spot_intro q7 q43 16 q36 63 rfl rfl) q121 q152 (Tropic.Mag.twoMark q7 q127))) _ (@Tropic.Mag.plus q7 q43 q127 _ (@Tropic.Mag.weak q7 q43 q127 q8 q12 _
                                                      (Tropic.spot_intro q7 q43 1 q12 63 rfl rfl) q30 _ (Tropic.spot_intro q7 q43 2 q30 63 rfl rfl) (Classical.byContradiction q193) q100 (Tropic.Mag.twoMark q7 q127)) _
                                                      (@Tropic.Mag.weak q7 q43 q127 q8 q30 _ (Tropic.spot_intro q7 q43 2 q30 63 rfl rfl) q13 _ (Tropic.spot_intro q7 q43 0 q13 63 rfl rfl) (Classical.byContradiction q198) q199
                                                      (Tropic.Mag.twoMark q7 q127))) :); have q205 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q130 _ q131) _ (Tropic.Mag.plus _ _ _ _ q203 _ q204) :);
                                                      have q206 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 q43 32 _ 63 rfl rfl) _ _ (Tropic.spot_intro q7 q43 33 q23 63 rfl rfl) q66 q125 _ q205
                                                      (@Tropic.checked q7 q43 _ 63 rfl rfl) :); have q207 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q206 q174) q177 :); have q208 := (Tropic.Mag.joinOut _ _ _ _
                                                      (Tropic.Mag.joinOut _ _ _ _ q207 q183) q186 :); (Tropic.Mag.finish _ _ q208 :) :); have q210 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                      (Tropic.spot_intro q7 q43 16 q36 63 rfl rfl) q209 :); have q211 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 16))) q210 2 :);
                                                      have q220 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q7 q22 q60) _ (@Tropic.Mag.ofMul q7 q43 q21 _ (Tropic.spot_intro q7 q43 15 q21 63 rfl rfl) q36 _
                                                      (Tropic.spot_intro q7 q43 16 q36 63 rfl rfl) _ _ (@Tropic.spot_intro q7 q43 14 _ 63 rfl rfl) (@Tropic.Op.divRow q7 q21 q23) (@Tropic.Step.cmp_z q7 q22 _ q16 q1)) :);
                                                      have q221 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q7 q22 q60) _ (Tropic.Mag.negUnit _ _ _ q59) :); have q222 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q220 _ q221) _
                                                      (@Tropic.Mag.plus q7 q43 _ _ (@Tropic.Mag.ofUnit q7 q43 _ _ (Tropic.Mag.negUnit _ _ _ q70)) _ (@Tropic.Mag.ofUnit q7 q43 _ _ q91)) :); have q231 := (Tropic.Mag.ofUnit _ _
                                                      (Tropic.Mag.join q7 (Tropic.Mag.join q7 q22 q34) q37) _ (@Tropic.Mag.ofMul q7 q43 q21 _ (Tropic.spot_intro q7 q43 15 q21 63 rfl rfl) q36 _
                                                      (Tropic.spot_intro q7 q43 16 q36 63 rfl rfl) _ _ (@Tropic.spot_intro q7 q43 14 _ 63 rfl rfl) (@Tropic.Op.divRow q7 q21 q23) (@Tropic.Step.cmp_z q7 q22 _ q16 q1)) :);
                                                      have q232 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q230 _ q231) _ (@Tropic.Mag.plus q7 q43 _ _ (@Tropic.Mag.ofUnit q7 q43 _ _ (Tropic.Mag.negUnit _ _ _ q59)) _
                                                      (@Tropic.Mag.plus q7 q43 _ _ (@Tropic.Mag.ofUnit q7 q43 _ _ (Tropic.Mag.negUnit _ _ _ q70)) _ (@Tropic.Mag.ofUnit q7 q43 _ _ q91))) :); have q234 := (Tropic.Mag.plus _ _ _ _ q233 _
                                                      (@Tropic.Mag.plus q7 q43 _ _ (@Tropic.Mag.weak q7 q43 _ q8 q34 _ (Tropic.spot_intro q7 q43 11 q34 63 rfl rfl) _ _ (@Tropic.spot_intro q7 q43 19 _ 63 rfl rfl) (Tropic.Step.cost_lb q7 q34)
                                                      (Tropic.Step.cmp_z _ _ _ _ q96) (@Tropic.Mag.twoMark q7 _)) _ (@Tropic.Mag.weak q7 q43 _ q8 q32 _ (Tropic.spot_intro q7 q43 5 q32 63 rfl rfl) _ _
                                                      (@Tropic.spot_intro q7 q43 4 _ 63 rfl rfl) q90 q69 (@Tropic.Mag.twoMark q7 _))) :); have q313 := (fun (q219 : Tropic.Cmp q7 q8 q12 q11) => have q266 := (fun
                                                      (q229 : Tropic.Cmp q7 q8 q33 q35) => have q247 := (fun (q245 : Tropic.Good q7 true false q35) => have q246 := (Tropic.Step.sign_zero _ _ q245 (@Iff.mp _ _ (@Tropic.Op.leSub q7 _ q34)
                                                      (@And.right _ _ (@And.right _ _ hs))) :); (Tropic.Step.cmp_link _ _ _ _ q229 q152 q246 :) :); have q249 := (fun (q235 : ¬Tropic.Promo q7 true q35 q34) =>
                                                      have q236 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q43 11 q34 63 rfl rfl) q235 :); have q243 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 63 11))) q236 (Tropic.Pack.spot (Nat.pow 63 12)) q242 :); have q244 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q43 _ q35 _ (@Tropic.Lin.radd q7 q43 q35 _
                                                      (Tropic.spot_intro q7 q43 10 q35 63 rfl rfl) q34 _ (Tropic.spot_intro q7 q43 11 q34 63 rfl rfl) _ _ (@Tropic.spot_intro q7 q43 12 _ 63 rfl rfl) (@Tropic.Op.subRow q7 _ q34))) _ q243 :);
                                                      (Tropic.Lin.finish q7 q43 true q35 false (Tropic.Pack.spot (Nat.pow 63 10)) (Tropic.spot_intro q7 q43 10 q35 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.spot (Nat.pow 63 10)) (Tropic.Pack.spot (Nat.pow 63 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 63 11))) (Tropic.Pack.spot (Nat.pow 63 12)))) q244 0 (@Tropic.checked q7 q43 _ 63 rfl rfl) q247 :) :); have q250 := (Tropic.Step.promo_cmp _ _ _ _
                                                      (Classical.byContradiction q249) :); have q252 := (Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q43 10 q35 63 rfl rfl) _ _ (Tropic.spot_intro q7 q43 11 q34 63 rfl rfl) q250
                                                      (Tropic.Step.cmp_link _ _ _ _ q229 q152) q251 :); have q253 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q43 _ q8 q12 _ (Tropic.spot_intro q7 q43 1 q12 63 rfl rfl) q11 _
                                                      (Tropic.spot_intro q7 q43 9 q11 63 rfl rfl) q219 q100 (@Tropic.Mag.twoMark q7 _)) _ q252 :); have q254 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q43 _ q8 q33 _
                                                      (Tropic.spot_intro q7 q43 18 q33 63 rfl rfl) q35 _ (Tropic.spot_intro q7 q43 10 q35 63 rfl rfl) q229 q152 (@Tropic.Mag.twoMark q7 _)) _ q253 :);
                                                      have q255 := (Tropic.Mag.plus _ _ _ _ q232 _ (Tropic.Mag.plus _ _ _ _ q234 _ q254) :); have q256 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q43 13 q16 63 rfl rfl) _ _
                                                      (@Tropic.spot_intro q7 q43 14 _ 63 rfl rfl) q1 q19 _ q255 (@Tropic.checked q7 q43 _ 63 rfl rfl) :); have q265 := (Tropic.Mag.joinOut _ _ _ _
                                                      (Tropic.Mag.joinOut _ _ _ _ q256 q261) q264 :); (Tropic.Mag.finish _ _ q265 :) :); have q267 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                      (Tropic.spot_intro q7 q43 10 q35 63 rfl rfl) q266 :); have q268 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 10))) q267 2 :);
                                                      have q289 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q43 _ q8 q12 _ (Tropic.spot_intro q7 q43 1 q12 63 rfl rfl) q11 _
                                                      (Tropic.spot_intro q7 q43 9 q11 63 rfl rfl) q219 q100 q251) _ q288 :); have q294 := (fun (q269 : Tropic.Cmp q7 q8 q33 q42) => have q290 := (Tropic.Mag.plus _ _ _ _
                                                      (@Tropic.Mag.weak q7 q43 _ q8 q33 _ (Tropic.spot_intro q7 q43 18 q33 63 rfl rfl) q42 _ (Tropic.spot_intro q7 q43 40 q42 63 rfl rfl) q269 q152 q251) _ q289 :);
                                                      have q291 := (Tropic.Mag.plus _ _ _ _ q232 _ (Tropic.Mag.plus _ _ _ _ q234 _ q290) :); have q292 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q43 13 q16 63 rfl rfl) _ _
                                                      (@Tropic.spot_intro q7 q43 14 _ 63 rfl rfl) q1 q19 _ q291 (@Tropic.checked q7 q43 _ 63 rfl rfl) :); have q293 := (Tropic.Mag.joinOut _ _ _ _
                                                      (Tropic.Mag.joinOut _ _ _ _ q292 q261) q264 :); (Tropic.Mag.finish _ _ q293 :) :); have q295 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                      (Tropic.spot_intro q7 q43 40 q42 63 rfl rfl) q294 :); have q296 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 40))) q295 2 :); have q302 := (fun
                                                      (q224 : ¬Tropic.Cmp q7 q8 q33 q28) => have q297 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q43 7 q28 63 rfl rfl) q224 :); have q298 := (Tropic.Lin.times _ _ _ _
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 7))) q297 4 :); have q299 := (Tropic.Lin.plus _ _ _ _ _ q268 _ (Tropic.Lin.plus _ _ _ _ _ q296 _ q298) :);
                                                      have q300 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q228 _ q211) _ q299 :); (Tropic.Lin.finish q7 q43 false q33 true (Tropic.Pack.spot (Nat.pow 63 18))
                                                      (Tropic.spot_intro q7 q43 18 q33 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.spot (Nat.pow 63 10)) (Tropic.Pack.spot (Nat.pow 63 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 12)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                                      (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 30)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 16)) 1)))) 2) (Tropic.Pack.times
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 12)) (Tropic.Pack.spot (Nat.pow 63 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 31)))) 2))) (Tropic.Pack.plus
                                                      (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 18)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 31)) 2))))
                                                      (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 40)) (Tropic.Pack.spot (Nat.pow 63 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 63 11)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 7)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                      (Nat.pow 63 13)) 1))) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 16))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 63 10))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 40))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 63 7))) 4)))) q300 0 (@Tropic.checked q7 q43 _ 63 rfl rfl) q152 :) :); have q304 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q43 18 q33 63 rfl rfl) _ _
                                                      (Tropic.spot_intro q7 q43 7 q28 63 rfl rfl) (Classical.byContradiction q302) q152 q303 :); have q305 := (Tropic.Mag.plus _ _ _ _ q304 _ (@Tropic.Mag.weak q7 q43 _ q8 q12 _
                                                      (Tropic.spot_intro q7 q43 1 q12 63 rfl rfl) q11 _ (Tropic.spot_intro q7 q43 9 q11 63 rfl rfl) q219 q100 q303) :); have q306 := (Tropic.Mag.plus _ _ _ _
                                                      (@Tropic.Mag.weak q7 q43 _ q8 q32 _ (Tropic.spot_intro q7 q43 5 q32 63 rfl rfl) _ _ (@Tropic.spot_intro q7 q43 4 _ 63 rfl rfl) q90 q69 (@Tropic.Mag.twoMark q7 _)) _ q305 :);
                                                      have q307 := (Tropic.Mag.plus _ _ _ _ q222 _ (Tropic.Mag.plus _ _ _ _ q223 _ q306) :); have q308 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q43 13 q16 63 rfl rfl) _ _
                                                      (@Tropic.spot_intro q7 q43 14 _ 63 rfl rfl) q1 q19 _ q307 (@Tropic.checked q7 q43 _ 63 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q308 q311) :) :);
                                                      have q314 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q43 9 q11 63 rfl rfl) q313 :); have q315 := (Tropic.Lin.plus _ _ _ _ _
                                                      (Tropic.Lin.ofZero _ _ false q12 _ q141) (Tropic.Pack.spot (Nat.pow 63 9)) q314 :); have q382 := (fun (q212 : Tropic.Cmp q7 q8 q33 q38) => have q319 := (Tropic.Mag.weak _ _ _ _ _ _
                                                      (Tropic.spot_intro q7 q43 18 q33 63 rfl rfl) _ _ (Tropic.spot_intro q7 q43 24 q38 63 rfl rfl) q212 q152 (Tropic.Mag.twoMark q7 q61) :); have q343 := (fun
                                                      (q341 : Tropic.Good q7 true false q38) => have q342 := (Tropic.Step.sign_zero _ _ q341 (@Iff.mp _ _ (@Tropic.Op.leSub q7 _ q34) (@And.left _ _ hs)) :);
                                                      (Tropic.Step.cmp_link _ _ _ _ q212 q152 q342 :) :); have q345 := (fun (q320 : ¬Tropic.Cmp q7 q8 q38 q34) => have q329 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                      (Tropic.spot_intro q7 q43 11 q34 63 rfl rfl) q320 :); have q330 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q38 _ q328) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 63 11))) q329 :); (Tropic.Lin.finish q7 q43 true q38 false (Tropic.Pack.spot (Nat.pow 63 24)) (Tropic.spot_intro q7 q43 24 q38 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 24)) (Tropic.Pack.spot (Nat.pow 63 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 63 25)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 26)) (Tropic.Pack.spot (Nat.pow 63 27))) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 63 25))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 28)) 1) (Tropic.Pack.swap
                                                      (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 27)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 29)) (Tropic.Pack.spot (Nat.pow 63 28))) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 63 25)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 11)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 26)) 2) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 63 29))))) (Tropic.Lin.plus _ _ _ _ _ q330 _ q340) 0 (@Tropic.checked q7 q43 _ 63 rfl rfl) q343 :) :); have q346 := (Tropic.Mag.weak _ _ _ _ _ _
                                                      (Tropic.spot_intro q7 q43 24 q38 63 rfl rfl) _ _ (Tropic.spot_intro q7 q43 11 q34 63 rfl rfl) (Classical.byContradiction q345) (Tropic.Step.cmp_link _ _ _ _ q212 q152)
                                                      (Tropic.Mag.twoMark q7 q61) :); have q362 := (fun (q316 : Tropic.Cmp q7 q8 q12 q13) => have q317 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q43 0 q13 63 rfl rfl) _ _
                                                      (Tropic.spot_intro q7 q43 13 q16 63 rfl rfl) (Params.mod_rd q2) (Tropic.Step.cmp_link _ _ _ _ q316 q100) (@Tropic.Mag.rightMark q7 q61 _ q60 (@Tropic.Mag.rootMark q7 q61)) :);
                                                      have q318 := (Tropic.Mag.plus _ _ _ _ q97 _ (Tropic.Mag.plus _ _ _ _ q317 _ q110) :); have q347 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q43 q61 _
                                                      (@Tropic.Mag.weak q7 q43 q61 q8 q32 _ (Tropic.spot_intro q7 q43 5 q32 63 rfl rfl) _ _ (@Tropic.spot_intro q7 q43 4 _ 63 rfl rfl) q90 q69 (Tropic.Mag.twoMark q7 q61)) _
                                                      (@Tropic.Mag.weak q7 q43 q61 q8 q12 _ (Tropic.spot_intro q7 q43 1 q12 63 rfl rfl) q13 _ (Tropic.spot_intro q7 q43 0 q13 63 rfl rfl) q316 q100 (Tropic.Mag.twoMark q7 q61))) _
                                                      (Tropic.Mag.plus _ _ _ _ q319 _ q346) :); have q348 := (Tropic.Mag.plus _ _ _ _ q95 _ (Tropic.Mag.plus _ _ _ _ q318 _ q347) :); have q349 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                      (Tropic.spot_intro q7 q43 13 q16 63 rfl rfl) _ _ (@Tropic.spot_intro q7 q43 14 _ 63 rfl rfl) q1 q19 _ q348 (@Tropic.checked q7 q43 _ 63 rfl rfl) :);
                                                      have q359 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q349 q353) q358 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q359 q360) :) :);
                                                      have q363 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q43 0 q13 63 rfl rfl) q362 :); have q367 := (fun (q218 : ¬Tropic.Cmp q7 q8 q12 q30) =>
                                                      have q364 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q43 2 q30 63 rfl rfl) q218 :); have q365 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 0)) q363
                                                      (Tropic.Pack.spot (Nat.pow 63 2)) q364 :); (Tropic.Lin.finish q7 q43 false q12 false (Tropic.Pack.spot (Nat.pow 63 1)) (Tropic.spot_intro q7 q43 1 q12 63 rfl rfl) (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 39)) (Tropic.Pack.spot (Nat.pow 63 9))) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 63 1))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 2)) (Tropic.Pack.spot (Nat.pow 63 0))) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 63 39)))))) (Tropic.Pack.spot (Nat.pow 63 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 0)) (Tropic.Pack.spot (Nat.pow 63 2))))
                                                      (Tropic.Lin.plus _ _ _ _ _ q315 _ q365) 0 (@Tropic.checked q7 q43 _ 63 rfl rfl) q100 :) :); have q370 := (fun (q217 : Tropic.Good q7 true false q30) =>
                                                      have q368 := (Tropic.Step.sign_zero _ _ q217 (@Iff.mp _ _ (@Tropic.Op.leSub q7 q10 q13) (@Params.diff_le q2 p)) :); (Tropic.Step.cmp_link _ _ _ _
                                                      (Classical.byContradiction q367) q100 q368 :) :); have q372 := (fun (q213 : ¬Tropic.Cmp q7 q8 q30 q13) => have q214 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                      (Tropic.spot_intro q7 q43 0 q13 63 rfl rfl) q213 :); have q215 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 39)) q135 (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 63 0))) q214 :); have q216 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q43 _ q30 _ (@Tropic.Lin.radd q7 q43 q30 _ (Tropic.spot_intro q7 q43 2 q30 63 rfl rfl) q13 _
                                                      (Tropic.spot_intro q7 q43 0 q13 63 rfl rfl) q10 _ (Tropic.spot_intro q7 q43 39 q10 63 rfl rfl) (@Tropic.Op.subRow q7 q10 q13))) _ q215 :); (Tropic.Lin.finish q7 q43 true q30 false
                                                      (Tropic.Pack.spot (Nat.pow 63 2)) (Tropic.spot_intro q7 q43 2 q30 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 2)) (Tropic.Pack.spot
                                                      (Nat.pow 63 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 39)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 39)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 0))))) q216 0
                                                      (@Tropic.checked q7 q43 _ 63 rfl rfl) q370 :) :); have q373 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q367) q100 :); have q374 := (Tropic.Step.cmp_link _ _ _ _
                                                      (Classical.byContradiction q372) q373 :); have q375 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q43 0 q13 63 rfl rfl) _ _ (Tropic.spot_intro q7 q43 13 q16 63 rfl rfl)
                                                      (Params.mod_rd q2) q374 (@Tropic.Mag.rightMark q7 q61 _ q60 (@Tropic.Mag.rootMark q7 q61)) :); have q376 := (Tropic.Mag.plus _ _ _ _ q375 _ (@Tropic.Mag.plus q7 q43 q61 _ q110 _
                                                      (@Tropic.Mag.weak q7 q43 q61 q8 q32 _ (Tropic.spot_intro q7 q43 5 q32 63 rfl rfl) _ _ (@Tropic.spot_intro q7 q43 4 _ 63 rfl rfl) q90 q69 (Tropic.Mag.twoMark q7 q61))) :);
                                                      have q377 := (Tropic.Mag.plus _ _ _ _ q376 _ (@Tropic.Mag.plus q7 q43 q61 _ (@Tropic.Mag.plus q7 q43 q61 _ (@Tropic.Mag.weak q7 q43 q61 q8 q12 _
                                                      (Tropic.spot_intro q7 q43 1 q12 63 rfl rfl) q30 _ (Tropic.spot_intro q7 q43 2 q30 63 rfl rfl) (Classical.byContradiction q367) q100 (Tropic.Mag.twoMark q7 q61)) _
                                                      (@Tropic.Mag.weak q7 q43 q61 q8 q30 _ (Tropic.spot_intro q7 q43 2 q30 63 rfl rfl) q13 _ (Tropic.spot_intro q7 q43 0 q13 63 rfl rfl) (Classical.byContradiction q372) q373
                                                      (Tropic.Mag.twoMark q7 q61))) _ (Tropic.Mag.plus _ _ _ _ q319 _ q346)) :); have q378 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q43 q61 _ q64 _ (@Tropic.Mag.plus q7 q43 q61 _
                                                      (@Tropic.Mag.plus q7 q43 q61 _ q71 _ (Tropic.Mag.ofUnit _ _ q61 _ q91)) _ (@Tropic.Mag.plus q7 q43 q61 _ q93 _ q97))) _ q377 :); have q379 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                      (Tropic.spot_intro q7 q43 13 q16 63 rfl rfl) _ _ (@Tropic.spot_intro q7 q43 14 _ 63 rfl rfl) q1 q19 _ q378 (@Tropic.checked q7 q43 _ 63 rfl rfl) :);
                                                      have q380 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q379 q353) q358 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q380 q360) :) :);
                                                      have q383 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q43 24 q38 63 rfl rfl) q382 :); have q384 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
                                                      (Nat.pow 63 24)) q383 2 :); have q385 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q33 _ q120) _ (Tropic.Lin.plus _ _ _ _ _ q211 _ q384) :); have q461 := (fun
                                                      (q5 : Tropic.Cmp q7 q8 q12 q13) => have q101 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q43 0 q13 63 rfl rfl) _ _ (Tropic.spot_intro q7 q43 13 q16 63 rfl rfl)
                                                      (Params.mod_rd q2) (Tropic.Step.cmp_link _ _ _ _ q5 q100) (@Tropic.Mag.rightMark q7 q61 _ q60 (@Tropic.Mag.rootMark q7 q61)) :); have q111 := (Tropic.Mag.plus _ _ _ _ q97 _
                                                      (Tropic.Mag.plus _ _ _ _ q101 _ q110) :); have q387 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q43 1 q12 63 rfl rfl) _ _ (Tropic.spot_intro q7 q43 0 q13 63 rfl rfl) q5 q100
                                                      (Tropic.Mag.twoMark q7 q61) :); have q404 := (fun (q386 : Tropic.Cmp q7 q8 q33 q35) => have q394 := (fun (q392 : Tropic.Good q7 true false q35) =>
                                                      have q393 := (Tropic.Step.sign_zero _ _ q392 (@Iff.mp _ _ (@Tropic.Op.leSub q7 _ q34) (@And.right _ _ (@And.right _ _ hs))) :); (Tropic.Step.cmp_link _ _ _ _ q386 q152 q393 :) :);
                                                      have q396 := (fun (q388 : ¬Tropic.Promo q7 true q35 q34) => have q389 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q43 11 q34 63 rfl rfl) q388 :);
                                                      have q390 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 11))) q389 (Tropic.Pack.spot (Nat.pow 63 12)) q242 :); have q391 := (Tropic.Lin.plus _ _ _ _ _
                                                      (@Tropic.Lin.ofZero q7 q43 _ q35 _ (@Tropic.Lin.radd q7 q43 q35 _ (Tropic.spot_intro q7 q43 10 q35 63 rfl rfl) q34 _ (Tropic.spot_intro q7 q43 11 q34 63 rfl rfl) _ _ q237
                                                      (@Tropic.Op.subRow q7 _ q34))) _ q390 :); (Tropic.Lin.finish q7 q43 true q35 false (Tropic.Pack.spot (Nat.pow 63 10)) (Tropic.spot_intro q7 q43 10 q35 63 rfl rfl) (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 10)) (Tropic.Pack.spot (Nat.pow 63 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 12)))) (Tropic.Pack.plus
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 11))) (Tropic.Pack.spot (Nat.pow 63 12)))) q391 0 (@Tropic.checked q7 q43 _ 63 rfl rfl) q394 :) :);
                                                      have q397 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q396) :); have q398 := (Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q43 10 q35 63 rfl rfl) _ _
                                                      (Tropic.spot_intro q7 q43 11 q34 63 rfl rfl) q397 (Tropic.Step.cmp_link _ _ _ _ q386 q152) (Tropic.Mag.twoMark q7 q61) :); have q399 := (Tropic.Mag.plus _ _ _ _
                                                      (@Tropic.Mag.plus q7 q43 q61 _ (@Tropic.Mag.weak q7 q43 q61 q8 q32 _ (Tropic.spot_intro q7 q43 5 q32 63 rfl rfl) _ _ (@Tropic.spot_intro q7 q43 4 _ 63 rfl rfl) q90 q69
                                                      (Tropic.Mag.twoMark q7 q61)) _ (@Tropic.Mag.weak q7 q43 q61 q8 q33 _ (Tropic.spot_intro q7 q43 18 q33 63 rfl rfl) q35 _ (Tropic.spot_intro q7 q43 10 q35 63 rfl rfl) q386 q152
                                                      (Tropic.Mag.twoMark q7 q61))) _ (Tropic.Mag.plus _ _ _ _ q387 _ q398) :); have q400 := (Tropic.Mag.plus _ _ _ _ q95 _ (Tropic.Mag.plus _ _ _ _ q111 _ q399) :);
                                                      have q401 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q43 13 q16 63 rfl rfl) _ _ (@Tropic.spot_intro q7 q43 14 _ 63 rfl rfl) q1 q19 _ q400
                                                      (@Tropic.checked q7 q43 _ 63 rfl rfl) :); have q402 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q401 q353) q358 :); (Tropic.Mag.finish _ _
                                                      (Tropic.Mag.joinOut _ _ _ _ q402 q360) :) :); have q405 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q43 10 q35 63 rfl rfl) q404 :);
                                                      have q406 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 10))) q405 2 :); have q431 := (fun (q407 : Tropic.Cmp q7 q8 q33 q39) =>
                                                      have q408 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q43 18 q33 63 rfl rfl) _ _ (Tropic.spot_intro q7 q43 26 q39 63 rfl rfl) q407 q152 (Tropic.Mag.twoMark q7 q61) :);
                                                      have q426 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q43 q61 _ (@Tropic.Mag.weak q7 q43 q61 q8 q32 _ (Tropic.spot_intro q7 q43 5 q32 63 rfl rfl) _ _
                                                      (@Tropic.spot_intro q7 q43 4 _ 63 rfl rfl) q90 q69 (Tropic.Mag.twoMark q7 q61)) _ q387) _ (Tropic.Mag.plus _ _ _ _ q408 _ q425) :); have q427 := (Tropic.Mag.plus _ _ _ _ q95 _
                                                      (Tropic.Mag.plus _ _ _ _ q111 _ q426) :); have q428 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q43 13 q16 63 rfl rfl) _ _
                                                      (@Tropic.spot_intro q7 q43 14 _ 63 rfl rfl) q1 q19 _ q427 (@Tropic.checked q7 q43 _ 63 rfl rfl) :); have q429 := (Tropic.Mag.joinOut _ _ _ _
                                                      (Tropic.Mag.joinOut _ _ _ _ q428 q353) q358 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q429 q360) :) :); have q432 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                      (Tropic.spot_intro q7 q43 26 q39 63 rfl rfl) q431 :); have q433 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 26))) q432 4 :); have q438 := (fun
                                                      (q112 : ¬Tropic.Cmp q7 q8 q33 q40) => have q434 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q43 29 q40 63 rfl rfl) q112 :); have q435 := (Tropic.Lin.times _ _ _ _
                                                      (Tropic.Pack.spot (Nat.pow 63 29)) q434 2 :); have q436 := (Tropic.Lin.plus _ _ _ _ _ q406 _ (Tropic.Lin.plus _ _ _ _ _ q433 _ q435) :); (Tropic.Lin.finish q7 q43 false q33 true
                                                      (Tropic.Pack.spot (Nat.pow 63 18)) (Tropic.spot_intro q7 q43 18 q33 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 24)) (Tropic.Pack.spot (Nat.pow 63 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 63 25))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 10)) (Tropic.Pack.spot (Nat.pow 63 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 63 12)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 30)) 1) (Tropic.Pack.swap
                                                      (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 16)) 1)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 12)) (Tropic.Pack.spot
                                                      (Nat.pow 63 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 31)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                      (Nat.pow 63 18)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 31)) 2)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                      (Nat.pow 63 26)) (Tropic.Pack.spot (Nat.pow 63 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 25)))) 4)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times
                                                      (Tropic.Pack.spot (Nat.pow 63 28)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 27)) 2))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 29)) (Tropic.Pack.spot (Nat.pow 63 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 25))))) 2)))) (Tropic.Pack.plus
                                                      (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 16))) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 24)) 2))) (Tropic.Pack.plus (Tropic.Pack.times
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 10))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 26))) 4) (Tropic.Pack.times
                                                      (Tropic.Pack.spot (Nat.pow 63 29)) 2)))) (Tropic.Lin.plus _ _ _ _ _ q385 _ q436) 0 (@Tropic.checked q7 q43 _ 63 rfl rfl) q152 :) :); have q439 := (Tropic.Mag.weak _ _ _ _ _ _
                                                      (Tropic.spot_intro q7 q43 18 q33 63 rfl rfl) _ _ (Tropic.spot_intro q7 q43 29 q40 63 rfl rfl) (Classical.byContradiction q438) q152 (Tropic.Mag.twoMark q7 q61) :); have q449 := (fun
                                                      (q447 : Tropic.Good q7 true false q40) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q438) q152 (Tropic.Step.sign_zero _ _ q447 q338) :); have q451 := (fun
                                                      (q440 : ¬Tropic.Cmp q7 q8 q40 q34) => have q445 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q43 11 q34 63 rfl rfl) q440 :); have q446 := (Tropic.Lin.plus _ _ _ _ _
                                                      (@Tropic.Lin.ofZero q7 q43 _ q40 _ q328) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 11))) q445 :); (Tropic.Lin.finish q7 q43 true q40 false (Tropic.Pack.spot (Nat.pow 63 29))
                                                      (Tropic.spot_intro q7 q43 29 q40 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                      (Nat.pow 63 24)) (Tropic.Pack.spot (Nat.pow 63 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 25)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.spot (Nat.pow 63 26)) (Tropic.Pack.spot (Nat.pow 63 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 25))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                      (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 28)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 27)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.spot (Nat.pow 63 29)) (Tropic.Pack.spot (Nat.pow 63 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 25)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 11))))
                                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 24))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 26)) 2))) (Tropic.Lin.plus _ _ _ _ _ q446 _ q444) 0
                                                      (@Tropic.checked q7 q43 _ 63 rfl rfl) q449 :) :); have q452 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q438) q152 :); have q453 := (Tropic.Mag.weak _ _ _ _ _ _
                                                      (Tropic.spot_intro q7 q43 29 q40 63 rfl rfl) _ _ (Tropic.spot_intro q7 q43 11 q34 63 rfl rfl) (Classical.byContradiction q451) q452 (Tropic.Mag.twoMark q7 q61) :);
                                                      have q454 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q43 q61 _ (@Tropic.Mag.weak q7 q43 q61 q8 q32 _ (Tropic.spot_intro q7 q43 5 q32 63 rfl rfl) _ _
                                                      (@Tropic.spot_intro q7 q43 4 _ 63 rfl rfl) q90 q69 (Tropic.Mag.twoMark q7 q61)) _ (@Tropic.Mag.weak q7 q43 q61 q8 q12 _ (Tropic.spot_intro q7 q43 1 q12 63 rfl rfl) q13 _
                                                      (Tropic.spot_intro q7 q43 0 q13 63 rfl rfl) q5 q100 (Tropic.Mag.twoMark q7 q61))) _ (Tropic.Mag.plus _ _ _ _ q439 _ q453) :); have q455 := (Tropic.Mag.plus _ _ _ _ q95 _
                                                      (Tropic.Mag.plus _ _ _ _ q111 _ q454) :); have q458 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q43 13 q16 63 rfl rfl) _ _ q456 q1 q19 _ q455 q457 :);
                                                      have q459 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q458 q353) q358 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q459 q360) :) :);
                                                      have q468 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q43 0 q13 63 rfl rfl) q461 :); have q473 := (fun (q467 : ¬Tropic.Cmp q7 q8 q12 q30) =>
                                                      have q469 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q43 2 q30 63 rfl rfl) q467 :); have q470 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 0)) q468
                                                      (Tropic.Pack.spot (Nat.pow 63 2)) q469 :); (Tropic.Lin.finish q7 q43 false q12 false (Tropic.Pack.spot (Nat.pow 63 1)) (Tropic.spot_intro q7 q43 1 q12 63 rfl rfl) (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 39)) (Tropic.Pack.spot (Nat.pow 63 9))) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 63 1))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 2)) (Tropic.Pack.spot (Nat.pow 63 0))) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 63 39)))))) (Tropic.Pack.spot (Nat.pow 63 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 0)) (Tropic.Pack.spot (Nat.pow 63 2))))
                                                      (Tropic.Lin.plus _ _ _ _ _ q315 _ q470) 0 q471 q100 :) :); have q476 := (fun (q466 : Tropic.Good q7 true false q30) => have q474 := (Tropic.Step.sign_zero _ _ q466 (@Iff.mp _ _
                                                      (@Tropic.Op.leSub q7 q10 q13) (@Params.diff_le q2 p)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q473) q100 q474 :) :); have q478 := (fun
                                                      (q462 : ¬Tropic.Cmp q7 q8 q30 q13) => have q463 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q43 0 q13 63 rfl rfl) q462 :); have q464 := (Tropic.Lin.plus _ _ _ _
                                                      (Tropic.Pack.spot (Nat.pow 63 39)) q135 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 0))) q463 :); have q465 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q43 _ q30 _
                                                      (@Tropic.Lin.radd q7 q43 q30 _ (Tropic.spot_intro q7 q43 2 q30 63 rfl rfl) q13 _ (Tropic.spot_intro q7 q43 0 q13 63 rfl rfl) q10 _ (Tropic.spot_intro q7 q43 39 q10 63 rfl rfl)
                                                      (@Tropic.Op.subRow q7 q10 q13))) _ q464 :); (Tropic.Lin.finish q7 q43 true q30 false (Tropic.Pack.spot (Nat.pow 63 2)) (Tropic.spot_intro q7 q43 2 q30 63 rfl rfl) (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 2)) (Tropic.Pack.spot (Nat.pow 63 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 39)))) (Tropic.Pack.plus
                                                      (Tropic.Pack.spot (Nat.pow 63 39)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 0))))) q465 0 (@Tropic.checked q7 q43 _ 63 rfl rfl) q476 :) :);
                                                      have q479 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q473) q100 :); have q480 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q478) q479 :);
                                                      have q481 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 63 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 63 rfl rfl) q461 q480 _ (@Tropic.Mag.plus q7 q43 q8 _
                                                      (@Tropic.Mag.weak q7 q43 q8 q8 q12 _ (Tropic.spot_intro q7 q43 1 q12 63 rfl rfl) q30 _ (Tropic.spot_intro q7 q43 2 q30 63 rfl rfl) (Classical.byContradiction q473) q100
                                                      (@Tropic.Mag.rootMark q7 q8)) _ (@Tropic.Mag.weak q7 q43 q8 q8 q30 _ (Tropic.spot_intro q7 q43 2 q30 63 rfl rfl) q13 _ (Tropic.spot_intro q7 q43 0 q13 63 rfl rfl)
                                                      (Classical.byContradiction q478) q479 (@Tropic.Mag.rootMark q7 q8))) (@Tropic.checked q7 q43 _ 63 rfl rfl) :); (Tropic.Mag.finish _ _ q481 :)
                                                    exact Classical.byContradiction q482)
  have h := z.cost_mono hs hp (z.valid_sep.twist he) z.valid_canon (z.sub_sep s p)
  rw [z.cost_twist hs hp z.valid_sep he, z.cost_canon hs hp, sub_nonpos] at h
  refine h.trans ?_
  have i := mul_le_mul_of_nonneg_right (z.fare_coal s p) s.nu_pos.le
  rw [mul_right_comm s.t, ← show (s.t+1/z.n)*z.coal p*s.nu -
      1/z.n*z.coal p*s.nu = s.t * z.coal p * s.nu by ring]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toParams
   let q3 := q2.toSettings
   let q4 := q3.G
   let q5 : (Hy ℤ) := hnatCast (Params.sepBill q2 s p)
   let q6 := Params.fare q2 p q5 * Slot.nu s
   let q7 := Scale.res q4 q6
   let q8 : (Hy ℝ) := hnatCast q3.n
   let q9 := 1 / q8
   let q10 := Slot.t s + q9
   let q11 := Params.coal q2 p
   let q12 := q10 * q11
   let q13 := q12 * Slot.nu s
   let q14 := q9 * q11
   let q15 := q14 * Slot.nu s
   let q16 := q13 - q15
   let q17 := Scale.res q4 q16
   have q19 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q20 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q19 }
   let q21 := Scale.v q4
   let q22 := Tropic.Step.one q20
   let q24 := Scale.R.val q17
   let q25 := q16 - q24
   let q27 := Scale.R.val q7
   let q28 := Tropic.Op.sub q20 q27 q24
   let q29 := Tropic.Op.inv q20 q8
   let q30 := Params.slotCap q2
   let q31 := HB.ell (Slot.I s)
   let q32 := Slot.t s * Slot.ell s
   let q33 := (Slot.a s)⁻¹
   let q34 := Slot.mu s / Slot.a s
   let q35 := NF.rd q2.k
   let q36 := Params.floorWide q2
   let q37 := Scale.v (Params.d q2)
   let q38 := q3.bar
   let q39 := Scale.v q3.h
   have q40 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q41 := Tropic.Op.inv q20 2
   let q42 := HPrime.log p
   let q43 := Scale.v q3.sharp
   let q44 : (Hy ℝ) := hintCast q5
   let q45 := q44 / q8
   let q46 := q44 * q42
   let q47 := q46 / q8
   let q48 := q6 - q27
   let q49 := HB.b (Slot.I s)
   let q50 := HB.a (Slot.I s)
   let q51 : (Tropic.Basis q20) := { base := 95, env := Tropic.fork q20 32 (Tropic.fork q20 15 (Tropic.fork q20 7 (Tropic.fork q20 3 (Tropic.fork q20 1 (Tropic.fork q20 0 (fun h => q22) fun h => q16) (Tropic.fork q20 2 (fun h => q8)
                                       fun h => q29)) (Tropic.fork q20 5 (Tropic.fork q20 4 (fun h => q10) fun h => q11) (Tropic.fork q20 6 (fun h => q12) fun h => Slot.nu s))) (Tropic.fork q20 11 (Tropic.fork q20 9 (Tropic.fork q20 8
                                       (fun h => q13) fun h => Tropic.Step.cost q20 q30) (Tropic.fork q20 10 (fun h => q30) fun h => hnatCast q3.T)) (Tropic.fork q20 13 (Tropic.fork q20 12 (fun h => hnatCast q3.T ^ 4) fun h => Slot.t s)
                                       (Tropic.fork q20 14 (fun h => q31) fun h => q32)))) (Tropic.fork q20 23 (Tropic.fork q20 19 (Tropic.fork q20 17 (Tropic.fork q20 16 (fun h => q33) fun h => q34) (Tropic.fork q20 18 (fun h => Scale.v
                                       (Scale.of 2 Scale.instBot._proof_1)) fun h => q35)) (Tropic.fork q20 21 (Tropic.fork q20 20 (fun h => q36) fun h => Tropic.Step.cost q20 q36) (Tropic.fork q20 22 (fun h => q37) fun h =>
                                       Tropic.Step.cost q20 q37))) (Tropic.fork q20 27 (Tropic.fork q20 25 (Tropic.fork q20 24 (fun h => q38) fun h => q39) (Tropic.fork q20 26 (fun h => Tropic.Step.cost q20 q39) fun h => q21))
                                       (Tropic.fork q20 29 (Tropic.fork q20 28 (fun h => Tropic.Step.cost q20 q21) fun h => q25) (Tropic.fork q20 30 (fun h => q28) (Tropic.fork q20 31 (fun h => q24) fun h => q27)))))) (Tropic.fork q20 49
     (Tropic.fork q20 40 (Tropic.fork q20 36 (Tropic.fork q20 34 (Tropic.fork q20 33 (fun h => 1 / 2) fun h => q41) (Tropic.fork q20 35 (fun h => Tropic.Op.sub q20 (1 / 2) q42) fun h => q42)) (Tropic.fork q20 38 (Tropic.fork q20 37
     (fun h => q9) fun h => Tropic.Op.sub q20 (Slot.nu s) q34) (Tropic.fork q20 39 (fun h => Tropic.Op.sub q20 q6 q13) fun h => q6))) (Tropic.fork q20 44 (Tropic.fork q20 42 (Tropic.fork q20 41 (fun h => q14) fun h => q15)
     (Tropic.fork q20 43 (fun h => Tropic.Step.cost q20 q43) fun h => q43)) (Tropic.fork q20 46 (Tropic.fork q20 45 (fun h => Tropic.Op.sub q20 q22 q31) fun h => Tropic.Op.sub q20 q33 q30) (Tropic.fork q20 47 (fun h => Tropic.Op.sub q20
     (Slot.t s) q30) (Tropic.fork q20 48 (fun h => NF.diff q2.k p) fun h => NF.diff q2.k p + q42))))) (Tropic.fork q20 57 (Tropic.fork q20 53 (Tropic.fork q20 51 (Tropic.fork q20 50 (fun h => 2 * (NF.diff q2.k p + q42)) fun h =>
     Tropic.Op.sub q20 q11 (2 * (NF.diff q2.k p + q42))) (Tropic.fork q20 52 (fun h => Tropic.Op.sub q20 (NF.diff q2.k p) q35) fun h => q44)) (Tropic.fork q20 55 (Tropic.fork q20 54 (fun h => q45) fun h => q46) (Tropic.fork q20 56 (fun h =>
     q47) fun h => 2))) (Tropic.fork q20 61 (Tropic.fork q20 59 (Tropic.fork q20 58 (fun h => Tropic.Op.sub q20 (Scale.v ⊥) 2) fun h => Scale.v ⊥) (Tropic.fork q20 60 (fun h => Tropic.Op.sub q20 (Scale.v ⊥) (Scale.v
     (Scale.of 2 Scale.instBot._proof_1))) fun h => q48)) (Tropic.fork q20 63 (Tropic.fork q20 62 (fun h => Tropic.Op.sub q20 (Slot.mu s / Slot.b s) (Slot.nu s)) fun h => Slot.mu s / Slot.b s) (Tropic.fork q20 64 (fun h =>
     Tropic.Op.sub q20 q49 q50) (Tropic.fork q20 65 (fun h => q50) fun h => q49)))))) }
   have q52 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q20 q51 30 q28 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 31 q24 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 32 q27 95 rfl rfl) (Tropic.Op.subRow q20 q27 q24)
   have q53 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q20 q51 29 q25 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 31 q24 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 1 q16 95 rfl rfl) (Tropic.Op.subRow q20 q16 q24)
   have q54 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q52) _ q53
   let q57 := Scale.v q3.u
   have q58 := @Iff.mp _ (¬Tropic.Cmp q20 q57 q38 q22) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
   let q59 := Scale.v q3.r
   have q60 := Tropic.Step.cmp_link q20 q59 q38 q22 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q58)
   let q61 := Tropic.Mag.join q20 (Tropic.Mag.join q20 (Tropic.Mag.join q20 (Tropic.Mag.join q20 (Tropic.Mag.join q20 (Tropic.Mag.join q20 q37 q59) q39) q21) q30) q36) q57
   have q62 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q20 q61)
   have q63 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q62)
   have q64 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q63)
   have q65 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q51 24 q38 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q58)
     (Tropic.Mag.rightMark _ _ _ _ q64)
   have q66 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 24 q38 95 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))) q60 _ q65
     (@Tropic.checked q20 q51 _ 95 rfl rfl)
   have q67 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
   have q68 := @Iff.mp _ (¬Tropic.Cmp q20 q59 q39 q22) (@Iff.refl _) (And.left (And.right q67))
   have q69 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl)
   have q70 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q61 _ q69) _ (@Tropic.Mag.plus q20 q51 q61 _ (@Tropic.Mag.marked q20 q51 q61 q39 _ (@Tropic.spot_intro q20 q51 26 _ 95 rfl rfl) (@Tropic.Mag.rightMark q20 q61 _ q39
     (Tropic.Mag.leftMark _ _ _ _ q63))) _ (@Tropic.Mag.weak q20 q51 q61 _ q39 _ (Tropic.spot_intro q20 q51 25 q39 95 rfl rfl) _ _ (@Tropic.spot_intro q20 q51 26 _ 95 rfl rfl) (@Tropic.Step.cost_lb q20 q39)
     (@Tropic.Step.cmp_z q20 q59 q39 q22 q68) (@Tropic.Mag.twoMark q20 q61)))
   have q71 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 25 q39 95 rfl rfl) q68 q60 _ q70 (@Tropic.checked q20 q51 _ 95 rfl rfl)
   have q72 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q20 q51 28 _ 95 rfl rfl) (@Tropic.Mag.rightMark q20 q61 _ q21 q63)
   have q73 := @Iff.mp _ (¬Tropic.Cmp q20 q39 q21 q22) (@Iff.refl _) (@And.right _ _ (And.right q67))
   let q74 := Tropic.Step.two q20
   have q75 := Tropic.Mag.weak _ _ _ q74 _ _ (Tropic.spot_intro q20 q51 27 q21 95 rfl rfl) _ _ (@Tropic.spot_intro q20 q51 28 _ 95 rfl rfl) (Tropic.Step.cost_lb q20 q21) (Tropic.Step.cmp_z _ _ _ _ q73) (Tropic.Mag.twoMark q20 q61)
   have q76 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q61 _ q69) _ (Tropic.Mag.plus _ _ _ _ q72 _ q75)
   have q77 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 27 q21 95 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q67))) q60 _ q76
     (@Tropic.checked q20 q51 _ 95 rfl rfl)
   have q78 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q66 q71) q77
   have q79 := Tropic.Mag.ofUnit _ _ q61 _ (Tropic.Mag.negUnit _ _ _ q69)
   have q85 := @Iff.mp _ (¬Tropic.Cmp q20 q43 q8 (hnatCast q3.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))
   have q87 := fun (q84 : Tropic.Good q20 false false q29) => have q86 := (Iff.mp (Tropic.Step.inv_good q20 q8 q29 rfl false false) q84 :); (Tropic.Step.cmp_z _ _ _ _ q85 q86 :)
   have q104 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q20 q51 9 _ 95 rfl rfl) (@Tropic.Mag.rightMark q20 q61 _ q30 (Tropic.Mag.leftMark _ _ _ _ q62))
   have q105 := @Iff.mp _ (¬Tropic.Cmp q20 q57 q30 q22) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
   have q106 := Tropic.Mag.weak _ _ _ q74 _ _ (Tropic.spot_intro q20 q51 10 q30 95 rfl rfl) _ _ (@Tropic.spot_intro q20 q51 9 _ 95 rfl rfl) (Tropic.Step.cost_lb q20 q30) (Tropic.Step.cmp_z _ _ _ _ q105) (Tropic.Mag.twoMark q20 q61)
   have q107 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q104 2) _ (Tropic.Mag.times _ _ _ _ q106 2)
   have q110 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q20 2)
   have q111 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q20 q51 34 q41 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _ q110
   have q112 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q20 q22 2) (Tropic.Op.oneRow q20)
   have q113 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q20 q51 33 (1 / 2) 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 34 q41 95 rfl rfl) _ _ q112
   have q114 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q113 2) _ (@Tropic.Lin.rzTimes q20 q51 _ (@Tropic.Lin.radd q20 q51 _ _ (@Tropic.spot_intro q20 q51 35 _ 95 rfl rfl) q42 _ (Tropic.spot_intro q20 q51 36 q42 95 rfl rfl) _ _
     (Tropic.spot_intro q20 q51 33 (1 / 2) 95 rfl rfl) (@Tropic.Op.subRow q20 _ q42)) 2)
   have q115 := Tropic.Lin.ofZero _ _ true q22 _ (Tropic.Lin.rzPlus _ _ _ q111 _ q114)
   have q118 := Tropic.spot_intro q20 q51 35 (Tropic.Op.sub q20 (1 / 2) q42) 95 rfl rfl
   have q119 := @Iff.mp _ (Tropic.Good q20 true true (Tropic.Op.sub q20 (1 / 2) q42)) (Tropic.Op.leSub q20 (1 / 2) q42) (And.left (HPrime.log_bounds p))
   have q120 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 35))) (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q118 q119) 2
   have q123 := fun (q109 : ¬Tropic.Cmp q20 q74 q22 q42) => have q116 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q20 q51 36 q42 95 rfl rfl) q109 :); have q117 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 95 36))) q116 2 :); have q121 := (Tropic.Lin.plus _ _ _ _ _ q115 _ (Tropic.Lin.plus _ _ _ _ _ q117 _ q120) :);
     (Tropic.Lin.finish q20 q51 true q22 true (Tropic.Pack.spot (Nat.pow 95 0)) (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 34)) 2)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 0)) 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 33)) 1) (Tropic.Pack.swap (Tropic.Pack.times
        (Tropic.Pack.spot (Nat.pow 95 34)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 35)) (Tropic.Pack.spot (Nat.pow 95 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 33)))) 2)))
        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 36))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 35))) 2))) q121 0 (@Tropic.checked q20 q51 _ 95 rfl rfl)
        (Tropic.Step.pos_one q20) :)
   have q124 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q123) q60
   have q125 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q51 36 q42 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp) q124 (@Tropic.Mag.rightMark q20 q61 _ q57
     (Tropic.Mag.rootMark q20 q61))
   have q126 := Tropic.spot_intro q20 q51 13 (Slot.t s) 95 rfl rfl
   let q128 := Tropic.Step.zero q20
   have q130 := fun (q127 : Tropic.Good q20 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q20 true true (Slot.t s)) (Tropic.Op.ltNot q20 q128 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q20 (Slot.t s) true q127)
   have q133 := fun (q131 : Tropic.Good q20 false false q31) => @Iff.mp (0 < q31) (¬Tropic.Good q20 true true q31) (Tropic.Op.ltNot q20 q128 q31) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q20 q31 true q131)
   have q134 := Tropic.Step.prod_nz q20 (Slot.t s) q31 q32 rfl q130 q133
   have q135 := Tropic.Mag.ofMul _ _ _ _ q126 _ _ (Tropic.spot_intro q20 q51 14 q31 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 15 q32 95 rfl rfl) rfl q134
   have q136 := Tropic.Mag.plus _ _ _ _ q125 _ (Tropic.Mag.ofUnit _ _ q61 _ q135)
   have q139 := fun (q137 : Tropic.Good q20 false false q33) => @Iff.mp (0 < q50) (¬Tropic.Good q20 true true q50) (Tropic.Op.ltNot q20 q128 q50) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q20 q50 q33 rfl _ _)
     (@Tropic.Step.of_zero q20 q33 _ q137))
   have q140 := Tropic.Step.prod_nz q20 q32 q33 q34 (Tropic.Op.divRow q20 q32 q50) q134 q139
   have q141 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q20 q51 15 q32 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 16 q33 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 17 q34 95 rfl rfl) (Tropic.Op.divRow q20 q32 q50) q140
   have q142 := Tropic.spot_intro q20 q51 18 (Scale.v (Scale.of 2 Scale.instBot._proof_1)) 95 rfl rfl
   have q144 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q20 q51 _ (@Tropic.Lin.radd q20 q51 _ _ (@Tropic.spot_intro q20 q51 58 _ 95 rfl rfl) _ _ (@Tropic.spot_intro q20 q51 57 _ 95 rfl rfl) _ _
     (@Tropic.spot_intro q20 q51 59 _ 95 rfl rfl) (@Tropic.Op.subRow q20 _ _))) _ (@Tropic.Lin.radd q20 q51 _ _ (@Tropic.spot_intro q20 q51 60 _ 95 rfl rfl) _ _ q142 _ _ (@Tropic.spot_intro q20 q51 59 _ 95 rfl rfl)
     (@Tropic.Op.subRow q20 _ _))
   have q145 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q20 q51 _ (@Tropic.Lin.rscale q20 q51 _ _ (@Tropic.spot_intro q20 q51 57 _ 95 rfl rfl) q22 _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) 1 2 (Tropic.Op.castRow q20 2)) _
     (@Tropic.Lin.rzTimes q20 q51 _ (@Tropic.Lin.rzNeg q20 q51 _ q111) 2)) _ q144
   have q146 := Tropic.spot_intro q20 q51 58 (Tropic.Op.sub q20 (Scale.v ⊥) 2) 95 rfl rfl
   have q147 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q20 _ _) Scale.v_bot)
   have q148 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q41 _ q145) (Tropic.Pack.spot (Nat.pow 95 58)) (Tropic.Lin.ofGood _ _ _ q41 _ _ _ q146 q147)
   have q149 := Tropic.spot_intro q20 q51 60 (Tropic.Op.sub q20 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))) 95 rfl rfl
   have q150 := Tropic.Op.eqSub q20 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))
   have q151 := @Iff.mp _ (Tropic.Good q20 false false (Tropic.Op.sub q20 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1)))) q150 rfl
   have q152 := Tropic.Lin.ofGood _ _ _ q41 _ _ _ q149 (Tropic.Step.of_zero _ _ true q151)
   have q155 := fun (q143 : ¬Tropic.Promo q20 true q41 (Scale.v (Scale.of 2 Scale.instBot._proof_1))) => have q153 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 18)))
     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q142 q143) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 60))) q152 :);
     (Tropic.Lin.finish q20 q51 true q41 true (Tropic.Pack.spot (Nat.pow 95 34)) (Tropic.spot_intro q20 q51 34 q41 95 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
        (Tropic.Pack.spot (Nat.pow 95 57)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 0)) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 34)) 2)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 0)) 1)))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 58)) (Tropic.Pack.spot (Nat.pow 95 57)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 59))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 60)) (Tropic.Pack.spot (Nat.pow 95 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 59))))))
        (Tropic.Pack.spot (Nat.pow 95 58))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 60))))) (Tropic.Lin.plus _ _ _ _ _ q148 _ q153) 3
        (@Tropic.checked q20 q51 _ 95 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q110) :)
   have q156 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q155)
   have q159 := fun (q157 : Tropic.Good q20 false false q41) => Tropic.Op.scalePos _ _ _ _ q110 (Tropic.Step.of_zero _ _ true q157)
   have q160 := Tropic.Mag.weak _ _ _ q74 _ _ q142 _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1)) (Tropic.Step.cmp_link _ q74 _ _ q156 q159) (Tropic.Mag.twoMark q20 q61)
   have q161 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q61 _ q141) _ q160
   have q162 := Tropic.spot_intro q20 q51 7 (Slot.nu s) 95 rfl rfl
   have q165 := Tropic.spot_intro q20 q51 38 (Tropic.Op.sub q20 (Slot.nu s) q34) 95 rfl rfl
   have q166 := @Iff.mp _ (Tropic.Good q20 true true (Tropic.Op.sub q20 (Slot.nu s) q34)) (Tropic.Op.leSub q20 (Slot.nu s) q34) (And.right (Slot.nu_bounds s))
   have q167 := Tropic.Lin.ofGood _ _ _ (Slot.nu s) _ _ _ q165 q166
   have q172 := Tropic.spot_intro q20 q51 63 (Slot.mu s / Slot.b s) 95 rfl rfl
   have q176 := fun (q174 : ¬Tropic.Good q20 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q20 true true (Slot.t s)) (Tropic.Op.ltNot q20 q128 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q174)
   have q179 := fun (q177 : ¬Tropic.Good q20 true false q31) => @Iff.mp (0 < q31) (¬Tropic.Good q20 true true q31) (Tropic.Op.ltNot q20 q128 q31) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ q177)
   have q180 := Tropic.Step.prod_sign q20 (Slot.t s) q31 q32 rfl false false (Classical.byContradiction q176) (Classical.byContradiction q179)
   let q181 := Tropic.Op.inv q20 q49
   have q183 := Tropic.Lin.ofZero _ _ true q49 _ (@Tropic.Lin.rzNeg q20 q51 _ (@Tropic.Lin.radd q20 q51 _ _ (@Tropic.spot_intro q20 q51 64 _ 95 rfl rfl) q50 _ (@Tropic.spot_intro q20 q51 65 q50 95 rfl rfl) q49 _
     (Tropic.spot_intro q20 q51 66 q49 95 rfl rfl) (@Tropic.Op.subRow q20 q49 q50)))
   have q186 := fun (q184 : ¬Tropic.Good q20 true false q33) => @Iff.mp (0 < q50) (¬Tropic.Good q20 true true q50) (Tropic.Op.ltNot q20 q128 q50) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q20 q50 q33 rfl _ _)
     (@Tropic.Step.sign_cover q20 q33 q184))
   have q187 := Iff.mp (Tropic.Step.inv_good q20 q50 q33 rfl true false) (Classical.byContradiction q186)
   have q188 := Tropic.Lin.ofGood _ _ _ q49 _ _ _ (Tropic.spot_intro q20 q51 65 q50 95 rfl rfl) q187
   have q189 := Tropic.spot_intro q20 q51 64 (Tropic.Op.sub q20 q49 q50) 95 rfl rfl
   have q192 := fun (q190 : ¬Tropic.Good q20 true false (Tropic.Op.sub q20 q49 q50)) => Iff.mp (Tropic.Op.ltNot q20 q50 q49) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q20 q49 q50) (@Tropic.Step.sign_cover q20 _ q190))
   have q193 := Tropic.Lin.ofGood _ _ _ q49 _ _ _ q189 (Classical.byContradiction q192)
   have q194 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 95 65)) q188 (Tropic.Pack.spot (Nat.pow 95 64)) q193
   have q196 := fun (q182 : ¬Tropic.Good q20 true false q49) => Tropic.Lin.finish q20 q51 true q49 false (Tropic.Pack.spot (Nat.pow 95 66)) (Tropic.spot_intro q20 q51 66 q49 95 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 64)) (Tropic.Pack.spot (Nat.pow 95 65))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 66))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 65)) (Tropic.Pack.spot (Nat.pow 95 64))))
     (Tropic.Lin.plus _ _ _ _ _ q183 _ q194) 0 (@Tropic.checked q20 q51 _ 95 rfl rfl) q182
   have q197 := Iff.mpr (Tropic.Step.inv_good q20 q49 q181 rfl true false) (Classical.byContradiction q196)
   have q198 := Tropic.Step.prod_sign q20 q32 q181 (Slot.mu s / Slot.b s) (Tropic.Op.divRow q20 q32 q49) false false q180 q197
   have q199 := fun (q173 : Tropic.Promo q20 false (Slot.nu s) (Slot.mu s / Slot.b s)) => Tropic.Step.promo_sign _ _ _ _ q173 q198
   have q200 := Tropic.spot_intro q20 q51 62 (Tropic.Op.sub q20 (Slot.mu s / Slot.b s) (Slot.nu s)) 95 rfl rfl
   have q201 := Tropic.Op.leSub q20 (Slot.mu s / Slot.b s) (Slot.nu s)
   have q202 := @Iff.mp _ (Tropic.Good q20 true true (Tropic.Op.sub q20 (Slot.mu s / Slot.b s) (Slot.nu s))) q201 (And.left (Slot.nu_bounds s))
   have q203 := Tropic.Lin.ofGood _ _ _ (Slot.nu s) _ _ _ q200 q202
   have q204 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 95 63)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q172 q199) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 62))) q203
   have q205 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q20 q51 _ _ _ (@Tropic.Lin.radd q20 q51 _ _ (@Tropic.spot_intro q20 q51 62 _ 95 rfl rfl) _ _ q162 _ _ (@Tropic.spot_intro q20 q51 63 _ 95 rfl rfl)
     (@Tropic.Op.subRow q20 _ _))) _ q204
   have q207 := fun (q171 : ¬Tropic.Good q20 true false (Slot.nu s)) => Tropic.Lin.finish q20 q51 true (Slot.nu s) false (Tropic.Pack.spot (Nat.pow 95 7)) q162 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 95 62)) (Tropic.Pack.spot (Nat.pow 95 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 63)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 63)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 62))))) q205 0
     (@Tropic.checked q20 q51 _ 95 rfl rfl) q171
   have q219 := Tropic.spot_intro q20 q51 46 (Tropic.Op.sub q20 q33 q30) 95 rfl rfl
   have q220 := @Iff.mp _ (Tropic.Good q20 true true (Tropic.Op.sub q20 q33 q30)) (Tropic.Op.leSub q20 q33 q30) (@And.left _ _ (@And.right _ _ hs))
   have q225 := fun (q223 : Tropic.Good q20 true true q33) => @Iff.mp (0 < q50) (¬Tropic.Good q20 true true q50) (Tropic.Op.ltNot q20 q128 q50) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q20 q50 q33 rfl _ _) q223)
   have q227 := fun (q217 : ¬Tropic.Cmp q20 q74 q33 q30) => have q218 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q20 q51 10 q30 95 rfl rfl) q217 :); have q221 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 95 10))) q218 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 46))) (Tropic.Lin.ofGood _ _ _ q33 _ _ _ q219 q220) :); have q222 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q20 q51 _ q33 _
     (@Tropic.Lin.radd q20 q51 _ _ (@Tropic.spot_intro q20 q51 46 _ 95 rfl rfl) q30 _ (Tropic.spot_intro q20 q51 10 q30 95 rfl rfl) q33 _ (Tropic.spot_intro q20 q51 16 q33 95 rfl rfl) (@Tropic.Op.subRow q20 q33 q30))) _ q221 :);
     (Tropic.Lin.finish q20 q51 true q33 true (Tropic.Pack.spot (Nat.pow 95 16)) (Tropic.spot_intro q20 q51 16 q33 95 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 46)) (Tropic.Pack.spot
        (Nat.pow 95 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 46))))) q222 0
        (@Tropic.checked q20 q51 _ 95 rfl rfl) q225 :)
   have q228 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q51 16 q33 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 10 q30 95 rfl rfl) (Classical.byContradiction q227) q139 (Tropic.Mag.twoMark q20 q61)
   have q231 := Tropic.spot_intro q20 q51 47 (Tropic.Op.sub q20 (Slot.t s) q30) 95 rfl rfl
   have q232 := @Iff.mp _ (Tropic.Good q20 true true (Tropic.Op.sub q20 (Slot.t s) q30)) (Tropic.Op.leSub q20 (Slot.t s) q30) (@And.right _ _ (@And.right _ _ hs))
   have q233 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q231 q232
   have q237 := fun (q229 : ¬Tropic.Promo q20 true (Slot.t s) q30) => have q230 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q20 q51 10 q30 95 rfl rfl) q229 :); have q234 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 95 10))) q230 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 47))) q233 :); have q235 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q20 q51 _ _ _ (@Tropic.Lin.radd q20 q51 _ _
     (@Tropic.spot_intro q20 q51 47 _ 95 rfl rfl) q30 _ (Tropic.spot_intro q20 q51 10 q30 95 rfl rfl) _ _ q126 (@Tropic.Op.subRow q20 _ q30))) _ q234 :);
     (Tropic.Lin.finish q20 q51 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 95 13)) q126 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 47)) (Tropic.Pack.spot (Nat.pow 95 10))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 95 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 47))))) q235 0 (@Tropic.checked q20 q51 _ 95 rfl rfl) (@Iff.mp _ _
     (Tropic.Op.ltNot q20 q128 (Slot.t s)) (Slot.t_pos s)) :)
   have q238 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q237)
   have q239 := Tropic.Mag.weak _ _ _ q74 _ _ q126 _ _ (Tropic.spot_intro q20 q51 10 q30 95 rfl rfl) q238 q130 (Tropic.Mag.twoMark q20 q61)
   have q241 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q20 q51 57 2 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _ (Tropic.Op.castRow q20 2)
   have q242 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q20 q51 _ (@Tropic.Lin.radd q20 q51 _ _ (@Tropic.spot_intro q20 q51 45 _ 95 rfl rfl) q31 _ (Tropic.spot_intro q20 q51 14 q31 95 rfl rfl) q22 _
     (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) (@Tropic.Op.subRow q20 q22 q31))) 2
   have q243 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q241 _ q242) _ q144
   have q246 := fun (q244 : ¬Tropic.Good q20 true false (Tropic.Op.sub q20 q22 q31)) => @Iff.mp (q31 < 1) _ (Tropic.Op.ltNot q20 q31 q22) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q20 q22 q31) (@Tropic.Step.sign_cover q20 _ q244))
   have q247 := Tropic.Lin.ofGood _ _ _ q31 _ _ _ (@Tropic.spot_intro q20 q51 45 _ 95 rfl rfl) (Classical.byContradiction q246)
   have q248 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 95 45)) q247 2
   have q249 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q31 _ q243) _ q248
   have q253 := fun (q240 : ¬Tropic.Cmp q20 q74 q31 (Scale.v (Scale.of 2 Scale.instBot._proof_1))) => have q250 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 18)))
     (Tropic.Lin.ofSmall _ _ true _ true _ _ q142 q240) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 60))) (@Tropic.Lin.ofGood q20 q51 _ q31 _ _ _ q149 (Tropic.Step.of_zero _ _ true q151)) :); have q251 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 95 58)) (Tropic.Lin.ofGood _ _ _ q31 _ _ _ q146 q147) _ q250 :);
     (Tropic.Lin.finish q20 q51 true q31 true (Tropic.Pack.spot (Nat.pow 95 14)) (Tropic.spot_intro q20 q51 14 q31 95 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
        (Tropic.Pack.spot (Nat.pow 95 57)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 0)) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 45))
        (Tropic.Pack.spot (Nat.pow 95 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 0))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 58)) (Tropic.Pack.spot
        (Nat.pow 95 57))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 59))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 60)) (Tropic.Pack.spot (Nat.pow 95 18))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 95 59)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 45)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 58)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 18))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 95 60)))))) (Tropic.Lin.plus _ _ _ _ _ q249 _ q251) 1 (@Tropic.checked q20 q51 _ 95 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q20 q128 q31) (HB.ell_pos (Slot.I s))) :)
   have q254 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q51 14 q31 95 rfl rfl) _ _ q142 (Classical.byContradiction q253) q133 (Tropic.Mag.twoMark q20 q61)
   have q258 := @Iff.mp _ (¬Tropic.Cmp q20 q30 q36 q22) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
   have q259 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q20 q51 21 _ 95 rfl rfl) (@Tropic.Mag.rightMark q20 q61 _ q36 q62)
   have q260 := @Iff.mp _ (¬Tropic.Cmp q20 q57 q36 q22) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
   have q261 := Tropic.Mag.weak _ _ _ q74 _ _ (Tropic.spot_intro q20 q51 20 q36 95 rfl rfl) _ _ (@Tropic.spot_intro q20 q51 21 _ 95 rfl rfl) (Tropic.Step.cost_lb q20 q36) (Tropic.Step.cmp_z _ _ _ _ q260) (Tropic.Mag.twoMark q20 q61)
   have q262 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q61 _ q69) _ (Tropic.Mag.plus _ _ _ _ q259 _ q261)
   have q263 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 20 q36 95 rfl rfl) q258 q60 _ q262 (@Tropic.checked q20 q51 _ 95 rfl rfl)
   have q265 := @Iff.mp _ (¬Tropic.Cmp q20 q36 q37 q22) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
   have q266 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q61 _ q69) _ (@Tropic.Mag.plus q20 q51 q61 _ (@Tropic.Mag.marked q20 q51 q61 q37 _ (@Tropic.spot_intro q20 q51 23 _ 95 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q64)) _
     (@Tropic.Mag.weak q20 q51 q61 q74 q37 _ (Tropic.spot_intro q20 q51 22 q37 95 rfl rfl) _ _ (@Tropic.spot_intro q20 q51 23 _ 95 rfl rfl) (@Tropic.Step.cost_lb q20 q37) (@Tropic.Step.cmp_z q20 q36 q37 q22 q265)
     (Tropic.Mag.twoMark q20 q61)))
   have q267 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 22 q37 95 rfl rfl) q265 q60 _ q266 (@Tropic.checked q20 q51 _ 95 rfl rfl)
   have q269 := fun (q56 : ¬Tropic.Cmp q20 q21 q6 q22) => have q83 := (fun (q80 : Tropic.Good q20 false false q44) => have q81 := (Tropic.Step.prod_left q20 q46 q29 q47 (Tropic.Op.divRow q20 q46 q8)
     (Tropic.Step.prod_left q20 q44 q42 q46 rfl q80) :); have q82 := (Tropic.Step.prod_left q20 q47 (Slot.nu s) q6 rfl q81 :); (Tropic.Step.cmp_z _ _ _ _ q56 q82 :) :); have q88 := (Tropic.Step.prod_nz q20 q44 q29 q45
     (Tropic.Op.divRow q20 q44 q8) q83 q87 :); have q89 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q20 q51 53 q44 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 3 q29 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 54 q45 95 rfl rfl)
     (Tropic.Op.divRow q20 q44 q8) q88 :); have q90 := (Tropic.Mag.ofUnit _ _ q61 _ (Tropic.Mag.negUnit _ _ _ q89) :); have q91 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q79 2) _ q90 :); have q92 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q20 q51 54 q45 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) he q88 (Tropic.Mag.leftMark _ _ _ _ q64) :); have q96 := (fun (q93 : Tropic.Good q20 false false q46) =>
     have q94 := (Tropic.Step.prod_left q20 q46 q29 q47 (Tropic.Op.divRow q20 q46 q8) q93 :); have q95 := (Tropic.Step.prod_left q20 q47 (Slot.nu s) q6 rfl q94 :); (Tropic.Step.cmp_z _ _ _ _ q56 q95 :) :);
     have q97 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q20 q51 53 q44 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 36 q42 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 55 q46 95 rfl rfl) rfl q96 :);
     have q98 := (Tropic.Mag.plus _ _ _ _ q92 _ (Tropic.Mag.ofUnit _ _ q61 _ q97) :); have q101 := (fun (q99 : Tropic.Good q20 false false q47) => have q100 := (Tropic.Step.prod_left q20 q47 (Slot.nu s) q6 rfl q99 :);
     (Tropic.Step.cmp_z _ _ _ _ q56 q100 :) :); have q102 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q20 q51 55 q46 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 3 q29 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 56 q47 95 rfl rfl)
     (Tropic.Op.divRow q20 q46 q8) q101 :); have q103 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q61 _ q102) _ (@Tropic.Mag.ofUnit q20 q51 q61 _ (@Tropic.Mag.ofMul q20 q51 q47 _ (Tropic.spot_intro q20 q51 56 q47 95 rfl rfl) _ _
     (@Tropic.spot_intro q20 q51 7 _ 95 rfl rfl) q6 _ (Tropic.spot_intro q20 q51 40 q6 95 rfl rfl) rfl (@Tropic.Step.cmp_z q20 q21 q6 q22 q56))) :); have q108 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q91 _ q98) _
     (Tropic.Mag.plus _ _ _ _ q103 _ q107) :); have q210 := (fun (q170 : Tropic.Good q20 true true (Slot.nu s)) => have q208 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q207) q170 :);
     have q209 := (Tropic.Step.prod_right q20 q47 (Slot.nu s) q6 rfl q208 :); (Tropic.Step.cmp_z _ _ _ _ q56 q209 :) :); have q212 := (fun (q163 : ¬Tropic.Cmp q20 q74 (Slot.nu s) q34) => have q164 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q20 q51 17 q34 95 rfl rfl) q163 :); have q168 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 17))) q164 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 38))) q167 :);
     have q169 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q20 q51 _ _ _ (@Tropic.Lin.radd q20 q51 _ _ (@Tropic.spot_intro q20 q51 38 _ 95 rfl rfl) q34 _ (Tropic.spot_intro q20 q51 17 q34 95 rfl rfl) _ _ q162
     (@Tropic.Op.subRow q20 _ q34))) _ q168 :); (Tropic.Lin.finish q20 q51 true (Slot.nu s) true (Tropic.Pack.spot (Nat.pow 95 7)) q162 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 38))
     (Tropic.Pack.spot (Nat.pow 95 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 38))))) q169 0
     (@Tropic.checked q20 q51 _ 95 rfl rfl) q210 :) :); have q215 := (fun (q213 : Tropic.Good q20 false false (Slot.nu s)) => have q214 := (Tropic.Step.prod_right q20 q47 (Slot.nu s) q6 rfl q213 :);
     (Tropic.Step.cmp_z _ _ _ _ q56 q214 :) :); have q216 := (Tropic.Mag.weak _ _ _ _ _ _ q162 _ _ (Tropic.spot_intro q20 q51 17 q34 95 rfl rfl) (Classical.byContradiction q212) q215 (Tropic.Mag.twoMark q20 q61) :);
     have q255 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q216 _ q228) _ (Tropic.Mag.plus _ _ _ _ q239 _ q254) :); have q256 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q136 _ q161) _ q255 :);
     have q257 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 40 q6 95 rfl rfl) q56 q60 _ (Tropic.Mag.plus _ _ _ _ q108 _ q256) (@Tropic.checked q20 q51 _ 95 rfl rfl) :);
     have q264 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q78 q257) q263 :); have q268 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q264 q267) (@Tropic.Mag.forceOut q20 q51 q61 q57 q22 _
     (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) q30 _ (Tropic.spot_intro q20 q51 10 q30 95 rfl rfl) q105 q60 _ (@Tropic.Mag.plus q20 q51 q61 _ (Tropic.Mag.ofUnit _ _ q61 _ q69) _ (@Tropic.Mag.plus q20 q51 q61 _ q104 _ q106))
     (@Tropic.checked q20 q51 _ 95 rfl rfl)) :); (Tropic.Mag.finish _ _ q268 :)
   have q270 := Tropic.Op.impApp _ _ (@Scale.res_approx q4 q6) (Classical.byContradiction q269)
   have q271 := @Iff.mp _ (¬Tropic.Cmp q20 q21 q22 q48) (@Iff.refl _) q270
   have q273 := Tropic.Lin.ofZero _ _ true q27 _ (@Tropic.Lin.rzNeg q20 q51 _ (@Tropic.Lin.radd q20 q51 q48 _ (Tropic.spot_intro q20 q51 61 q48 95 rfl rfl) q27 _ (Tropic.spot_intro q20 q51 32 q27 95 rfl rfl) q6 _
     (Tropic.spot_intro q20 q51 40 q6 95 rfl rfl) (@Tropic.Op.subRow q20 q6 q27)))
   have q284 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q20 q51 _ (@Tropic.Lin.radd q20 q51 q48 _ (Tropic.spot_intro q20 q51 61 q48 95 rfl rfl) q27 _ (Tropic.spot_intro q20 q51 32 q27 95 rfl rfl) q6 _
     (Tropic.spot_intro q20 q51 40 q6 95 rfl rfl) (@Tropic.Op.subRow q20 q6 q27))) _ (@Tropic.Lin.rzPlus q20 q51 _ (@Tropic.Lin.radd q20 q51 q16 _ (Tropic.spot_intro q20 q51 1 q16 95 rfl rfl) q15 _
     (@Tropic.spot_intro q20 q51 42 q15 95 rfl rfl) q13 _ (@Tropic.spot_intro q20 q51 8 q13 95 rfl rfl) (@Tropic.Op.subRow q20 q13 q15)) _ q53)
   have q285 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q20 q51 _ (Tropic.Lin.rzNeg _ _ _ q52) _ (@Tropic.Lin.radd q20 q51 _ _ (@Tropic.spot_intro q20 q51 39 _ 95 rfl rfl) q13 _ (@Tropic.spot_intro q20 q51 8 q13 95 rfl rfl) q6 _
     (Tropic.spot_intro q20 q51 40 q6 95 rfl rfl) (@Tropic.Op.subRow q20 q6 q13))) _ q284
   have q286 := Tropic.spot_intro q20 q51 39 (Tropic.Op.sub q20 q6 q13) 95 rfl rfl
   have q287 := @Iff.mp _ (Tropic.Good q20 true true (Tropic.Op.sub q20 q6 q13)) (Tropic.Op.leSub q20 q6 q13) i
   have q288 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q28 _ q285) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 39))) (Tropic.Lin.ofGood _ _ _ q28 _ _ _ q286 q287)
   have q325 := Tropic.Lin.ofZero _ _ true q42 _ (@Tropic.Lin.rzPlus q20 q51 _ q113 _ (@Tropic.Lin.radd q20 q51 _ _ q118 q42 _ (Tropic.spot_intro q20 q51 36 q42 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 33 (1 / 2) 95 rfl rfl)
     (@Tropic.Op.subRow q20 _ q42)))
   have q328 := fun (q326 : ¬Tropic.Good q20 true false q41) => Tropic.Op.scalePos _ _ _ _ q110 (Tropic.Step.sign_cover _ _ q326)
   have q329 := Tropic.Lin.ofGood _ _ _ q42 _ _ _ (Tropic.spot_intro q20 q51 34 q41 95 rfl rfl) (Classical.byContradiction q328)
   have q330 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 95 34)) q329 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 35))) (@Tropic.Lin.ofGood q20 q51 _ q42 _ _ _ q118 q119)
   have q332 := fun (q324 : ¬Tropic.Good q20 true false q42) => Tropic.Lin.finish q20 q51 true q42 false (Tropic.Pack.spot (Nat.pow 95 36)) (Tropic.spot_intro q20 q51 36 q42 95 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 33)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 34)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 35)) (Tropic.Pack.spot
     (Nat.pow 95 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 33))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 34)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 35))))) (Tropic.Lin.plus _ _ _ _ _ q325 _ q330) 0
     (@Tropic.checked q20 q51 _ 95 rfl rfl) q324
   have q333 := Tropic.Step.prod_sign q20 q44 q42 q46 rfl false false (@And.left _ _ (@Params.sepBill_le q2 s p)) (Classical.byContradiction q332)
   have q336 := fun (q334 : ¬Tropic.Good q20 true false q29) => @Iff.mp (q8 > 0) (¬Tropic.Good q20 true true q8) (Tropic.Op.ltNot q20 q128 q8) (@And.left _ _ (@Settings.on_n q3)) (@Iff.mp _ _ (@Tropic.Step.inv_good q20 q8 q29 rfl _ _)
     (@Tropic.Step.sign_cover q20 q29 q334))
   have q337 := Tropic.Step.prod_sign q20 q46 q29 q47 (Tropic.Op.divRow q20 q46 q8) false false q333 (Classical.byContradiction q336)
   have q371 := @Iff.mp _ (¬Tropic.Cmp q20 q43 (hnatCast q3.T) q22) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q3))
   have q373 := fun (q370 : (Tropic.Good q20 false false (hnatCast q3.T ^ 4) :)) => have q372 := (@Iff.mp (Tropic.Good q20 false false (hnatCast q3.T ^ 4) :) (Tropic.Good q20 false false (hnatCast q3.T))
     (@Tropic.Step.pow_zero_link q20 _ _ 3 rfl) q370 :); (Tropic.Step.cmp_z _ _ _ _ q371 q372 :)
   have q379 := @Iff.mp _ (¬Tropic.Cmp q20 q74 q21 q22) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q3))
   have q380 := Tropic.checked q20 q51 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 27)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 28))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 28)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 27))))))) 95 rfl rfl
   have q382 := fun (q374 : Tropic.Cmp q20 q74 (Tropic.Step.cost q20 q21) q22) => have q375 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q20 q51 28 _ 95 rfl rfl) _ (@Tropic.Mag.plus q20 q51 q74 _ (@Tropic.Mag.ofUnit q20 q51 q74 _
     (Tropic.Mag.negUnit _ _ _ q69)) _ (@Tropic.Mag.weak q20 q51 q74 q74 _ _ (@Tropic.spot_intro q20 q51 28 _ 95 rfl rfl) q22 _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) q374 (@Tropic.Step.cmp_link q20 q74 q21 _
     (Tropic.Step.cost_lb q20 q21) (Tropic.Step.cmp_z _ _ _ _ q73)) (@Tropic.Mag.rootMark q20 q74))) (@Tropic.checked q20 q51 _ 95 rfl rfl) :); have q376 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q20 q51 28 _ 95 rfl rfl) q375 :);
     have q377 := (Tropic.Mag.plus _ _ _ _ q376 _ (@Tropic.Mag.weak q20 q51 q74 q74 q21 _ (Tropic.spot_intro q20 q51 27 q21 95 rfl rfl) _ _ (@Tropic.spot_intro q20 q51 28 _ 95 rfl rfl) (Tropic.Step.cost_lb q20 q21)
     (Tropic.Step.cmp_z _ _ _ _ q73) (@Tropic.Mag.rootMark q20 q74)) :); have q378 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q74 _ q69) _ q377 :); have q381 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 27 q21 95 rfl rfl) q379 q60 _ q378 q380 :); (Tropic.Mag.finish _ _ q381 :)
   have q383 := Tropic.spot_intro q20 q51 28 (Tropic.Step.cost q20 q21) 95 rfl rfl
   have q384 := Tropic.Step.cmp_link _ q74 _ _ (Tropic.Step.cost_lb q20 q21) (Tropic.Step.cmp_z _ _ _ _ q73)
   let q385 := Tropic.Mag.join q20 (Tropic.Mag.join q20 (Tropic.Mag.join q20 (Tropic.Mag.join q20 (Tropic.Mag.join q20 (Tropic.Mag.join q20 q43 q37) q59) q39) q30) q36) q57
   have q386 := Tropic.Mag.weak _ _ _ q74 _ _ q383 _ _ (Tropic.spot_intro q20 q51 27 q21 95 rfl rfl) (Tropic.Step.cost_ub _ _ q382) q384 (Tropic.Mag.twoMark q20 q385)
   have q387 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q20 q385 _ q36 (@Tropic.Mag.leftMark q20 q385 _ q57 (@Tropic.Mag.rootMark q20 q385)))
   have q388 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q387)
   have q389 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q51 27 q21 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) (@And.right _ _ (@Settings.on_sharp q3)) (Tropic.Step.cmp_z _ _ _ _ q73)
     (Tropic.Mag.leftMark _ _ _ _ q388)
   have q390 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q20 q51 _ _ (Tropic.Mag.negUnit _ _ _ q69)) _ (Tropic.Mag.plus _ _ _ _ q386 _ q389)
   have q391 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q20 q51 28 _ 95 rfl rfl) _ q390 (@Tropic.checked q20 q51 _ 95 rfl rfl)
   have q393 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q20 q51 2 q8 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 3 q29 95 rfl rfl) rfl (@Tropic.Step.cmp_z q20 q43 q8 _ q85)
   have q394 := Tropic.Mag.ofUnit _ _ q385 _ (Tropic.Mag.negUnit _ _ _ q393)
   have q414 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q20 q51 _ (@Tropic.Lin.radd q20 q51 _ _ q286 q13 _ (Tropic.spot_intro q20 q51 8 q13 95 rfl rfl) q6 _ (Tropic.spot_intro q20 q51 40 q6 95 rfl rfl)
     (@Tropic.Op.subRow q20 q6 q13)) _ (@Tropic.Lin.radd q20 q51 q16 _ (Tropic.spot_intro q20 q51 1 q16 95 rfl rfl) q15 _ (Tropic.spot_intro q20 q51 42 q15 95 rfl rfl) q13 _ (Tropic.spot_intro q20 q51 8 q13 95 rfl rfl)
     (@Tropic.Op.subRow q20 q13 q15)))
   have q415 := Tropic.Lin.plus _ _ _ _ _ q414 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 39))) (@Tropic.Lin.ofGood q20 q51 _ q6 _ _ _ q286 q287)
   let q417 := Tropic.Mag.join q20 (Tropic.Mag.join q20 (Tropic.Mag.join q20 (Tropic.Mag.join q20 (Tropic.Mag.join q20 (Tropic.Mag.join q20 q43 q30) q36) q37) q59) q39) q57
   have q418 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q20 q417)
   have q419 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q418)
   have q420 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q419)
   have q421 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q51 27 q21 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) (@And.right _ _ (@Settings.on_sharp q3)) (Tropic.Step.cmp_z _ _ _ _ q73)
     (Tropic.Mag.leftMark _ _ _ _ q420)
   have q422 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q20 q51 _ q74 _ _ q383 q21 _ (Tropic.spot_intro q20 q51 27 q21 95 rfl rfl) (Tropic.Step.cost_ub _ _ q382) q384 (@Tropic.Mag.twoMark q20 _)) _ q421
   have q423 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q20 q51 _ _ (Tropic.Mag.negUnit _ _ _ q69)) _ q422
   have q424 := Tropic.Mag.forceMark _ _ _ _ _ q383 _ q423 (@Tropic.checked q20 q51 _ 95 rfl rfl)
   have q428 := Tropic.Op.scaleMul _ _ _ q9 _ _ (Tropic.Op.divRow q20 q22 q8) (Tropic.Op.oneRow q20)
   have q429 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q20 q51 37 q9 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 3 q29 95 rfl rfl) _ _ q428
   have q434 := fun (q432 : Tropic.Good q20 true true q29) => @Iff.mp (q8 > 0) (¬Tropic.Good q20 true true q8) (Tropic.Op.ltNot q20 q128 q8) (@And.left _ _ (@Settings.on_n q3)) (@Iff.mp _ _ (@Tropic.Step.inv_good q20 q8 q29 rfl _ _) q432)
   have q436 := fun (q427 : ¬Tropic.Promo q20 true q29 q9) => have q430 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q20 q51 37 q9 95 rfl rfl) q427 :); have q431 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q29 _ q429) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 37))) q430 :);
     (Tropic.Lin.finish q20 q51 true q29 true (Tropic.Pack.spot (Nat.pow 95 3)) (Tropic.spot_intro q20 q51 3 q29 95 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 37)) 1) (Tropic.Pack.swap
        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 3)) 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 37)))) q431 0 (@Tropic.checked q20 q51 _ 95 rfl rfl) q434 :)
   have q437 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q436)
   have q446 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q20 q51 43 _ 95 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q420)
   have q447 := @Iff.mp _ (¬Tropic.Cmp q20 q74 q43 q22) (@Iff.refl _) (@And.left _ _ (@Settings.on_sharp q3))
   have q448 := Tropic.Mag.weak _ _ _ q74 _ _ (Tropic.spot_intro q20 q51 44 q43 95 rfl rfl) _ _ (@Tropic.spot_intro q20 q51 43 _ 95 rfl rfl) (Tropic.Step.cost_lb q20 q43) (Tropic.Step.cmp_z _ _ _ _ q447) (Tropic.Mag.twoMark q20 q417)
   have q449 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q20 q51 9 _ 95 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q420)
   have q450 := Tropic.Mag.plus _ _ _ _ q448 _ (Tropic.Mag.times _ _ _ _ q449 2)
   have q451 := Tropic.Mag.ofUnit _ _ q417 _ (@Tropic.Mag.negUnit q20 q51 _ (@Tropic.Mag.ofPow q20 q51 _ _ (@Tropic.spot_intro q20 q51 11 _ 95 rfl rfl) _ _ (@Tropic.spot_intro q20 q51 12 _ 95 rfl rfl) 4 rfl
     (@Tropic.Step.cmp_z q20 q43 _ q22 q371)))
   have q452 := Tropic.Mag.plus _ _ _ _ q451 _ (@Tropic.Mag.ofUnit q20 q51 q417 _ q135)
   have q453 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q20 q51 q417 _ (@Tropic.Mag.weak q20 q51 q417 q74 q30 _ (Tropic.spot_intro q20 q51 10 q30 95 rfl rfl) _ _ (@Tropic.spot_intro q20 q51 9 _ 95 rfl rfl) (Tropic.Step.cost_lb q20 q30)
     (Tropic.Step.cmp_z _ _ _ _ q105) (Tropic.Mag.twoMark q20 q417)) 2) _ q452
   have q454 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q446 _ q450) _ q453
   have q456 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q20 q51 q417 _ q141) _ (@Tropic.Mag.times q20 q51 q417 _ (@Tropic.Mag.strong q20 q51 q417 q43 q22 _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _
     (@Tropic.spot_intro q20 q51 11 _ 95 rfl rfl) q371 q60) 4)
   have q458 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q20 q51 _ (@Tropic.Lin.radd q20 q51 _ _ (@Tropic.spot_intro q20 q51 48 _ 95 rfl rfl) q42 _ (Tropic.spot_intro q20 q51 36 q42 95 rfl rfl) _ _
     (@Tropic.spot_intro q20 q51 49 _ 95 rfl rfl) rfl) 2) _ (@Tropic.Lin.rzNeg q20 q51 _ (@Tropic.Lin.rscale q20 q51 _ _ (@Tropic.spot_intro q20 q51 50 _ 95 rfl rfl) _ _ (@Tropic.spot_intro q20 q51 49 _ 95 rfl rfl) 1 2
     (@Tropic.Op.scaleMul q20 _ _ _ 1 2 rfl (Tropic.Op.castRow q20 2))))
   have q459 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q20 q51 _ _ (@Tropic.spot_intro q20 q51 51 _ 95 rfl rfl) _ _ (@Tropic.spot_intro q20 q51 50 _ 95 rfl rfl) q11 _ (Tropic.spot_intro q20 q51 5 q11 95 rfl rfl)
     (@Tropic.Op.subRow q20 q11 _)) _ (@Tropic.Lin.rzTimes q20 q51 _ (@Tropic.Lin.radd q20 q51 _ _ (@Tropic.spot_intro q20 q51 52 _ 95 rfl rfl) q35 _ (Tropic.spot_intro q20 q51 19 q35 95 rfl rfl) _ _
     (@Tropic.spot_intro q20 q51 48 _ 95 rfl rfl) (@Tropic.Op.subRow q20 _ q35)) 2)
   have q460 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q458 _ q459)
   have q462 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q51 36 q42 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp) q124 (@Tropic.Mag.rightMark q20 q417 _ q57
     (Tropic.Mag.rootMark q20 q417))
   have q463 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q20 q51 q417 _ (@Tropic.Mag.weak q20 q51 q417 q74 q30 _ (Tropic.spot_intro q20 q51 10 q30 95 rfl rfl) _ _ (@Tropic.spot_intro q20 q51 9 _ 95 rfl rfl) (Tropic.Step.cost_lb q20 q30)
     (Tropic.Step.cmp_z _ _ _ _ q105) (Tropic.Mag.twoMark q20 q417)) 2) _ (Tropic.Mag.plus _ _ _ _ q462 _ q451)
   have q464 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q446 _ q450) _ q463
   have q470 := Tropic.Lin.ofZero _ _ true q31 _ (@Tropic.Lin.rzNeg q20 q51 _ (@Tropic.Lin.radd q20 q51 _ _ (@Tropic.spot_intro q20 q51 45 _ 95 rfl rfl) q31 _ (Tropic.spot_intro q20 q51 14 q31 95 rfl rfl) q22 _
     (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) (@Tropic.Op.subRow q20 q22 q31)))
   have q474 := fun (q469 : ¬Tropic.Cmp q20 q74 q31 q22) => have q471 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) q469 :); have q472 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 95 0))) q471 (Tropic.Pack.spot (Nat.pow 95 45)) q247 :); (Tropic.Lin.finish q20 q51 true q31 true (Tropic.Pack.spot (Nat.pow 95 14)) (Tropic.spot_intro q20 q51 14 q31 95 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 45)) (Tropic.Pack.spot (Nat.pow 95 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 0)))))
                                                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 0))) (Tropic.Pack.spot (Nat.pow 95 45)))) (Tropic.Lin.plus _ _ _ _ _ q470 _ q472) 0
                                                                          (@Tropic.checked q20 q51 _ 95 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q20 q128 q31) (HB.ell_pos (Slot.I s))) :)
   have q475 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q51 14 q31 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) (Classical.byContradiction q474) q133 (Tropic.Mag.rootMark q20 q74)
   have q477 := fun (q467 : Tropic.Cmp q20 q74 q43 q31) => have q468 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q51 44 q43 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 14 q31 95 rfl rfl) q467 (Tropic.Step.cmp_z _ _ _ _ q447)
     (Tropic.Mag.rootMark q20 q74) :); have q476 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 44 q43 95 rfl rfl) q447 q60 _ (Tropic.Mag.plus _ _ _ _ q468 _ q475)
     (@Tropic.checked q20 q51 _ 95 rfl rfl) :); (Tropic.Mag.finish _ _ q476 :)
   have q478 := Tropic.Mag.strong _ _ q417 _ _ _ (Tropic.spot_intro q20 q51 14 q31 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 44 q43 95 rfl rfl) q477 q133
   have q485 := Tropic.checked q20 q51 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 37)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 95 3)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 37))) 1))) 95 rfl rfl
   have q487 := fun (q482 : ¬Tropic.Cmp q20 q74 q9 q29) => have q483 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q20 q51 3 q29 95 rfl rfl) q482 :); have q484 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q20 q51 _ q9 _ (@Tropic.Lin.rzNeg q20 q51 _ q429)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 3))) q483 :);
     (Tropic.Lin.finish q20 q51 false q9 true (Tropic.Pack.spot (Nat.pow 95 37)) (Tropic.spot_intro q20 q51 37 q9 95 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 37)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 3)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 3)))) q484 0 q485 (Tropic.Step.cmp_link _ q74 _ _ q437 q87) :)
   have q488 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q51 37 q9 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 3 q29 95 rfl rfl) (Classical.byContradiction q487) (Tropic.Step.cmp_link _ q74 _ _ q437 q87)
     (Tropic.Mag.twoMark q20 q417)
   have q496 := fun (q494 : ¬Tropic.Good q20 true false q9) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q436) (Tropic.Step.sign_cover _ _ q494)
   have q497 := Tropic.Step.prod_sign q20 q9 q11 q14 rfl false false (Classical.byContradiction q496) (@And.left _ _ (@Params.coal_bounds q2 p))
   have q507 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q417 _ q69) _ (@Tropic.Mag.plus q20 q51 q417 _ (@Tropic.Mag.marked q20 q51 q417 q36 _ (@Tropic.spot_intro q20 q51 21 _ 95 rfl rfl) (@Tropic.Mag.rightMark q20 q417 _ q36
     (Tropic.Mag.leftMark _ _ _ _ q419))) _ (@Tropic.Mag.weak q20 q51 q417 q74 q36 _ (Tropic.spot_intro q20 q51 20 q36 95 rfl rfl) _ _ (@Tropic.spot_intro q20 q51 21 _ 95 rfl rfl) (Tropic.Step.cost_lb q20 q36)
     (Tropic.Step.cmp_z _ _ _ _ q260) (Tropic.Mag.twoMark q20 q417)))
   have q508 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 20 q36 95 rfl rfl) q258 q60 _ q507 (@Tropic.checked q20 q51 _ 95 rfl rfl)
   have q509 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q417 _ q69) _ (@Tropic.Mag.plus q20 q51 q417 _ (@Tropic.Mag.marked q20 q51 q417 q37 _ (@Tropic.spot_intro q20 q51 23 _ 95 rfl rfl) (@Tropic.Mag.rightMark q20 q417 _ q37 q419)) _
     (@Tropic.Mag.weak q20 q51 q417 q74 q37 _ (Tropic.spot_intro q20 q51 22 q37 95 rfl rfl) _ _ (@Tropic.spot_intro q20 q51 23 _ 95 rfl rfl) (@Tropic.Step.cost_lb q20 q37) (@Tropic.Step.cmp_z q20 q36 q37 q22 q265)
     (Tropic.Mag.twoMark q20 q417)))
   have q510 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 22 q37 95 rfl rfl) q265 q60 _ q509 (@Tropic.checked q20 q51 _ 95 rfl rfl)
   have q512 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q51 24 q38 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q58)
     (@Tropic.Mag.rightMark q20 q417 _ q59 (Tropic.Mag.leftMark _ _ _ _ q418))
   have q513 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 24 q38 95 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))) q60 _ q512
     (@Tropic.checked q20 q51 _ 95 rfl rfl)
   have q514 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q417 _ q69) _ (@Tropic.Mag.plus q20 q51 q417 _ (@Tropic.Mag.marked q20 q51 q417 q39 _ (@Tropic.spot_intro q20 q51 26 _ 95 rfl rfl) (@Tropic.Mag.rightMark q20 q417 _ q39 q418)) _
     (@Tropic.Mag.weak q20 q51 q417 q74 q39 _ (Tropic.spot_intro q20 q51 25 q39 95 rfl rfl) _ _ (@Tropic.spot_intro q20 q51 26 _ 95 rfl rfl) (@Tropic.Step.cost_lb q20 q39) (@Tropic.Step.cmp_z q20 q59 q39 q22 q68)
     (Tropic.Mag.twoMark q20 q417)))
   have q515 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 25 q39 95 rfl rfl) q68 q60 _ q514 (@Tropic.checked q20 q51 _ 95 rfl rfl)
   have q517 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 27 q21 95 rfl rfl) q73 q60 _ (@Tropic.Mag.plus q20 q51 q417 _ (Tropic.Mag.ofUnit _ _ q417 _ q69) _
     (@Tropic.Mag.plus q20 q51 q417 _ (@Tropic.Mag.marked q20 q51 q417 q21 _ q383 q424) _ (@Tropic.Mag.weak q20 q51 q417 q74 q21 _ (Tropic.spot_intro q20 q51 27 q21 95 rfl rfl) _ _ q383 (Tropic.Step.cost_lb q20 q21)
     (Tropic.Step.cmp_z _ _ _ _ q73) (Tropic.Mag.twoMark q20 q417)))) q380
   have q518 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 22 q37 95 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))) q60 _ q509
     (@Tropic.checked q20 q51 _ 95 rfl rfl)
   have q523 := Tropic.spot_intro q20 q51 51 (Tropic.Op.sub q20 q11 (2 * (NF.diff q2.k p + q42))) 95 rfl rfl
   have q524 := @Iff.mp _ (Tropic.Good q20 true true (Tropic.Op.sub q20 q11 (2 * (NF.diff q2.k p + q42)))) (@Tropic.Op.leSub q20 q11 _) (@And.right _ _ (@Params.coal_bounds q2 p))
   have q527 := Tropic.spot_intro q20 q51 52 (Tropic.Op.sub q20 (NF.diff q2.k p) q35) 95 rfl rfl
   have q528 := @Iff.mp _ (Tropic.Good q20 true true (Tropic.Op.sub q20 (NF.diff q2.k p) q35)) (@Tropic.Op.leSub q20 _ q35) (Params.diff_le q2 p)
   have q529 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 52))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q527 q528) 2
   have q551 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q417 _ q69) _ (@Tropic.Mag.plus q20 q51 q417 _ q449 _ (@Tropic.Mag.weak q20 q51 q417 q74 q30 _ (Tropic.spot_intro q20 q51 10 q30 95 rfl rfl) _ _
     (@Tropic.spot_intro q20 q51 9 _ 95 rfl rfl) (Tropic.Step.cost_lb q20 q30) (Tropic.Step.cmp_z _ _ _ _ q105) (Tropic.Mag.twoMark q20 q417)))
   have q552 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 10 q30 95 rfl rfl) q105 q60 _ q551 (@Tropic.checked q20 q51 _ 95 rfl rfl)
   have q565 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q20 q385 _ q36 (@Tropic.Mag.leftMark q20 q385 _ q57 (@Tropic.Mag.rootMark q20 q385)))
   have q566 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q20 q51 9 _ 95 rfl rfl) q565
   have q567 := Tropic.Mag.plus _ _ _ _ q566 _ (@Tropic.Mag.weak q20 q51 q385 q74 q30 _ (Tropic.spot_intro q20 q51 10 q30 95 rfl rfl) _ _ (@Tropic.spot_intro q20 q51 9 _ 95 rfl rfl) (Tropic.Step.cost_lb q20 q30)
     (Tropic.Step.cmp_z _ _ _ _ q105) (Tropic.Mag.twoMark q20 q385))
   have q570 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q51 36 q42 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp) q124 (@Tropic.Mag.rightMark q20 q385 _ q57
     (@Tropic.Mag.rootMark q20 q385))
   have q571 := Tropic.Mag.ofUnit _ _ q385 _ (@Tropic.Mag.negUnit q20 q51 _ (@Tropic.Mag.ofPow q20 q51 _ _ (@Tropic.spot_intro q20 q51 11 _ 95 rfl rfl) _ _ (@Tropic.spot_intro q20 q51 12 _ 95 rfl rfl) 4 rfl
     (@Tropic.Step.cmp_z q20 q43 _ q22 q371)))
   have q572 := Tropic.Mag.plus _ _ _ _ q571 _ (@Tropic.Mag.ofUnit q20 q51 q385 _ q135)
   have q573 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q20 q51 q385 _ q141) _ (@Tropic.Mag.times q20 q51 q385 _ (@Tropic.Mag.strong q20 q51 q385 q43 q22 _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _
     (@Tropic.spot_intro q20 q51 11 _ 95 rfl rfl) q371 q60) 4)
   have q574 := Tropic.Mag.weak _ _ _ q74 _ _ q142 _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1)) (Tropic.Step.cmp_link _ q74 _ _ q156 q159) (Tropic.Mag.twoMark q20 q385)
   have q579 := Tropic.Lin.ofZero _ _ true (Slot.t s) _ (@Tropic.Lin.rzPlus q20 q51 _ q429 _ (@Tropic.Lin.rzNeg q20 q51 _ (@Tropic.Lin.radd q20 q51 _ _ q126 q9 _ (Tropic.spot_intro q20 q51 37 q9 95 rfl rfl) q10 _
     (Tropic.spot_intro q20 q51 4 q10 95 rfl rfl) rfl)))
   have q580 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (Tropic.spot_intro q20 q51 3 q29 95 rfl rfl) (Classical.byContradiction q336)
   have q584 := fun (q578 : ¬Tropic.Promo q20 true (Slot.t s) q10) => have q581 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q20 q51 4 q10 95 rfl rfl) q578 :); have q582 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 95 3)) q580 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 4))) q581 :); (Tropic.Lin.finish q20 q51 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 95 13)) q126 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 37)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 3)) 1)))
                                                                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 13)) (Tropic.Pack.spot (Nat.pow 95 37))) (Tropic.Pack.swap
                                                                                           (Tropic.Pack.spot (Nat.pow 95 4)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 4)))))
                                                                                           (Tropic.Lin.plus _ _ _ _ _ q579 _ q582) 0 (@Tropic.checked q20 q51 _ 95 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q20 q128 (Slot.t s))
     (Slot.t_pos s)) :)
   have q585 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q584)
   have q586 := Tropic.Mag.weak _ _ _ q74 _ _ q126 _ _ (Tropic.spot_intro q20 q51 4 q10 95 rfl rfl) q585 q130 (Tropic.Mag.twoMark q20 q385)
   have q592 := Tropic.Mag.plus _ _ _ _ q566 _ (@Tropic.Mag.plus q20 q51 q385 _ (@Tropic.Mag.weak q20 q51 q385 q74 q30 _ (Tropic.spot_intro q20 q51 10 q30 95 rfl rfl) _ _ (@Tropic.spot_intro q20 q51 9 _ 95 rfl rfl)
     (Tropic.Step.cost_lb q20 q30) (Tropic.Step.cmp_z _ _ _ _ q105) (Tropic.Mag.twoMark q20 q385)) _ q570)
   have q593 := Tropic.Mag.plus _ _ _ _ q592 _ (@Tropic.Mag.plus q20 q51 q385 _ q572 _ q573)
   have q598 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q51 24 q38 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q58)
     (@Tropic.Mag.rightMark q20 q385 _ q59 (Tropic.Mag.leftMark _ _ _ _ q387))
   have q599 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 24 q38 95 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))) q60 _ q598
     (@Tropic.checked q20 q51 _ 95 rfl rfl)
   have q600 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q385 _ q69) _ (@Tropic.Mag.plus q20 q51 q385 _ (@Tropic.Mag.marked q20 q51 q385 q39 _ (@Tropic.spot_intro q20 q51 26 _ 95 rfl rfl) (@Tropic.Mag.rightMark q20 q385 _ q39 q387)) _
     (@Tropic.Mag.weak q20 q51 q385 q74 q39 _ (Tropic.spot_intro q20 q51 25 q39 95 rfl rfl) _ _ (@Tropic.spot_intro q20 q51 26 _ 95 rfl rfl) (@Tropic.Step.cost_lb q20 q39) (@Tropic.Step.cmp_z q20 q59 q39 q22 q68)
     (Tropic.Mag.twoMark q20 q385)))
   have q601 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 25 q39 95 rfl rfl) q68 q60 _ q600 (@Tropic.checked q20 q51 _ 95 rfl rfl)
   have q603 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 27 q21 95 rfl rfl) q73 q60 _ (@Tropic.Mag.plus q20 q51 q385 _ (Tropic.Mag.ofUnit _ _ q385 _ q69) _
     (@Tropic.Mag.plus q20 q51 q385 _ (@Tropic.Mag.marked q20 q51 q385 q21 _ q383 q391) _ (@Tropic.Mag.weak q20 q51 q385 q74 q21 _ (Tropic.spot_intro q20 q51 27 q21 95 rfl rfl) _ _ q383 (Tropic.Step.cost_lb q20 q21)
     (Tropic.Step.cmp_z _ _ _ _ q73) (Tropic.Mag.twoMark q20 q385)))) q380
   have q604 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q20 q51 21 _ 95 rfl rfl) (@Tropic.Mag.rightMark q20 q385 _ q36 (@Tropic.Mag.leftMark q20 q385 _ q57 (@Tropic.Mag.rootMark q20 q385)))
   have q605 := Tropic.Mag.plus _ _ _ _ q604 _ (@Tropic.Mag.weak q20 q51 q385 q74 q36 _ (Tropic.spot_intro q20 q51 20 q36 95 rfl rfl) _ _ (@Tropic.spot_intro q20 q51 21 _ 95 rfl rfl) (Tropic.Step.cost_lb q20 q36)
     (Tropic.Step.cmp_z _ _ _ _ q260) (Tropic.Mag.twoMark q20 q385))
   have q606 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q385 _ q69) _ q605
   have q607 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 20 q36 95 rfl rfl) q258 q60 _ q606 (@Tropic.checked q20 q51 _ 95 rfl rfl)
   have q609 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q385 _ q69) _ (@Tropic.Mag.plus q20 q51 q385 _ (@Tropic.Mag.marked q20 q51 q385 q37 _ (@Tropic.spot_intro q20 q51 23 _ 95 rfl rfl)
     (@Tropic.Mag.rightMark q20 q385 q43 q37 q388)) _ (@Tropic.Mag.weak q20 q51 q385 q74 q37 _ (Tropic.spot_intro q20 q51 22 q37 95 rfl rfl) _ _ (@Tropic.spot_intro q20 q51 23 _ 95 rfl rfl) (@Tropic.Step.cost_lb q20 q37)
     (@Tropic.Step.cmp_z q20 q36 q37 q22 q265) (Tropic.Mag.twoMark q20 q385)))
   have q610 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 22 q37 95 rfl rfl) q265 q60 _ q609 (@Tropic.checked q20 q51 _ 95 rfl rfl)
   let q666 := Tropic.Mag.join q20 (Tropic.Mag.join q20 (Tropic.Mag.join q20 (Tropic.Mag.join q20 (Tropic.Mag.join q20 (Tropic.Mag.join q20 q21 q37) q59) q39) q30) q36) q57
   have q667 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q20 q666)
   have q668 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q667)
   have q669 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q668)
   have q676 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q20 q51 9 _ 95 rfl rfl) (@Tropic.Mag.rightMark q20 q666 _ q30 (Tropic.Mag.leftMark _ _ _ _ q667))
   have q678 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q51 36 q42 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp) q124 (@Tropic.Mag.rightMark q20 q666 _ q57
     (Tropic.Mag.rootMark q20 q666))
   have q679 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q20 q51 q666 q74 q30 _ (Tropic.spot_intro q20 q51 10 q30 95 rfl rfl) _ _ (@Tropic.spot_intro q20 q51 9 _ 95 rfl rfl) (Tropic.Step.cost_lb q20 q30) (Tropic.Step.cmp_z _ _ _ _ q105)
     (@Tropic.Mag.twoMark q20 q666)) _ q678
   have q682 := Tropic.Mag.ofUnit _ _ q666 _ (@Tropic.Mag.negUnit q20 q51 _ (@Tropic.Mag.ofPow q20 q51 _ _ (@Tropic.spot_intro q20 q51 11 _ 95 rfl rfl) _ _ (@Tropic.spot_intro q20 q51 12 _ 95 rfl rfl) 4 rfl
     (@Tropic.Step.cmp_z q20 q43 _ q22 q371)))
   have q683 := Tropic.Mag.plus _ _ _ _ q682 _ (@Tropic.Mag.plus q20 q51 q666 _ (@Tropic.Mag.strong q20 q51 q666 q43 _ _ (@Tropic.spot_intro q20 q51 12 _ 95 rfl rfl) q8 _ (Tropic.spot_intro q20 q51 2 q8 95 rfl rfl) q85 q373) _
     (@Tropic.Mag.ofUnit q20 q51 q666 _ q135))
   have q684 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q20 q51 q666 _ q141) _ (@Tropic.Mag.times q20 q51 q666 _ (@Tropic.Mag.strong q20 q51 q666 q43 q22 _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _
     (@Tropic.spot_intro q20 q51 11 _ 95 rfl rfl) q371 q60) 4)
   have q685 := Tropic.Mag.weak _ _ _ q74 _ _ q142 _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1)) (Tropic.Step.cmp_link _ q74 _ _ q156 q159) (Tropic.Mag.twoMark q20 q666)
   have q700 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q51 37 q9 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 3 q29 95 rfl rfl) (Classical.byContradiction q487) (Tropic.Step.cmp_link _ q74 _ _ q437 q87)
     (Tropic.Mag.twoMark q20 q666)
   have q705 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q51 24 q38 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q58)
     (@Tropic.Mag.rightMark q20 q666 _ q59 (Tropic.Mag.leftMark _ _ _ _ q668))
   have q706 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 24 q38 95 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))) q60 _ q705
     (@Tropic.checked q20 q51 _ 95 rfl rfl)
   have q707 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q666 _ q69) _ (@Tropic.Mag.plus q20 q51 q666 _ (@Tropic.Mag.marked q20 q51 q666 q39 _ (@Tropic.spot_intro q20 q51 26 _ 95 rfl rfl) (@Tropic.Mag.rightMark q20 q666 _ q39 q668)) _
     (@Tropic.Mag.weak q20 q51 q666 q74 q39 _ (Tropic.spot_intro q20 q51 25 q39 95 rfl rfl) _ _ (@Tropic.spot_intro q20 q51 26 _ 95 rfl rfl) (@Tropic.Step.cost_lb q20 q39) (@Tropic.Step.cmp_z q20 q59 q39 q22 q68)
     (Tropic.Mag.twoMark q20 q666)))
   have q708 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 25 q39 95 rfl rfl) q68 q60 _ q707 (@Tropic.checked q20 q51 _ 95 rfl rfl)
   have q710 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 27 q21 95 rfl rfl) q73 q60 _ (@Tropic.Mag.plus q20 q51 q666 _ (Tropic.Mag.ofUnit _ _ q666 _ q69) _
     (@Tropic.Mag.plus q20 q51 q666 _ (@Tropic.Mag.marked q20 q51 q666 q21 _ q383 (Tropic.Mag.leftMark _ _ _ _ q669)) _ (@Tropic.Mag.weak q20 q51 q666 q74 q21 _ (Tropic.spot_intro q20 q51 27 q21 95 rfl rfl) _ _ q383
     (Tropic.Step.cost_lb q20 q21) (Tropic.Step.cmp_z _ _ _ _ q73) (Tropic.Mag.twoMark q20 q666)))) q380
   have q711 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q666 _ q69) _ (@Tropic.Mag.plus q20 q51 q666 _ (@Tropic.Mag.marked q20 q51 q666 q36 _ (@Tropic.spot_intro q20 q51 21 _ 95 rfl rfl) (@Tropic.Mag.rightMark q20 q666 _ q36 q667)) _
     (@Tropic.Mag.weak q20 q51 q666 q74 q36 _ (Tropic.spot_intro q20 q51 20 q36 95 rfl rfl) _ _ (@Tropic.spot_intro q20 q51 21 _ 95 rfl rfl) (Tropic.Step.cost_lb q20 q36) (Tropic.Step.cmp_z _ _ _ _ q260) (Tropic.Mag.twoMark q20 q666)))
   have q712 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 20 q36 95 rfl rfl) q258 q60 _ q711 (@Tropic.checked q20 q51 _ 95 rfl rfl)
   have q714 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q666 _ q69) _ (@Tropic.Mag.plus q20 q51 q666 _ (@Tropic.Mag.marked q20 q51 q666 q37 _ (@Tropic.spot_intro q20 q51 23 _ 95 rfl rfl)
     (@Tropic.Mag.rightMark q20 q666 q21 q37 q669)) _ (@Tropic.Mag.weak q20 q51 q666 q74 q37 _ (Tropic.spot_intro q20 q51 22 q37 95 rfl rfl) _ _ (@Tropic.spot_intro q20 q51 23 _ 95 rfl rfl) (@Tropic.Step.cost_lb q20 q37)
     (@Tropic.Step.cmp_z q20 q36 q37 q22 q265) (Tropic.Mag.twoMark q20 q666)))
   have q715 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 22 q37 95 rfl rfl) q265 q60 _ q714 (@Tropic.checked q20 q51 _ 95 rfl rfl)
   have q716 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q666 _ q69) _ (@Tropic.Mag.plus q20 q51 q666 _ q676 _ (@Tropic.Mag.weak q20 q51 q666 q74 q30 _ (Tropic.spot_intro q20 q51 10 q30 95 rfl rfl) _ _
     (@Tropic.spot_intro q20 q51 9 _ 95 rfl rfl) (Tropic.Step.cost_lb q20 q30) (Tropic.Step.cmp_z _ _ _ _ q105) (Tropic.Mag.twoMark q20 q666)))
   have q717 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 10 q30 95 rfl rfl) q105 q60 _ q716 (@Tropic.checked q20 q51 _ 95 rfl rfl)
   have q771 := Tropic.Mag.weak _ _ _ q74 _ _ (Tropic.spot_intro q20 q51 3 q29 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 37 q9 95 rfl rfl) q437 q87 (Tropic.Mag.twoMark q20 q21)
   let q774 := Tropic.Mag.join q20 (Tropic.Mag.join q20 (Tropic.Mag.join q20 (Tropic.Mag.join q20 (Tropic.Mag.join q20 (Tropic.Mag.join q20 q21 q30) q36) q37) q59) q39) q57
   have q775 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q20 q774)
   have q776 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q775)
   have q777 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q776)
   have q778 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q20 q51 9 _ 95 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q777)
   have q781 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q20 q51 q774 _ (@Tropic.Mag.weak q20 q51 q774 q74 q30 _ (Tropic.spot_intro q20 q51 10 q30 95 rfl rfl) _ _ (@Tropic.spot_intro q20 q51 9 _ 95 rfl rfl) (Tropic.Step.cost_lb q20 q30)
     (Tropic.Step.cmp_z _ _ _ _ q105) (@Tropic.Mag.twoMark q20 q774)) 3) _ (@Tropic.Mag.ofUnit q20 q51 q774 _ q135)
   have q782 := Tropic.Mag.weak _ _ _ q74 _ _ q142 _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1)) (Tropic.Step.cmp_link _ q74 _ _ q156 q159) (Tropic.Mag.twoMark q20 q774)
   have q783 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q20 q51 q774 _ q141) _ q782
   have q787 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q51 36 q42 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp) q124 (@Tropic.Mag.rightMark q20 q774 _ q57
     (Tropic.Mag.rootMark q20 q774))
   have q788 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q20 q51 q774 _ (@Tropic.Mag.weak q20 q51 q774 q74 q30 _ (Tropic.spot_intro q20 q51 10 q30 95 rfl rfl) _ _ (@Tropic.spot_intro q20 q51 9 _ 95 rfl rfl) (Tropic.Step.cost_lb q20 q30)
     (Tropic.Step.cmp_z _ _ _ _ q105) (Tropic.Mag.twoMark q20 q774)) 3) _ q787
   have q789 := Tropic.Mag.plus _ _ _ _ q788 _ (@Tropic.Mag.plus q20 q51 q774 _ (@Tropic.Mag.ofUnit q20 q51 q774 _ q135) _ (@Tropic.Mag.ofUnit q20 q51 q774 _ q141))
   have q792 := Tropic.Lin.ofZero _ _ true q16 _ (@Tropic.Lin.rzNeg q20 q51 _ (@Tropic.Lin.radd q20 q51 q16 _ (Tropic.spot_intro q20 q51 1 q16 95 rfl rfl) q15 _ (Tropic.spot_intro q20 q51 42 q15 95 rfl rfl) q13 _
     (Tropic.spot_intro q20 q51 8 q13 95 rfl rfl) (@Tropic.Op.subRow q20 q13 q15)))
   have q803 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q774 _ q69) _ (@Tropic.Mag.plus q20 q51 q774 _ (@Tropic.Mag.marked q20 q51 q774 q36 _ (@Tropic.spot_intro q20 q51 21 _ 95 rfl rfl) (@Tropic.Mag.rightMark q20 q774 _ q36
     (Tropic.Mag.leftMark _ _ _ _ q776))) _ (@Tropic.Mag.weak q20 q51 q774 q74 q36 _ (Tropic.spot_intro q20 q51 20 q36 95 rfl rfl) _ _ (@Tropic.spot_intro q20 q51 21 _ 95 rfl rfl) (Tropic.Step.cost_lb q20 q36)
     (Tropic.Step.cmp_z _ _ _ _ q260) (Tropic.Mag.twoMark q20 q774)))
   have q804 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 20 q36 95 rfl rfl) q258 q60 _ q803 (@Tropic.checked q20 q51 _ 95 rfl rfl)
   have q805 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q774 _ q69) _ (@Tropic.Mag.plus q20 q51 q774 _ (@Tropic.Mag.marked q20 q51 q774 q37 _ (@Tropic.spot_intro q20 q51 23 _ 95 rfl rfl) (@Tropic.Mag.rightMark q20 q774 _ q37 q776)) _
     (@Tropic.Mag.weak q20 q51 q774 q74 q37 _ (Tropic.spot_intro q20 q51 22 q37 95 rfl rfl) _ _ (@Tropic.spot_intro q20 q51 23 _ 95 rfl rfl) (@Tropic.Step.cost_lb q20 q37) (@Tropic.Step.cmp_z q20 q36 q37 q22 q265)
     (Tropic.Mag.twoMark q20 q774)))
   have q806 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 22 q37 95 rfl rfl) q265 q60 _ q805 (@Tropic.checked q20 q51 _ 95 rfl rfl)
   have q808 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q51 24 q38 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q58)
     (@Tropic.Mag.rightMark q20 q774 _ q59 (Tropic.Mag.leftMark _ _ _ _ q775))
   have q809 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 24 q38 95 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))) q60 _ q808
     (@Tropic.checked q20 q51 _ 95 rfl rfl)
   have q810 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q774 _ q69) _ (@Tropic.Mag.plus q20 q51 q774 _ (@Tropic.Mag.marked q20 q51 q774 q39 _ (@Tropic.spot_intro q20 q51 26 _ 95 rfl rfl) (@Tropic.Mag.rightMark q20 q774 _ q39 q775)) _
     (@Tropic.Mag.weak q20 q51 q774 q74 q39 _ (Tropic.spot_intro q20 q51 25 q39 95 rfl rfl) _ _ (@Tropic.spot_intro q20 q51 26 _ 95 rfl rfl) (@Tropic.Step.cost_lb q20 q39) (@Tropic.Step.cmp_z q20 q59 q39 q22 q68)
     (Tropic.Mag.twoMark q20 q774)))
   have q811 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 25 q39 95 rfl rfl) q68 q60 _ q810 (@Tropic.checked q20 q51 _ 95 rfl rfl)
   have q813 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q774 _ q69) _ (@Tropic.Mag.plus q20 q51 q774 _ (@Tropic.Mag.marked q20 q51 q774 q21 _ q383 (@Tropic.Mag.leftMark q20 q774 q21 q30 q777)) _
     (@Tropic.Mag.weak q20 q51 q774 q74 q21 _ (Tropic.spot_intro q20 q51 27 q21 95 rfl rfl) _ _ q383 (Tropic.Step.cost_lb q20 q21) (Tropic.Step.cmp_z _ _ _ _ q73) (Tropic.Mag.twoMark q20 q774)))
   have q814 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 27 q21 95 rfl rfl) q73 q60 _ q813 q380
   have q815 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q774 _ q69) _ (@Tropic.Mag.plus q20 q51 q774 _ q778 _ (@Tropic.Mag.weak q20 q51 q774 q74 q30 _ (Tropic.spot_intro q20 q51 10 q30 95 rfl rfl) _ _
     (@Tropic.spot_intro q20 q51 9 _ 95 rfl rfl) (Tropic.Step.cost_lb q20 q30) (Tropic.Step.cmp_z _ _ _ _ q105) (Tropic.Mag.twoMark q20 q774)))
   have q816 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 10 q30 95 rfl rfl) q105 q60 _ q815 (@Tropic.checked q20 q51 _ 95 rfl rfl)
   have q840 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q584)
   have q863 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q417 _ q69) 7
   have q869 := fun (q867 : ¬Tropic.Good q20 true false q10) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q584) (Tropic.Step.sign_cover _ _ q867)
   have q870 := Tropic.Step.prod_sign q20 q10 q11 q12 rfl false false (Classical.byContradiction q869) (@And.left _ _ (@Params.coal_bounds q2 p))
   have q871 := Tropic.Step.prod_sign q20 q12 (Slot.nu s) q13 rfl false false q870 (Classical.byContradiction q207)
   have q872 := Tropic.Lin.ofGood _ _ _ q16 false _ _ (Tropic.spot_intro q20 q51 8 q13 95 rfl rfl) q871
   have q914 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q20 q51 q417 _ q451 2) _ (@Tropic.Mag.plus q20 q51 q417 _ (@Tropic.Mag.strong q20 q51 q417 q43 _ _ (@Tropic.spot_intro q20 q51 12 _ 95 rfl rfl) q8 _
     (Tropic.spot_intro q20 q51 2 q8 95 rfl rfl) q85 q373) _ (@Tropic.Mag.ofUnit q20 q51 q417 _ q135))
   have q916 := Tropic.Mag.weak _ _ _ q74 _ _ q142 _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1)) (Tropic.Step.cmp_link _ q74 _ _ q156 q159) (Tropic.Mag.twoMark q20 q417)
   have q917 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q20 q51 q417 _ (@Tropic.Mag.strong q20 q51 q417 q43 q22 _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _ (@Tropic.spot_intro q20 q51 11 _ 95 rfl rfl) q371 q60) 8) _ q916
   have q918 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q20 q51 q417 _ q141) _ q917
   have q921 := Tropic.Mag.plus _ _ _ _ q462 _ (@Tropic.Mag.plus q20 q51 q417 _ (@Tropic.Mag.times q20 q51 q417 _ q451 2) _ (@Tropic.Mag.strong q20 q51 q417 q43 _ _ (@Tropic.spot_intro q20 q51 12 _ 95 rfl rfl) q8 _
     (Tropic.spot_intro q20 q51 2 q8 95 rfl rfl) q85 q373))
   have q923 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q20 q51 q417 _ q141) _ (@Tropic.Mag.times q20 q51 q417 _ (@Tropic.Mag.strong q20 q51 q417 q43 q22 _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _
     (@Tropic.spot_intro q20 q51 11 _ 95 rfl rfl) q371 q60) 8)
   have q924 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q20 q51 q417 _ q135) _ q923
   have q937 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q51 16 q33 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 10 q30 95 rfl rfl) (Classical.byContradiction q227) q139 (Tropic.Mag.twoMark q20 q417)
   have q983 := Tropic.Step.prod_sign q20 q14 (Slot.nu s) q15 rfl false false q497 (Classical.byContradiction q207)
   have q984 := Tropic.Lin.ofGood _ _ _ q16 false _ _ (Tropic.spot_intro q20 q51 42 q15 95 rfl rfl) q983
   have q1020 := Tropic.Mag.ofUnit _ _ q774 _ (@Tropic.Mag.negUnit q20 q51 _ (@Tropic.Mag.ofPow q20 q51 _ _ (@Tropic.spot_intro q20 q51 11 _ 95 rfl rfl) _ _ (@Tropic.spot_intro q20 q51 12 _ 95 rfl rfl) 4 rfl
     (@Tropic.Step.cmp_z q20 q43 _ q22 q371)))
   have q1021 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q20 q51 q774 q74 q30 _ (Tropic.spot_intro q20 q51 10 q30 95 rfl rfl) _ _ (@Tropic.spot_intro q20 q51 9 _ 95 rfl rfl) (Tropic.Step.cost_lb q20 q30) (Tropic.Step.cmp_z _ _ _ _ q105)
     (Tropic.Mag.twoMark q20 q774)) _ (Tropic.Mag.times _ _ _ _ q1020 2)
   have q1022 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q20 q51 q774 _ (@Tropic.Mag.strong q20 q51 q774 q43 _ _ (@Tropic.spot_intro q20 q51 12 _ 95 rfl rfl) q8 _ (Tropic.spot_intro q20 q51 2 q8 95 rfl rfl) q85 q373) 2) _
     (@Tropic.Mag.plus q20 q51 q774 _ (@Tropic.Mag.ofUnit q20 q51 q774 _ q135) _ (@Tropic.Mag.ofUnit q20 q51 q774 _ q141))
   have q1024 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q20 q51 q774 _ (@Tropic.Mag.strong q20 q51 q774 q43 q22 _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _ (@Tropic.spot_intro q20 q51 11 _ 95 rfl rfl) q371 q60) 8) _ q782
   have q1027 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q20 q51 q774 _ (@Tropic.Mag.strong q20 q51 q774 q43 _ _ (@Tropic.spot_intro q20 q51 12 _ 95 rfl rfl) q8 _ (Tropic.spot_intro q20 q51 2 q8 95 rfl rfl) q85 q373) 2) _
     (@Tropic.Mag.ofUnit q20 q51 q774 _ q135)
   have q1028 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q1020 2) _ q1027
   have q1029 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q20 q51 q774 _ (@Tropic.Mag.weak q20 q51 q774 q74 q30 _ (Tropic.spot_intro q20 q51 10 q30 95 rfl rfl) _ _ (@Tropic.spot_intro q20 q51 9 _ 95 rfl rfl) (Tropic.Step.cost_lb q20 q30)
     (Tropic.Step.cmp_z _ _ _ _ q105) (Tropic.Mag.twoMark q20 q774)) _ q787) _ q1028
   have q1030 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q20 q51 q774 _ q141) _ (@Tropic.Mag.times q20 q51 q774 _ (@Tropic.Mag.strong q20 q51 q774 q43 q22 _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _
     (@Tropic.spot_intro q20 q51 11 _ 95 rfl rfl) q371 q60) 8)
   have q1051 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q51 16 q33 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 10 q30 95 rfl rfl) (Classical.byContradiction q227) q139 (Tropic.Mag.twoMark q20 q774)
   have q1123 := fun (q1 : ¬q7 ≤ q17) => have q295 := (fun (q293 : Tropic.Good q20 false false q28) => have q294 := (@Iff.mpr _ (Tropic.Good q20 true true q28) (Tropic.Op.leSub q20 q27 q24) (Tropic.Step.of_zero _ _ true q293) :); (q1
     (Iff.mpr (@RTrop.le q4 q7 q17) q294) :) :); have q360 := (fun (q357 : q27 = q24) => have q358 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q20 q27 q24) q357) :); have q359 := (@Iff.mpr _
     (Tropic.Good q20 true true q28) (Tropic.Op.leSub q20 q27 q24) q358 :); (q1 (Iff.mpr (@RTrop.le q4 q7 q17) q359) :) :); have q361 := (Tropic.Op.impApp _ _ (@Scale.R.gap q4 q7 q17) (Iff.mpr (@Iff.refl _) q360) :); have q363 := (fun
     (q356 : ¬Tropic.Cmp q20 q21 q22 q28) => @Iff.mp _ (¬¬Grow q21 1 (q27 - q24)) (@Iff.refl _) q361 (@Iff.mpr _ _ (@Iff.refl _) q356) :); have q364 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _
     (Tropic.spot_intro q20 q51 30 q28 95 rfl rfl) (Classical.byContradiction q363) q60 (Tropic.Mag.rootMark q20 q21) :); have q392 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _
     (Tropic.spot_intro q20 q51 30 q28 95 rfl rfl) (Classical.byContradiction q363) q60 q391 :); have q395 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q392 2) _ q394 :); have q396 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.times q20 q51 _ _ (@Tropic.Mag.ofUnit q20 q51 _ _ q69) 2) _ q395 :); have q425 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 30 q28 95 rfl rfl)
     (Classical.byContradiction q363) q60 q424 :); have q426 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q20 q51 _ _ (@Tropic.Mag.ofUnit q20 q51 _ _ q69) 4) _ q425 :); have q635 := (fun (q633 : Tropic.Good q20 true true q28) => q1
     (@Iff.mpr _ _ (@RTrop.le q4 q7 q17) (@Iff.mpr _ _ (Tropic.Op.leSub q20 q27 q24) q633)) :); have q651 := (fun (q649 : ¬Tropic.Good q20 true false q28) => q1 (@Iff.mpr _ _ (@RTrop.le q4 q7 q17) (@Iff.mpr _ _ (Tropic.Op.leSub q20 q27 q24)
     (@Tropic.Step.sign_cover q20 q28 q649))) :); have q652 := (Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro q20 q51 30 q28 95 rfl rfl) (Classical.byContradiction q651) :); have q670 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 30 q28 95 rfl rfl) (Classical.byContradiction q363) q60 (Tropic.Mag.leftMark _ _ _ _ q669) :); have q671 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.times _ _ _ _ q670 2) _ (@Tropic.Mag.ofUnit q20 q51 q666 _ (Tropic.Mag.negUnit _ _ _ q393)) :); have q672 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q20 q51 _ _ (@Tropic.Mag.ofUnit q20 q51 _ _ q69) 2) _ q671 :);
     have q859 := (fun (q55 : Tropic.Promo q20 true q28 q27) => have q643 := (Tropic.Step.cmp_link _ q74 _ _ (Tropic.Step.promo_cmp _ _ _ _ q55) q295 :); have q644 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q20 q51 32 q27 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) (@Scale.R.mod q4 q7) q643 (Tropic.Mag.rootMark q20 q21) :); have q851 := (fun (q274 : Tropic.Promo q20 true q27 q6) => have q848 := (fun
     (q275 : Tropic.Cmp q20 q74 q28 q6) => have q292 := (Tropic.Step.promo_intro _ _ _ _ q275 (Tropic.Step.promo_sign _ _ _ _ q274) :); have q299 := (fun (q291 : Tropic.Good q20 false false q44) =>
     have q296 := (Tropic.Step.prod_left q20 q46 q29 q47 (Tropic.Op.divRow q20 q46 q8) (Tropic.Step.prod_left q20 q44 q42 q46 rfl q291) :); have q297 := (Tropic.Step.prod_left q20 q47 (Slot.nu s) q6 rfl q296 :);
     (Tropic.Step.cmp_link _ q74 _ _ (Tropic.Step.promo_cmp _ _ _ _ q292) q295 q297 :) :); have q300 := (Tropic.Step.prod_nz q20 q44 q29 q45 (Tropic.Op.divRow q20 q44 q8) q299 q87 :); have q301 := (Tropic.Mag.ofMul _ _ _ _
     (Tropic.spot_intro q20 q51 53 q44 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 3 q29 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 54 q45 95 rfl rfl) (Tropic.Op.divRow q20 q44 q8) q300 :); have q302 := (Tropic.Mag.ofUnit _ _ q61 _
     (Tropic.Mag.negUnit _ _ _ q301) :); have q303 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q79 2) _ q302 :); have q304 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q51 54 q45 95 rfl rfl) _ _
     (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) he q300 (Tropic.Mag.leftMark _ _ _ _ q64) :); have q309 := (fun (q305 : Tropic.Good q20 false false q46) => have q306 := (Tropic.Step.prod_left q20 q46 q29 q47
     (Tropic.Op.divRow q20 q46 q8) q305 :); have q307 := (Tropic.Step.prod_left q20 q47 (Slot.nu s) q6 rfl q306 :); (Tropic.Step.cmp_link _ q74 _ _ (Tropic.Step.promo_cmp _ _ _ _ q292) q295 q307 :) :); have q310 := (Tropic.Mag.ofMul _ _ _ _
     (Tropic.spot_intro q20 q51 53 q44 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 36 q42 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 55 q46 95 rfl rfl) rfl q309 :); have q311 := (Tropic.Mag.plus _ _ _ _ q304 _
     (Tropic.Mag.ofUnit _ _ q61 _ q310) :); have q315 := (fun (q312 : Tropic.Good q20 false false q47) => have q313 := (Tropic.Step.prod_left q20 q47 (Slot.nu s) q6 rfl q312 :); (Tropic.Step.cmp_link _ q74 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q292) q295 q313 :) :); have q316 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q20 q51 55 q46 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 3 q29 95 rfl rfl) _ _
     (Tropic.spot_intro q20 q51 56 q47 95 rfl rfl) (Tropic.Op.divRow q20 q46 q8) q315 :); have q317 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q61 _ q316) _ (@Tropic.Mag.ofUnit q20 q51 q61 _ (@Tropic.Mag.ofMul q20 q51 q47 _
     (Tropic.spot_intro q20 q51 56 q47 95 rfl rfl) _ _ q162 q6 _ (Tropic.spot_intro q20 q51 40 q6 95 rfl rfl) rfl (@Tropic.Step.cmp_link q20 q74 q28 q6 (Tropic.Step.promo_cmp _ _ _ _ q292) q295))) :); have q318 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q303 _ q311) _ (Tropic.Mag.plus _ _ _ _ q317 _ q107) :); have q339 := (fun (q323 : Tropic.Good q20 true true (Slot.nu s)) => have q338 := (Tropic.Step.prod_sign q20 q47
     (Slot.nu s) q6 rfl false true q337 q323 :); (Tropic.Step.promo_sign _ _ _ _ q292 q338 :) :); have q341 := (fun (q319 : ¬Tropic.Cmp q20 q74 (Slot.nu s) q34) => have q320 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q20 q51 17 q34 95 rfl rfl) q319 :); have q321 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 17))) q320 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 38))) q167 :);
     have q322 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q20 q51 _ _ _ (@Tropic.Lin.radd q20 q51 _ _ q165 q34 _ (Tropic.spot_intro q20 q51 17 q34 95 rfl rfl) _ _ q162 (@Tropic.Op.subRow q20 _ q34))) _ q321 :);
     (Tropic.Lin.finish q20 q51 true (Slot.nu s) true (Tropic.Pack.spot (Nat.pow 95 7)) q162 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 38)) (Tropic.Pack.spot (Nat.pow 95 17))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 95 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 38))))) q322 0 (@Tropic.checked q20 q51 _ 95 rfl rfl) q339 :) :);
     have q345 := (fun (q342 : Tropic.Good q20 false false (Slot.nu s)) => have q343 := (Tropic.Step.prod_right q20 q47 (Slot.nu s) q6 rfl q342 :); (Tropic.Step.cmp_link _ q74 _ _ (Tropic.Step.promo_cmp _ _ _ _ q292) q295 q343 :) :);
     have q346 := (Tropic.Mag.weak _ _ _ _ _ _ q162 _ _ (Tropic.spot_intro q20 q51 17 q34 95 rfl rfl) (Classical.byContradiction q341) q345 (Tropic.Mag.twoMark q20 q61) :); have q347 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q346 _ q228) _ (Tropic.Mag.plus _ _ _ _ q239 _ q254) :); have q348 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q136 _ q161) _ q347 :); have q352 := (fun (q290 : ¬Tropic.Cmp q20 q21 q6 q22) =>
     have q349 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 40 q6 95 rfl rfl) q290 q60 _ (Tropic.Mag.plus _ _ _ _ q318 _ q348) (@Tropic.checked q20 q51 _ 95 rfl rfl) :);
     have q350 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q78 q349) q263 :); have q351 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q350 q267) (@Tropic.Mag.forceOut q20 q51 q61 q57 q22 _
     (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) q30 _ (Tropic.spot_intro q20 q51 10 q30 95 rfl rfl) q105 q60 _ (@Tropic.Mag.plus q20 q51 q61 _ (Tropic.Mag.ofUnit _ _ q61 _ q69) _ (@Tropic.Mag.plus q20 q51 q61 _ q104 _ q106))
     (@Tropic.checked q20 q51 _ 95 rfl rfl)) :); (Tropic.Mag.finish _ _ q351 :) :); have q353 := (Tropic.Op.impApp _ _ (@Scale.res_approx q4 q6) (Classical.byContradiction q352) :); have q354 := (@Iff.mp _ (¬Tropic.Cmp q20 q21 q22 q48)
     (@Iff.refl _) q353 :); have q367 := (fun (q289 : Tropic.Promo q20 false q28 q48) => have q355 := (Tropic.Step.cmp_link _ q74 _ _ (Tropic.Step.promo_cmp _ _ _ _ q289) q295 :); have q365 := (Tropic.Mag.weak _ _ _ q74 _ _
     (Tropic.spot_intro q20 q51 30 q28 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 61 q48 95 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q289) q295 (Tropic.Mag.twoMark q20 q21) :); have q366 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q20 q51 61 q48 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) q354 q355 _ (Tropic.Mag.plus _ _ _ _ q364 _ q365) (@Tropic.checked q20 q51 _ 95 rfl rfl) :); (Tropic.Mag.finish _ _ q366 :) :);
     have q368 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q20 q51 61 q48 95 rfl rfl) q367 :); have q397 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q20 q51 q385 _ (@Tropic.Mag.ofUnit q20 q51 q385 _
     (Tropic.Mag.negUnit _ _ _ q301)) _ (@Tropic.Mag.weak q20 q51 q385 q37 q45 _ (Tropic.spot_intro q20 q51 54 q45 95 rfl rfl) q22 _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) he q300 (@Tropic.Mag.rightMark q20 q385 q43 q37 q388))) _
     (@Tropic.Mag.plus q20 q51 q385 _ (@Tropic.Mag.ofUnit q20 q51 q385 _ q310) _ (@Tropic.Mag.ofUnit q20 q51 q385 _ q316)) :); have q404 := (fun (q399 : ¬Tropic.Cmp q20 q74 q6 q13) => have q400 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q20 q51 8 q13 95 rfl rfl) q399 :); have q401 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 8))) q400 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 39)))
     (@Tropic.Lin.ofGood q20 q51 _ q6 _ _ _ q286 q287) :); have q402 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q20 q51 _ q6 _ (@Tropic.Lin.radd q20 q51 _ _ q286 q13 _ (@Tropic.spot_intro q20 q51 8 q13 95 rfl rfl) q6 _
     (Tropic.spot_intro q20 q51 40 q6 95 rfl rfl) (@Tropic.Op.subRow q20 q6 q13))) _ q401 :); (Tropic.Lin.finish q20 q51 true q6 true (Tropic.Pack.spot (Nat.pow 95 40)) (Tropic.spot_intro q20 q51 40 q6 95 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 39)) (Tropic.Pack.spot (Nat.pow 95 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 40)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 8)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 39))))) q402 0 (@Tropic.checked q20 q51 _ 95 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q292) :) :); have q405 := (Tropic.Step.cmp_link _ q74 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q292) q295 :); have q408 := (fun (q398 : Tropic.Good q20 false false q12) => have q406 := (Tropic.Step.prod_left q20 q12 (Slot.nu s) q13 rfl q398 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q404) q405 q406 :) :); have q409 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q20 q51 4 q10 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 5 q11 95 rfl rfl) _ _
     (Tropic.spot_intro q20 q51 6 q12 95 rfl rfl) rfl q408 :); have q410 := (Tropic.Mag.ofUnit _ _ q385 _ (Tropic.Mag.negUnit _ _ _ q409) :); have q411 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q20 q51 q385 _
     (@Tropic.Mag.ofMul q20 q51 q47 _ (Tropic.spot_intro q20 q51 56 q47 95 rfl rfl) _ _ q162 q6 _ (Tropic.spot_intro q20 q51 40 q6 95 rfl rfl) rfl (@Tropic.Step.cmp_link q20 q74 q28 q6 (Tropic.Step.promo_cmp _ _ _ _ q292) q295))) _ q410 :);
     have q412 := (Tropic.Mag.ofUnit _ _ q385 _ (@Tropic.Mag.negUnit q20 q51 _ (@Tropic.Mag.ofMul q20 q51 q12 _ (Tropic.spot_intro q20 q51 6 q12 95 rfl rfl) _ _ q162 q13 _ (Tropic.spot_intro q20 q51 8 q13 95 rfl rfl) rfl
     (@Tropic.Step.cmp_link q20 q74 q6 q13 (Classical.byContradiction q404) q405))) :); have q441 := (fun (q438 : Tropic.Good q20 false false q11) => have q439 := (Tropic.Step.prod_left q20 q12 (Slot.nu s) q13 rfl
     (Tropic.Step.prod_right q20 q10 q11 q12 rfl q438) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q404) q405 q439 :) :); have q442 := (Tropic.Step.prod_nz q20 q9 q11 q14 rfl
     (Tropic.Step.cmp_link _ q74 _ _ q437 q87) q441 :); have q443 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q20 q51 37 q9 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 5 q11 95 rfl rfl) _ _
     (Tropic.spot_intro q20 q51 41 q14 95 rfl rfl) rfl q442 :); have q444 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q417 _ q443) _ (@Tropic.Mag.ofUnit q20 q51 q417 _ (@Tropic.Mag.ofMul q20 q51 q14 _
     (Tropic.spot_intro q20 q51 41 q14 95 rfl rfl) _ _ q162 q15 _ (Tropic.spot_intro q20 q51 42 q15 95 rfl rfl) rfl (@Tropic.Step.prod_nz q20 q14 _ q15 rfl q442 q345))) :); have q445 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q20 q51 q417 _ (Tropic.Mag.negUnit _ _ _ q393)) _ q444 :); have q455 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q426 _ q445) _ q454 :); have q465 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q426 _ q445) _ q464 :); have q466 := (Tropic.Mag.weak _ _ _ q74 _ _ (Tropic.spot_intro q20 q51 30 q28 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 40 q6 95 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q292) q295
     (Tropic.Mag.twoMark q20 q417) :); have q479 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q20 q51 q417 _ (@Tropic.Mag.strong q20 q51 q417 q43 q22 _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _
     (@Tropic.spot_intro q20 q51 11 _ 95 rfl rfl) q371 q60) 4) _ (Tropic.Mag.plus _ _ _ _ q466 _ q478) :); have q480 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q20 q51 q417 _ (@Tropic.Mag.ofUnit q20 q51 q417 _ q135) _
     (@Tropic.Mag.ofUnit q20 q51 q417 _ q141)) _ q479 :); have q535 := (fun (q533 : ¬Tropic.Good q20 true false (Slot.nu s)) => have q534 := (Tropic.Step.prod_sign q20 q47 (Slot.nu s) q6 rfl false true q337
     (Tropic.Step.sign_cover _ _ q533) :); (Tropic.Step.promo_sign _ _ _ _ q292 q534 :) :); have q536 := (Tropic.Step.prod_sign q20 q14 (Slot.nu s) q15 rfl false false q497 (Classical.byContradiction q535) :); have q540 := (fun
     (q532 : Tropic.Good q20 true true q11) => have q537 := (Tropic.Step.prod_sign q20 q9 q11 q14 rfl false true (Classical.byContradiction q496) q532 :); have q538 := (Tropic.Step.prod_sign q20 q14 (Slot.nu s) q15 rfl true false q537
     (Classical.byContradiction q535) :); (Tropic.Step.prod_nz q20 q14 (Slot.nu s) q15 rfl q442 q345 (Tropic.Step.sign_zero _ _ q536 q538) :) :); have q554 := (fun (q416 : Tropic.Promo q20 true q6 q15) =>
     have q481 := (Tropic.Mag.weak _ _ _ q74 _ _ (Tropic.spot_intro q20 q51 40 q6 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 42 q15 95 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q416) q405 (Tropic.Mag.twoMark q20 q417) :); have q499 := (fun
     (q493 : Tropic.Good q20 true true (Slot.nu s)) => have q498 := (Tropic.Step.prod_sign q20 q14 (Slot.nu s) q15 rfl false true q497 q493 :); (Tropic.Step.promo_sign _ _ _ _ q416 q498 :) :); have q501 := (fun (q489 : ¬Tropic.Cmp q20 q74
     (Slot.nu s) q34) => have q490 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q20 q51 17 q34 95 rfl rfl) q489 :); have q491 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 17))) q490
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 38))) q167 :); have q492 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q20 q51 _ _ _ (@Tropic.Lin.radd q20 q51 _ _ q165 q34 _ (Tropic.spot_intro q20 q51 17 q34 95 rfl rfl) _ _ q162
     (@Tropic.Op.subRow q20 _ q34))) _ q491 :); (Tropic.Lin.finish q20 q51 true (Slot.nu s) true (Tropic.Pack.spot (Nat.pow 95 7)) q162 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 38))
     (Tropic.Pack.spot (Nat.pow 95 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 38))))) q492 0
     (@Tropic.checked q20 q51 _ 95 rfl rfl) q499 :) :); have q502 := (Tropic.Mag.weak _ _ _ _ _ _ q162 _ _ (Tropic.spot_intro q20 q51 17 q34 95 rfl rfl) (Classical.byContradiction q501) q345 (Tropic.Mag.twoMark q20 q417) :);
     have q503 := (Tropic.Mag.plus _ _ _ _ q481 _ (Tropic.Mag.plus _ _ _ _ q488 _ q502) :); have q520 := (fun (q461 : Tropic.Cmp q20 q74 q11 q42) => have q504 := (Tropic.Mag.plus _ _ _ _ q503 _ (@Tropic.Mag.plus q20 q51 q417 _
     (@Tropic.Mag.weak q20 q51 q417 q74 q33 _ (Tropic.spot_intro q20 q51 16 q33 95 rfl rfl) q30 _ (Tropic.spot_intro q20 q51 10 q30 95 rfl rfl) (Classical.byContradiction q227) q139 (Tropic.Mag.twoMark q20 q417)) _
     (@Tropic.Mag.plus q20 q51 q417 _ (@Tropic.Mag.weak q20 q51 q417 q74 q11 _ (Tropic.spot_intro q20 q51 5 q11 95 rfl rfl) q42 _ (Tropic.spot_intro q20 q51 36 q42 95 rfl rfl) q461 q441 (Tropic.Mag.twoMark q20 q417)) _
     (@Tropic.Mag.weak q20 q51 q417 q74 _ _ q126 q30 _ (Tropic.spot_intro q20 q51 10 q30 95 rfl rfl) q238 q130 (Tropic.Mag.twoMark q20 q417)))) :); have q505 := (Tropic.Mag.plus _ _ _ _ q465 _ (Tropic.Mag.plus _ _ _ _ q480 _ q504) :);
     have q506 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q20 q51 12 _ 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 2 q8 95 rfl rfl) q85 q373 _ q505 (@Tropic.checked q20 q51 _ 95 rfl rfl) :);
     have q511 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q506 q508) q510 :); have q516 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q511 q513) q515 :); have q519 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q516 q517) q518 :); (Tropic.Mag.finish _ _ q519 :) :); have q521 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q20 q51 36 q42 95 rfl rfl) q520 :); have q522 := (Tropic.Lin.times _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 36))) q521 2 :); have q542 := (fun (q457 : ¬Tropic.Cmp q20 q74 q11 q35) => have q525 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q20 q51 19 q35 95 rfl rfl) q457 :);
     have q526 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 19))) q525 2 :); have q530 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 51)))
     (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q523 q524) _ (Tropic.Lin.plus _ _ _ _ _ q526 _ q529) :); have q531 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q460 _ q522) _ q530 :); (Tropic.Lin.finish q20 q51 true q11 true
     (Tropic.Pack.spot (Nat.pow 95 5)) (Tropic.spot_intro q20 q51 5 q11 95 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 95 48)) (Tropic.Pack.spot (Nat.pow 95 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 49)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 50)) 1) (Tropic.Pack.swap
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 49)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 51)) (Tropic.Pack.spot (Nat.pow 95 50))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 95 5)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 52)) (Tropic.Pack.spot (Nat.pow 95 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 48)))) 2))) (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 36))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 51))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 19))) 2)
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 52))) 2)))) q531 0 (@Tropic.checked q20 q51 _ 95 rfl rfl) q540 :) :); have q543 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q542) q441 :);
     have q544 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q51 19 q35 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) (Params.mod_rd q2) q543 (@Tropic.Mag.rightMark q20 q417 _ q57 (Tropic.Mag.rootMark q20 q417)) :);
     have q545 := (Tropic.Mag.plus _ _ _ _ q544 _ (Tropic.Mag.plus _ _ _ _ q466 _ q478) :); have q546 := (Tropic.Mag.plus _ _ _ _ q503 _ (@Tropic.Mag.plus q20 q51 q417 _ (@Tropic.Mag.weak q20 q51 q417 q74 q33 _
     (Tropic.spot_intro q20 q51 16 q33 95 rfl rfl) q30 _ (Tropic.spot_intro q20 q51 10 q30 95 rfl rfl) (Classical.byContradiction q227) q139 (Tropic.Mag.twoMark q20 q417)) _ (@Tropic.Mag.plus q20 q51 q417 _
     (@Tropic.Mag.weak q20 q51 q417 q74 q11 _ (Tropic.spot_intro q20 q51 5 q11 95 rfl rfl) q35 _ (Tropic.spot_intro q20 q51 19 q35 95 rfl rfl) (Classical.byContradiction q542) q441 (Tropic.Mag.twoMark q20 q417)) _
     (@Tropic.Mag.weak q20 q51 q417 q74 _ _ q126 q30 _ (Tropic.spot_intro q20 q51 10 q30 95 rfl rfl) q238 q130 (Tropic.Mag.twoMark q20 q417)))) :); have q547 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q456 _ q545) _ q546 :);
     have q548 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q20 q51 12 _ 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 2 q8 95 rfl rfl) q85 q373 _ (Tropic.Mag.plus _ _ _ _ q455 _ q547) (@Tropic.checked q20 q51 _ 95 rfl rfl) :);
     have q549 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q548 q508) q510 :); have q550 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q549 q513) q515 :); have q553 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q550 q517) q552 :); (Tropic.Mag.finish _ _ q553 :) :); have q555 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q20 q51 42 q15 95 rfl rfl) q554 :); have q559 := (fun
     (q413 : ¬Tropic.Promo q20 true q6 q16) => have q556 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q20 q51 1 q16 95 rfl rfl) q413 :); have q557 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 95 42))) q555 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 1))) q556 :); (Tropic.Lin.finish q20 q51 true q6 true (Tropic.Pack.spot (Nat.pow 95 40)) (Tropic.spot_intro q20 q51 40 q6 95 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 39)) (Tropic.Pack.spot (Nat.pow 95 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 40)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 95 1)) (Tropic.Pack.spot (Nat.pow 95 42))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 8))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 39)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 95 42))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 1))))) (Tropic.Lin.plus _ _ _ _ _ q415 _ q557) 0 (@Tropic.checked q20 q51 _ 95 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q292) :) :);
     have q560 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q559) :); have q564 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q20 q51 q385 _ q443) _ (@Tropic.Mag.ofUnit q20 q51 q385 _ (@Tropic.Mag.ofMul q20 q51 q14 _
     (Tropic.spot_intro q20 q51 41 q14 95 rfl rfl) _ _ q162 q15 _ (Tropic.spot_intro q20 q51 42 q15 95 rfl rfl) rfl (@Tropic.Step.prod_nz q20 q14 _ q15 rfl q442 q345))) :); have q575 := (Tropic.Mag.weak _ _ _ q74 _ _
     (Tropic.spot_intro q20 q51 30 q28 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 40 q6 95 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q292) q295 (Tropic.Mag.twoMark q20 q385) :); have q576 := (Tropic.Mag.plus _ _ _ _ q573 _
     (Tropic.Mag.plus _ _ _ _ q574 _ q575) :); have q577 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q570 _ q572) _ q576 :); have q589 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q20 q51 q385 _ (@Tropic.Mag.times q20 q51 q385 _
     (@Tropic.Mag.ofUnit q20 q51 q385 _ q69) 3) _ (@Tropic.Mag.plus q20 q51 q385 _ q392 _ q394)) _ q397 :); have q590 := (Tropic.Mag.plus _ _ _ _ q564 _ (@Tropic.Mag.plus q20 q51 q385 _ (@Tropic.Mag.marked q20 q51 q385 q43 _
     (@Tropic.spot_intro q20 q51 43 _ 95 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q388)) _ (@Tropic.Mag.weak q20 q51 q385 q74 q43 _ (Tropic.spot_intro q20 q51 44 q43 95 rfl rfl) _ _ (@Tropic.spot_intro q20 q51 43 _ 95 rfl rfl)
     (Tropic.Step.cost_lb q20 q43) (Tropic.Step.cmp_z _ _ _ _ q447) (Tropic.Mag.twoMark q20 q385))) :); have q591 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q20 q51 q385 _ (@Tropic.Mag.ofUnit q20 q51 q385 _
     (@Tropic.Mag.ofMul q20 q51 q47 _ (Tropic.spot_intro q20 q51 56 q47 95 rfl rfl) _ _ q162 q6 _ (Tropic.spot_intro q20 q51 40 q6 95 rfl rfl) rfl q405)) _ (@Tropic.Mag.plus q20 q51 q385 _ q410 _ q412)) _ q590 :); have q612 := (fun
     (q588 : Tropic.Cmp q20 q74 q13 q15) => have q594 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q20 q51 q385 _ (@Tropic.Mag.weak q20 q51 q385 q74 q9 _ (Tropic.spot_intro q20 q51 37 q9 95 rfl rfl) q29 _
     (Tropic.spot_intro q20 q51 3 q29 95 rfl rfl) (Classical.byContradiction q487) (Tropic.Step.cmp_link _ q74 _ _ q437 q87) (Tropic.Mag.twoMark q20 q385)) _ (@Tropic.Mag.weak q20 q51 q385 q74 _ _ q162 q34 _
     (Tropic.spot_intro q20 q51 17 q34 95 rfl rfl) (Classical.byContradiction q341) q345 (Tropic.Mag.twoMark q20 q385))) _ (@Tropic.Mag.plus q20 q51 q385 _ (@Tropic.Mag.weak q20 q51 q385 q74 q33 _
     (Tropic.spot_intro q20 q51 16 q33 95 rfl rfl) q30 _ (Tropic.spot_intro q20 q51 10 q30 95 rfl rfl) (Classical.byContradiction q227) q139 (Tropic.Mag.twoMark q20 q385)) _ (@Tropic.Mag.weak q20 q51 q385 q74 q13 _
     (Tropic.spot_intro q20 q51 8 q13 95 rfl rfl) q15 _ (Tropic.spot_intro q20 q51 42 q15 95 rfl rfl) q588 (@Tropic.Step.cmp_link q20 q74 q6 q13 (Classical.byContradiction q404) q405) (Tropic.Mag.twoMark q20 q385))) :);
     have q595 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q20 q51 q385 _ q575 _ (@Tropic.Mag.plus q20 q51 q385 _ q586 _ (@Tropic.Mag.strong q20 q51 q385 q74 q31 _ (Tropic.spot_intro q20 q51 14 q31 95 rfl rfl) q43 _
     (Tropic.spot_intro q20 q51 44 q43 95 rfl rfl) q477 q133))) _ q594 :); have q596 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q589 _ q591) _ (Tropic.Mag.plus _ _ _ _ q593 _ q595) :); have q597 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q20 q51 12 _ 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 2 q8 95 rfl rfl) q85 q373 _ q596 (@Tropic.checked q20 q51 _ 95 rfl rfl) :); have q602 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q597 q599) q601 :); have q608 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q602 q603) q607 :); have q611 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q608 q610)
     (@Tropic.Mag.forceOut q20 q51 q385 q57 q22 _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) q30 _ (Tropic.spot_intro q20 q51 10 q30 95 rfl rfl) q105 q60 _ (@Tropic.Mag.plus q20 q51 q385 _ (Tropic.Mag.ofUnit _ _ q385 _ q69) _ q567)
     (@Tropic.checked q20 q51 _ 95 rfl rfl)) :); (Tropic.Mag.finish _ _ q611 :) :); have q613 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q20 q51 42 q15 95 rfl rfl) q612 :); have q617 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q404) q405 :); have q619 := (fun (q587 : ¬Tropic.Cmp q20 q74 q13 q16) => have q614 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q20 q51 1 q16 95 rfl rfl) q587 :);
     have q615 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 42))) q613 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 1))) q614 :); have q616 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q20 q51 _ q13 _
     (@Tropic.Lin.radd q20 q51 q16 _ (Tropic.spot_intro q20 q51 1 q16 95 rfl rfl) q15 _ (Tropic.spot_intro q20 q51 42 q15 95 rfl rfl) q13 _ (Tropic.spot_intro q20 q51 8 q13 95 rfl rfl) (@Tropic.Op.subRow q20 q13 q15))) _ q615 :);
     (Tropic.Lin.finish q20 q51 false q13 true (Tropic.Pack.spot (Nat.pow 95 8)) (Tropic.spot_intro q20 q51 8 q13 95 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 1)) (Tropic.Pack.spot
     (Nat.pow 95 42))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 42))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 1))))) q616 0
     (@Tropic.checked q20 q51 _ 95 rfl rfl) q617 :) :); have q620 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q51 8 q13 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 1 q16 95 rfl rfl) (Classical.byContradiction q619) q617
     (Tropic.Mag.twoMark q20 q385) :); have q656 := (fun (q279 : Tropic.Promo q20 true q16 q24) => have q561 := (Tropic.Step.cmp_link _ q74 _ _ (Tropic.Step.promo_cmp _ _ _ _ q279) (Tropic.Step.cmp_link _ q74 _ _ q560 q405) :);
     have q562 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q51 31 q24 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) (@Scale.R.mod q4 q17) q561 q391 :); have q563 := (Tropic.Mag.plus _ _ _ _ q411 _
     (Tropic.Mag.plus _ _ _ _ q412 _ q562) :); have q568 := (Tropic.Mag.plus _ _ _ _ q563 _ (Tropic.Mag.plus _ _ _ _ q564 _ q567) :); have q569 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q396 _ q397) _ q568 :); have q628 := (fun
     (q369 : Tropic.Promo q20 true q28 q15) => have q621 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q586 _ q620) _ (@Tropic.Mag.plus q20 q51 q385 _ (@Tropic.Mag.weak q20 q51 q385 q74 q28 _
     (Tropic.spot_intro q20 q51 30 q28 95 rfl rfl) q15 _ (Tropic.spot_intro q20 q51 42 q15 95 rfl rfl) (@Tropic.Step.promo_cmp q20 q28 q15 _ q369) q295 (Tropic.Mag.twoMark q20 q385)) _ (@Tropic.Mag.weak q20 q51 q385 q74 q9 _
     (Tropic.spot_intro q20 q51 37 q9 95 rfl rfl) q29 _ (Tropic.spot_intro q20 q51 3 q29 95 rfl rfl) (Classical.byContradiction q487) (Tropic.Step.cmp_link _ q74 _ _ q437 q87) (Tropic.Mag.twoMark q20 q385))) :);
     have q622 := (Tropic.Mag.plus _ _ _ _ q621 _ (@Tropic.Mag.plus q20 q51 q385 _ (@Tropic.Mag.plus q20 q51 q385 _ (@Tropic.Mag.weak q20 q51 q385 q74 _ _ q162 q34 _ (Tropic.spot_intro q20 q51 17 q34 95 rfl rfl)
     (Classical.byContradiction q341) q345 (Tropic.Mag.twoMark q20 q385)) _ (@Tropic.Mag.weak q20 q51 q385 q74 q33 _ (Tropic.spot_intro q20 q51 16 q33 95 rfl rfl) q30 _ (Tropic.spot_intro q20 q51 10 q30 95 rfl rfl)
     (Classical.byContradiction q227) q139 (Tropic.Mag.twoMark q20 q385))) _ (@Tropic.Mag.plus q20 q51 q385 _ (@Tropic.Mag.weak q20 q51 q385 q74 q16 _ (Tropic.spot_intro q20 q51 1 q16 95 rfl rfl) q24 _
     (Tropic.spot_intro q20 q51 31 q24 95 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q279) (Tropic.Step.cmp_link _ q74 _ _ q560 q405) (Tropic.Mag.twoMark q20 q385)) _ (@Tropic.Mag.weak q20 q51 q385 q74 q31 _
     (Tropic.spot_intro q20 q51 14 q31 95 rfl rfl) _ _ q142 (Classical.byContradiction q253) q133 (Tropic.Mag.twoMark q20 q385)))) :); have q623 := (Tropic.Mag.plus _ _ _ _ q569 _ (Tropic.Mag.plus _ _ _ _ q577 _ q622) :);
     have q624 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q20 q51 12 _ 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 2 q8 95 rfl rfl) q85 q373 _ q623 (@Tropic.checked q20 q51 _ 95 rfl rfl) :);
     have q625 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q624 q599) q601 :); have q626 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q625 q603) q607 :); have q627 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q626 q610) (@Tropic.Mag.forceOut q20 q51 q385 q57 q22 _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) q30 _ (Tropic.spot_intro q20 q51 10 q30 95 rfl rfl) q105 q60 _ (@Tropic.Mag.plus q20 q51 q385 _
     (Tropic.Mag.ofUnit _ _ q385 _ q69) _ q567) (@Tropic.checked q20 q51 _ 95 rfl rfl)) :); (Tropic.Mag.finish _ _ q627 :) :); have q629 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q20 q51 42 q15 95 rfl rfl) q628 :);
     have q637 := (fun (q283 : ¬Tropic.Promo q20 true q28 q25) => have q630 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q20 q51 29 q25 95 rfl rfl) q283 :); have q631 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 95 42))) q629 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 29))) q630 :); have q632 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 95 61)) q368 _ q631 :); (Tropic.Lin.finish q20 q51 true q28 true
     (Tropic.Pack.spot (Nat.pow 95 30)) (Tropic.spot_intro q20 q51 30 q28 95 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 95 30)) (Tropic.Pack.spot (Nat.pow 95 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 32))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 39)) (Tropic.Pack.spot (Nat.pow 95 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 95 40))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 61)) (Tropic.Pack.spot (Nat.pow 95 32))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 95 40))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 1)) (Tropic.Pack.spot (Nat.pow 95 42))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 8)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 95 29)) (Tropic.Pack.spot (Nat.pow 95 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 1))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 39)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 61))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 42))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 29)))))) (Tropic.Lin.plus _ _ _ _ _ q288 _ q632) 0 (@Tropic.checked q20 q51 _ 95 rfl rfl) q635 :) :);
     have q638 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q637) :); have q640 := (fun (q282 : ¬Tropic.Cmp q20 q21 q22 q25) => have q639 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q51 29 q25 95 rfl rfl) _ _
     (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) q282 (Tropic.Step.cmp_link _ q74 _ _ q638 q295) _ (@Tropic.Mag.plus q20 q51 q21 _ q364 _ (@Tropic.Mag.weak q20 q51 q21 q74 q28 _ (Tropic.spot_intro q20 q51 30 q28 95 rfl rfl) q25 _
     (Tropic.spot_intro q20 q51 29 q25 95 rfl rfl) q638 q295 (Tropic.Mag.twoMark q20 q21))) (@Tropic.checked q20 q51 _ 95 rfl rfl) :); (Tropic.Mag.finish _ _ q639 :) :); have q642 := (fun (q281 : Tropic.Cmp q20 q21 q16 q22) => @Iff.mp _
     (¬Tropic.Cmp q20 q21 q22 q25) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q4 q16) q281) (Classical.byContradiction q640) :); have q647 := (fun (q280 : Tropic.Cmp q20 q74 q24 q27) =>
     have q645 := (Tropic.Mag.plus _ _ _ _ q644 _ (@Tropic.Mag.plus q20 q51 q21 _ (@Tropic.Mag.weak q20 q51 q21 q74 q16 _ (Tropic.spot_intro q20 q51 1 q16 95 rfl rfl) q24 _ (Tropic.spot_intro q20 q51 31 q24 95 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q279) (Tropic.Step.cmp_link _ q74 _ _ q560 q405) (Tropic.Mag.twoMark q20 q21)) _ (@Tropic.Mag.weak q20 q51 q21 q74 q24 _ (Tropic.spot_intro q20 q51 31 q24 95 rfl rfl) q27 _
     (Tropic.spot_intro q20 q51 32 q27 95 rfl rfl) q280 q561 (Tropic.Mag.twoMark q20 q21))) :); have q646 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _
     (Tropic.spot_intro q20 q51 1 q16 95 rfl rfl) q642 q60 _ q645 (@Tropic.checked q20 q51 _ 95 rfl rfl) :); (Tropic.Mag.finish _ _ q646 :) :); have q648 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q20 q51 32 q27 95 rfl rfl) q647 :); have q653 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 32))) q648 (Tropic.Pack.spot (Nat.pow 95 30)) q652 :); have q654 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q20 q51 _ q24 _ (Tropic.Lin.rzNeg _ _ _ q52)) _ q653 :); (Tropic.Lin.finish q20 q51 true q24 true (Tropic.Pack.spot (Nat.pow 95 31)) (Tropic.spot_intro q20 q51 31 q24 95 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 30)) (Tropic.Pack.spot (Nat.pow 95 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 32))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 32)))
     (Tropic.Pack.spot (Nat.pow 95 30)))) q654 0 (@Tropic.checked q20 q51 _ 95 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q279) :) :); have q657 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q20 q51 31 q24 95 rfl rfl) q656 :);
     have q661 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q559) :); have q663 := (fun (q278 : ¬Tropic.Promo q20 true q16 q25) => have q658 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q20 q51 29 q25 95 rfl rfl) q278 :); have q659 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 31))) q657 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 29))) q658 :);
     have q660 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q20 q51 _ q16 _ q53) _ q659 :); (Tropic.Lin.finish q20 q51 true q16 true (Tropic.Pack.spot (Nat.pow 95 1)) (Tropic.spot_intro q20 q51 1 q16 95 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 29)) (Tropic.Pack.spot (Nat.pow 95 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 31)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 29))))) q660 0 (@Tropic.checked q20 q51 _ 95 rfl rfl) q661 :) :); have q664 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q663) :);
     have q665 := (Tropic.Step.cmp_link _ q74 _ _ q664 (Tropic.Step.cmp_link _ q74 _ _ q560 q405) :); have q673 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q20 q51 q666 _ (@Tropic.Mag.ofUnit q20 q51 q666 _
     (Tropic.Mag.negUnit _ _ _ q301)) _ (@Tropic.Mag.weak q20 q51 q666 q37 q45 _ (Tropic.spot_intro q20 q51 54 q45 95 rfl rfl) q22 _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) he q300 (@Tropic.Mag.rightMark q20 q666 q21 q37 q669))) _
     (@Tropic.Mag.plus q20 q51 q666 _ (@Tropic.Mag.ofUnit q20 q51 q666 _ q310) _ (@Tropic.Mag.ofUnit q20 q51 q666 _ q316)) :); have q674 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q20 q51 q666 _ (@Tropic.Mag.negUnit q20 q51 _
     (@Tropic.Mag.ofMul q20 q51 q12 _ (Tropic.spot_intro q20 q51 6 q12 95 rfl rfl) _ _ q162 q13 _ (Tropic.spot_intro q20 q51 8 q13 95 rfl rfl) rfl q617))) _ (@Tropic.Mag.ofUnit q20 q51 q666 _ q443) :); have q675 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q20 q51 q666 _ (@Tropic.Mag.ofUnit q20 q51 q666 _ (@Tropic.Mag.ofMul q20 q51 q47 _ (Tropic.spot_intro q20 q51 56 q47 95 rfl rfl) _ _ q162 q6 _ (Tropic.spot_intro q20 q51 40 q6 95 rfl rfl) rfl q405)) _
     (@Tropic.Mag.ofUnit q20 q51 q666 _ (Tropic.Mag.negUnit _ _ _ q409))) _ q674 :); have q677 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q20 q51 q666 _ (@Tropic.Mag.ofMul q20 q51 q14 _
     (Tropic.spot_intro q20 q51 41 q14 95 rfl rfl) _ _ q162 q15 _ (Tropic.spot_intro q20 q51 42 q15 95 rfl rfl) rfl (@Tropic.Step.prod_nz q20 q14 _ q15 rfl q442 q345))) _ q676 :); have q680 := (Tropic.Mag.plus _ _ _ _ q675 _
     (Tropic.Mag.plus _ _ _ _ q677 _ q679) :); have q681 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q672 _ q673) _ q680 :); have q686 := (Tropic.Mag.weak _ _ _ q74 _ _ (Tropic.spot_intro q20 q51 30 q28 95 rfl rfl) _ _
     (Tropic.spot_intro q20 q51 40 q6 95 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q292) q295 (Tropic.Mag.twoMark q20 q666) :); have q687 := (Tropic.Mag.plus _ _ _ _ q684 _ (Tropic.Mag.plus _ _ _ _ q685 _ q686) :); have q719 := (fun
     (q277 : ¬Tropic.Cmp q20 q21 q22 q25) => have q692 := (fun (q690 : Tropic.Promo q20 true q28 q25) => have q691 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q51 29 q25 95 rfl rfl) _ _
     (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) q277 q665 _ (@Tropic.Mag.plus q20 q51 q21 _ q364 _ (@Tropic.Mag.weak q20 q51 q21 q74 q28 _ (Tropic.spot_intro q20 q51 30 q28 95 rfl rfl) q25 _ (Tropic.spot_intro q20 q51 29 q25 95 rfl rfl)
     (@Tropic.Step.promo_cmp q20 q28 q25 _ q690) q295 (Tropic.Mag.twoMark q20 q21))) (@Tropic.checked q20 q51 _ 95 rfl rfl) :); (Tropic.Mag.finish _ _ q691 :) :); have q693 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q20 q51 29 q25 95 rfl rfl) q692 :); have q697 := (fun (q688 : ¬Tropic.Promo q20 true q28 q15) => have q689 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q20 q51 42 q15 95 rfl rfl) q688 :);
     have q694 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 42))) q689 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 29))) q693 :); have q695 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 95 61)) q368 _ q694 :); (Tropic.Lin.finish q20 q51 true q28 true (Tropic.Pack.spot (Nat.pow 95 30)) (Tropic.spot_intro q20 q51 30 q28 95 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 30)) (Tropic.Pack.spot (Nat.pow 95 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 32))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 95 39)) (Tropic.Pack.spot (Nat.pow 95 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 40))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 61)) (Tropic.Pack.spot
     (Nat.pow 95 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 40))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 1)) (Tropic.Pack.spot (Nat.pow 95 42))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 95 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 29)) (Tropic.Pack.spot (Nat.pow 95 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 1))))))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 95 39)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 61)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 42))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 29))))))
     (Tropic.Lin.plus _ _ _ _ _ q288 _ q695) 0 (@Tropic.checked q20 q51 _ 95 rfl rfl) q635 :) :); have q698 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q697) :); have q699 := (Tropic.Mag.weak _ _ _ q74 _ _
     (Tropic.spot_intro q20 q51 30 q28 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 42 q15 95 rfl rfl) q698 q295 (Tropic.Mag.twoMark q20 q666) :); have q701 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q20 q51 q666 _
     (@Tropic.Mag.weak q20 q51 q666 q74 _ _ q126 q10 _ (Tropic.spot_intro q20 q51 4 q10 95 rfl rfl) q585 q130 (Tropic.Mag.twoMark q20 q666)) _ (@Tropic.Mag.weak q20 q51 q666 q74 q13 _ (Tropic.spot_intro q20 q51 8 q13 95 rfl rfl) q16 _
     (Tropic.spot_intro q20 q51 1 q16 95 rfl rfl) (Classical.byContradiction q619) q617 (Tropic.Mag.twoMark q20 q666))) _ (Tropic.Mag.plus _ _ _ _ q699 _ q700) :); have q702 := (Tropic.Mag.plus _ _ _ _ q701 _
     (@Tropic.Mag.plus q20 q51 q666 _ (@Tropic.Mag.plus q20 q51 q666 _ (@Tropic.Mag.weak q20 q51 q666 q74 _ _ q162 q34 _ (Tropic.spot_intro q20 q51 17 q34 95 rfl rfl) (Classical.byContradiction q341) q345 (Tropic.Mag.twoMark q20 q666)) _
     (@Tropic.Mag.weak q20 q51 q666 q74 q33 _ (Tropic.spot_intro q20 q51 16 q33 95 rfl rfl) q30 _ (Tropic.spot_intro q20 q51 10 q30 95 rfl rfl) (Classical.byContradiction q227) q139 (Tropic.Mag.twoMark q20 q666))) _
     (@Tropic.Mag.plus q20 q51 q666 _ (@Tropic.Mag.weak q20 q51 q666 q74 q16 _ (Tropic.spot_intro q20 q51 1 q16 95 rfl rfl) q25 _ (Tropic.spot_intro q20 q51 29 q25 95 rfl rfl) q664 (Tropic.Step.cmp_link _ q74 _ _ q560 q405)
     (Tropic.Mag.twoMark q20 q666)) _ (@Tropic.Mag.weak q20 q51 q666 q74 q31 _ (Tropic.spot_intro q20 q51 14 q31 95 rfl rfl) _ _ q142 (Classical.byContradiction q253) q133 (Tropic.Mag.twoMark q20 q666)))) :);
     have q703 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q683 _ q687) _ q702 :); have q704 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q51 29 q25 95 rfl rfl) _ _
     (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) q277 q665 _ (Tropic.Mag.plus _ _ _ _ q681 _ q703) (@Tropic.checked q20 q51 _ 95 rfl rfl) :); have q709 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q704 q706) q708 :);
     have q713 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q709 q710) q712 :); have q718 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q713 q715) q717 :); (Tropic.Mag.finish _ _ q718 :) :); have q721 := (fun
     (q276 : Tropic.Cmp q20 q21 q16 q22) => @Iff.mp _ (¬Tropic.Cmp q20 q21 q22 q25) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q4 q16) q276) (Classical.byContradiction q719) :); have q722 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q20 q51 q21 _ (@Tropic.Mag.ofUnit q20 q51 q21 _ q409) _ (@Tropic.Mag.ofUnit q20 q51 q21 _ (@Tropic.Mag.ofMul q20 q51 q12 _ (Tropic.spot_intro q20 q51 6 q12 95 rfl rfl) _ _ q162 q13 _
     (Tropic.spot_intro q20 q51 8 q13 95 rfl rfl) rfl q617))) _ (@Tropic.Mag.plus q20 q51 q21 _ (@Tropic.Mag.weak q20 q51 q21 q21 q6 _ (Tropic.spot_intro q20 q51 40 q6 95 rfl rfl) q22 _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl)
     (Classical.byContradiction q352) q405 (Tropic.Mag.rootMark q20 q21)) _ (@Tropic.Mag.ofUnit q20 q51 q21 _ (@Tropic.Mag.negUnit q20 q51 _ q443))) :); have q723 := (Tropic.Mag.ofUnit _ _ q21 _ (@Tropic.Mag.negUnit q20 q51 _
     (@Tropic.Mag.ofMul q20 q51 q14 _ (Tropic.spot_intro q20 q51 41 q14 95 rfl rfl) _ _ q162 q15 _ (Tropic.spot_intro q20 q51 42 q15 95 rfl rfl) rfl (@Tropic.Step.prod_nz q20 q14 _ q15 rfl q442 q345))) :); have q729 := (fun
     (q727 : Tropic.Good q20 true true q15) => Tropic.Step.prod_nz q20 q14 (Slot.nu s) q15 rfl q442 q345 (Tropic.Step.sign_zero _ _ q536 q727) :); have q768 := (fun (q724 : Tropic.Cmp q20 q74 q6 q15) =>
     have q730 := (Tropic.Step.promo_cmp _ _ _ _ (Tropic.Step.promo_intro _ _ _ _ q724 q729) :); have q731 := (Tropic.Mag.weak _ _ _ q74 _ _ (Tropic.spot_intro q20 q51 40 q6 95 rfl rfl) _ _
     (Tropic.spot_intro q20 q51 42 q15 95 rfl rfl) q730 q405 (Tropic.Mag.twoMark q20 q417) :); have q739 := (fun (q736 : Tropic.Good q20 true true (Slot.nu s)) => have q737 := (Tropic.Step.prod_sign q20 q14
     (Slot.nu s) q15 rfl false true q497 q736 :); (Tropic.Step.promo_sign _ _ _ _ (Tropic.Step.promo_intro _ _ _ _ q724 q729) q737 :) :); have q741 := (fun (q732 : ¬Tropic.Cmp q20 q74 (Slot.nu s) q34) =>
     have q733 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q20 q51 17 q34 95 rfl rfl) q732 :); have q734 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 17))) q733 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 95 38))) q167 :); have q735 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q20 q51 _ _ _ (@Tropic.Lin.radd q20 q51 _ _ q165 q34 _ (Tropic.spot_intro q20 q51 17 q34 95 rfl rfl) _ _ q162
     (@Tropic.Op.subRow q20 _ q34))) _ q734 :); (Tropic.Lin.finish q20 q51 true (Slot.nu s) true (Tropic.Pack.spot (Nat.pow 95 7)) q162 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 38))
     (Tropic.Pack.spot (Nat.pow 95 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 38))))) q735 0
     (@Tropic.checked q20 q51 _ 95 rfl rfl) q739 :) :); have q742 := (Tropic.Mag.weak _ _ _ _ _ _ q162 _ _ (Tropic.spot_intro q20 q51 17 q34 95 rfl rfl) (Classical.byContradiction q741) q345 (Tropic.Mag.twoMark q20 q417) :);
     have q743 := (Tropic.Mag.plus _ _ _ _ q731 _ (Tropic.Mag.plus _ _ _ _ q488 _ q742) :); have q750 := (fun (q726 : Tropic.Cmp q20 q74 q11 q42) => have q744 := (Tropic.Mag.plus _ _ _ _ q743 _ (@Tropic.Mag.plus q20 q51 q417 _
     (@Tropic.Mag.weak q20 q51 q417 q74 q33 _ (Tropic.spot_intro q20 q51 16 q33 95 rfl rfl) q30 _ (Tropic.spot_intro q20 q51 10 q30 95 rfl rfl) (Classical.byContradiction q227) q139 (Tropic.Mag.twoMark q20 q417)) _
     (@Tropic.Mag.plus q20 q51 q417 _ (@Tropic.Mag.weak q20 q51 q417 q74 q11 _ (Tropic.spot_intro q20 q51 5 q11 95 rfl rfl) q42 _ (Tropic.spot_intro q20 q51 36 q42 95 rfl rfl) q726 q441 (Tropic.Mag.twoMark q20 q417)) _
     (@Tropic.Mag.weak q20 q51 q417 q74 _ _ q126 q30 _ (Tropic.spot_intro q20 q51 10 q30 95 rfl rfl) q238 q130 (Tropic.Mag.twoMark q20 q417)))) :); have q745 := (Tropic.Mag.plus _ _ _ _ q465 _ (Tropic.Mag.plus _ _ _ _ q480 _ q744) :);
     have q746 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q20 q51 12 _ 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 2 q8 95 rfl rfl) q85 q373 _ q745 (@Tropic.checked q20 q51 _ 95 rfl rfl) :);
     have q747 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q746 q508) q510 :); have q748 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q747 q513) q515 :); have q749 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q748 q517) q518 :); (Tropic.Mag.finish _ _ q749 :) :); have q751 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q20 q51 36 q42 95 rfl rfl) q750 :); have q752 := (Tropic.Lin.times _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 36))) q751 2 :); have q758 := (fun (q725 : ¬Tropic.Cmp q20 q74 q11 q35) => have q753 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q20 q51 19 q35 95 rfl rfl) q725 :);
     have q754 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 19))) q753 2 :); have q755 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 51)))
     (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q523 q524) _ (Tropic.Lin.plus _ _ _ _ _ q754 _ q529) :); have q756 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q460 _ q752) _ q755 :); (Tropic.Lin.finish q20 q51 true q11 true
     (Tropic.Pack.spot (Nat.pow 95 5)) (Tropic.spot_intro q20 q51 5 q11 95 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 95 48)) (Tropic.Pack.spot (Nat.pow 95 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 49)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 50)) 1) (Tropic.Pack.swap
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 49)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 51)) (Tropic.Pack.spot (Nat.pow 95 50))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 95 5)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 52)) (Tropic.Pack.spot (Nat.pow 95 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 48)))) 2))) (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 36))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 51))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 19))) 2)
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 52))) 2)))) q756 0 (@Tropic.checked q20 q51 _ 95 rfl rfl) q540 :) :); have q759 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q758) q441 :);
     have q760 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q51 19 q35 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) (Params.mod_rd q2) q759 (@Tropic.Mag.rightMark q20 q417 _ q57 (Tropic.Mag.rootMark q20 q417)) :);
     have q761 := (Tropic.Mag.plus _ _ _ _ q760 _ (Tropic.Mag.plus _ _ _ _ q466 _ q478) :); have q762 := (Tropic.Mag.plus _ _ _ _ q743 _ (@Tropic.Mag.plus q20 q51 q417 _ (@Tropic.Mag.weak q20 q51 q417 q74 q33 _
     (Tropic.spot_intro q20 q51 16 q33 95 rfl rfl) q30 _ (Tropic.spot_intro q20 q51 10 q30 95 rfl rfl) (Classical.byContradiction q227) q139 (Tropic.Mag.twoMark q20 q417)) _ (@Tropic.Mag.plus q20 q51 q417 _
     (@Tropic.Mag.weak q20 q51 q417 q74 q11 _ (Tropic.spot_intro q20 q51 5 q11 95 rfl rfl) q35 _ (Tropic.spot_intro q20 q51 19 q35 95 rfl rfl) (Classical.byContradiction q758) q441 (Tropic.Mag.twoMark q20 q417)) _
     (@Tropic.Mag.weak q20 q51 q417 q74 _ _ q126 q30 _ (Tropic.spot_intro q20 q51 10 q30 95 rfl rfl) q238 q130 (Tropic.Mag.twoMark q20 q417)))) :); have q763 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q456 _ q761) _ q762 :);
     have q764 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q20 q51 12 _ 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 2 q8 95 rfl rfl) q85 q373 _ (Tropic.Mag.plus _ _ _ _ q455 _ q763) (@Tropic.checked q20 q51 _ 95 rfl rfl) :);
     have q765 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q764 q508) q510 :); have q766 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q765 q513) q515 :); have q767 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q766 q517) q552 :); (Tropic.Mag.finish _ _ q767 :) :); have q769 := (Tropic.Step.prod_nz q20 q14 (Slot.nu s) q15 rfl q442 q345 :); have q770 := (Tropic.Mag.strong _ _ q21 _ _ _
     (Tropic.spot_intro q20 q51 42 q15 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 40 q6 95 rfl rfl) q768 q769 :); have q779 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q20 q51 _ _ (@Tropic.Mag.ofMul q20 q51 q12 _
     (Tropic.spot_intro q20 q51 6 q12 95 rfl rfl) _ _ q162 q13 _ (Tropic.spot_intro q20 q51 8 q13 95 rfl rfl) rfl q617)) _ (Tropic.Mag.times _ _ _ _ q778 3) :); have q780 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q20 q51 _ _
     (@Tropic.Mag.ofUnit q20 q51 _ _ (Tropic.Mag.negUnit _ _ _ q69)) _ (@Tropic.Mag.ofUnit q20 q51 _ _ q409)) _ q779 :); have q784 := (Tropic.Mag.plus _ _ _ _ q780 _ (Tropic.Mag.plus _ _ _ _ q781 _ q783) :);
     have q794 := (Tropic.Lin.ofGood _ _ _ q16 false _ _ (Tropic.spot_intro q20 q51 42 q15 95 rfl rfl) q536 :); have q797 := (fun (q791 : ¬Tropic.Cmp q20 q74 q16 q13) => have q793 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q20 q51 8 q13 95 rfl rfl) q791 :); have q795 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 8))) q793 (Tropic.Pack.spot (Nat.pow 95 42)) q794 :); (Tropic.Lin.finish q20 q51 true q16 true
     (Tropic.Pack.spot (Nat.pow 95 1)) (Tropic.spot_intro q20 q51 1 q16 95 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 1)) (Tropic.Pack.spot (Nat.pow 95 42)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 8))) (Tropic.Pack.spot (Nat.pow 95 42)))) (Tropic.Lin.plus _ _ _ _ _ q792 _ q795) 0
     (@Tropic.checked q20 q51 _ 95 rfl rfl) q661 :) :); have q798 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q51 1 q16 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 8 q13 95 rfl rfl) (Classical.byContradiction q797)
     (Tropic.Step.cmp_link _ q74 _ _ q560 q405) (Tropic.Mag.twoMark q20 q774) :); have q829 := (Tropic.Mag.weak _ _ _ _ _ _ q162 _ _ (Tropic.spot_intro q20 q51 17 q34 95 rfl rfl) (Classical.byContradiction q341) q345
     (Tropic.Mag.twoMark q20 q774) :); have q836 := (fun (q773 : Tropic.Cmp q20 q74 q10 (Slot.t s)) => have q790 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q51 4 q10 95 rfl rfl) _ _ q126 q773
     (Tropic.Step.cmp_link _ q74 _ _ q585 q130) (Tropic.Mag.twoMark q20 q774) :); have q799 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q20 q51 q774 _ (@Tropic.Mag.times q20 q51 q774 _ (@Tropic.Mag.weak q20 q51 q774 q74 _ _ q126 q30 _
     (Tropic.spot_intro q20 q51 10 q30 95 rfl rfl) q238 q130 (Tropic.Mag.twoMark q20 q774)) 2) _ (@Tropic.Mag.weak q20 q51 q774 q74 q31 _ (Tropic.spot_intro q20 q51 14 q31 95 rfl rfl) _ _ q142 (Classical.byContradiction q253) q133
     (Tropic.Mag.twoMark q20 q774))) _ (Tropic.Mag.plus _ _ _ _ q790 _ q798) :); have q818 := (fun (q786 : Tropic.Cmp q20 q74 q11 q42) => have q800 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q20 q51 q774 _
     (@Tropic.Mag.plus q20 q51 q774 _ q782 _ (@Tropic.Mag.weak q20 q51 q774 q74 _ _ q162 q34 _ (Tropic.spot_intro q20 q51 17 q34 95 rfl rfl) (Classical.byContradiction q341) q345 (Tropic.Mag.twoMark q20 q774))) _
     (@Tropic.Mag.plus q20 q51 q774 _ (@Tropic.Mag.weak q20 q51 q774 q74 q33 _ (Tropic.spot_intro q20 q51 16 q33 95 rfl rfl) q30 _ (Tropic.spot_intro q20 q51 10 q30 95 rfl rfl) (Classical.byContradiction q227) q139
     (Tropic.Mag.twoMark q20 q774)) _ (@Tropic.Mag.weak q20 q51 q774 q74 q11 _ (Tropic.spot_intro q20 q51 5 q11 95 rfl rfl) q42 _ (Tropic.spot_intro q20 q51 36 q42 95 rfl rfl) q786 q441 (Tropic.Mag.twoMark q20 q774)))) _ q799 :);
     have q801 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q780 _ q789) _ q800 :); have q802 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _
     (Tropic.spot_intro q20 q51 1 q16 95 rfl rfl) q721 q60 _ q801 (@Tropic.checked q20 q51 _ 95 rfl rfl) :); have q807 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q802 q804) q806 :); have q812 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q807 q809) q811 :); have q817 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q812 q814) q816 :); (Tropic.Mag.finish _ _ q817 :) :); have q819 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q20 q51 36 q42 95 rfl rfl) q818 :); have q820 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 36))) q819 2 :); have q826 := (fun (q785 : ¬Tropic.Cmp q20 q74 q11 q35) =>
     have q821 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q20 q51 19 q35 95 rfl rfl) q785 :); have q822 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 19))) q821 2 :);
     have q823 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 51))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q523 q524) _ (Tropic.Lin.plus _ _ _ _ _ q822 _ q529) :); have q824 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q460 _ q820) _ q823 :); (Tropic.Lin.finish q20 q51 true q11 true (Tropic.Pack.spot (Nat.pow 95 5)) (Tropic.spot_intro q20 q51 5 q11 95 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 48)) (Tropic.Pack.spot (Nat.pow 95 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 49)))) 2) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 50)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 49)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 95 51)) (Tropic.Pack.spot (Nat.pow 95 50))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 5)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 52)) (Tropic.Pack.spot (Nat.pow 95 19)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 48)))) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 36))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 51))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 19))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 52))) 2)))) q824 0 (@Tropic.checked q20 q51 _ 95 rfl rfl) q540 :) :);
     have q827 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q826) q441 :); have q828 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q51 19 q35 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl)
     (Params.mod_rd q2) q827 (@Tropic.Mag.rightMark q20 q774 _ q57 (Tropic.Mag.rootMark q20 q774)) :); have q830 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q828 _ q829) _ (@Tropic.Mag.plus q20 q51 q774 _
     (@Tropic.Mag.weak q20 q51 q774 q74 q33 _ (Tropic.spot_intro q20 q51 16 q33 95 rfl rfl) q30 _ (Tropic.spot_intro q20 q51 10 q30 95 rfl rfl) (Classical.byContradiction q227) q139 (Tropic.Mag.twoMark q20 q774)) _
     (@Tropic.Mag.weak q20 q51 q774 q74 q11 _ (Tropic.spot_intro q20 q51 5 q11 95 rfl rfl) q35 _ (Tropic.spot_intro q20 q51 19 q35 95 rfl rfl) (Classical.byContradiction q826) q441 (Tropic.Mag.twoMark q20 q774))) :);
     have q831 := (Tropic.Mag.plus _ _ _ _ q784 _ (Tropic.Mag.plus _ _ _ _ q830 _ q799) :); have q832 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _
     (Tropic.spot_intro q20 q51 1 q16 95 rfl rfl) q721 q60 _ q831 (@Tropic.checked q20 q51 _ 95 rfl rfl) :); have q833 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q832 q804) q806 :); have q834 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q833 q809) q811 :); have q835 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q834 q814) q816 :); (Tropic.Mag.finish _ _ q835 :) :); have q842 := (fun (q772 : ¬Tropic.Cmp q20 q74 q10 q29) =>
     have q837 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q20 q51 3 q29 95 rfl rfl) q772 :); have q838 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 13)))
     (Tropic.Lin.ofSmall _ _ true _ true _ _ q126 q836) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 3))) q837 :); have q839 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q20 q51 _ q10 _ (@Tropic.Lin.rzPlus q20 q51 _
     (@Tropic.Lin.rzNeg q20 q51 _ q429) _ (@Tropic.Lin.radd q20 q51 _ _ q126 q9 _ (Tropic.spot_intro q20 q51 37 q9 95 rfl rfl) q10 _ (Tropic.spot_intro q20 q51 4 q10 95 rfl rfl) rfl))) _ q838 :); (Tropic.Lin.finish q20 q51 true q10 true
     (Tropic.Pack.spot (Nat.pow 95 4)) (Tropic.spot_intro q20 q51 4 q10 95 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 37)) 1) (Tropic.Pack.swap
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 3)) 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 13)) (Tropic.Pack.spot (Nat.pow 95 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 4)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 3))))) q839 0 (@Tropic.checked q20 q51 _ 95 rfl rfl) q840 :) :); have q843 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q20 q51 4 q10 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 3 q29 95 rfl rfl) (Classical.byContradiction q842) (Tropic.Step.cmp_link _ q74 _ _ q585 q130) (Tropic.Mag.twoMark q20 q21) :);
     have q844 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q51 1 q16 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 8 q13 95 rfl rfl) (Classical.byContradiction q797) (Tropic.Step.cmp_link _ q74 _ _ q560 q405)
     (Tropic.Mag.twoMark q20 q21) :); have q845 := (Tropic.Mag.plus _ _ _ _ q771 _ (Tropic.Mag.plus _ _ _ _ q843 _ q844) :); have q846 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q723 _ q770) _ q845 :);
     have q847 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 1 q16 95 rfl rfl) q721 q60 _ (Tropic.Mag.plus _ _ _ _ q722 _ q846) (@Tropic.checked q20 q51 _ 95 rfl rfl) :);
     (Tropic.Mag.finish _ _ q847 :) :); have q849 := (Tropic.Step.cmp_link _ q74 _ _ (Tropic.Step.promo_cmp _ _ _ _ q274) q643 :); have q850 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q51 40 q6 95 rfl rfl) _ _
     (Tropic.spot_intro q20 q51 30 q28 95 rfl rfl) q848 q849 _ (@Tropic.Mag.plus q20 q51 q74 _ (@Tropic.Mag.weak q20 q51 q74 q74 q28 _ (Tropic.spot_intro q20 q51 30 q28 95 rfl rfl) q27 _ (Tropic.spot_intro q20 q51 32 q27 95 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q55) q295 (Tropic.Mag.rootMark q20 q74)) _ (@Tropic.Mag.weak q20 q51 q74 q74 q27 _ (Tropic.spot_intro q20 q51 32 q27 95 rfl rfl) q6 _ (Tropic.spot_intro q20 q51 40 q6 95 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q274) q643 (Tropic.Mag.rootMark q20 q74))) (@Tropic.checked q20 q51 _ 95 rfl rfl) :); (Tropic.Mag.finish _ _ q850 :) :); have q852 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q20 q51 40 q6 95 rfl rfl) q851 :); have q856 := (fun (q272 : ¬Tropic.Promo q20 false q27 q48) => have q853 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q20 q51 61 q48 95 rfl rfl) q272 :);
     have q854 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 40))) q852 (Tropic.Pack.spot (Nat.pow 95 61)) q853 :); (Tropic.Lin.finish q20 q51 true q27 true (Tropic.Pack.spot (Nat.pow 95 32))
     (Tropic.spot_intro q20 q51 32 q27 95 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 61)) (Tropic.Pack.spot (Nat.pow 95 32))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 95 40))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 40))) (Tropic.Pack.spot (Nat.pow 95 61)))) (Tropic.Lin.plus _ _ _ _ _ q273 _ q854) 0 (@Tropic.checked q20 q51 _ 95 rfl rfl)
     (Tropic.Step.promo_sign _ _ _ _ q55) :) :); have q857 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q856) :); have q858 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q51 61 q48 95 rfl rfl) _ _
     (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) q271 (Tropic.Step.cmp_link _ q74 _ _ q857 q643) _ (@Tropic.Mag.plus q20 q51 q21 _ q364 _ (@Tropic.Mag.plus q20 q51 q21 _ (@Tropic.Mag.weak q20 q51 q21 q74 q28 _
     (Tropic.spot_intro q20 q51 30 q28 95 rfl rfl) q27 _ (Tropic.spot_intro q20 q51 32 q27 95 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q55) q295 (Tropic.Mag.twoMark q20 q21)) _ (@Tropic.Mag.weak q20 q51 q21 q74 q27 _
     (Tropic.spot_intro q20 q51 32 q27 95 rfl rfl) q48 _ (Tropic.spot_intro q20 q51 61 q48 95 rfl rfl) q857 q643 (Tropic.Mag.twoMark q20 q21)))) (@Tropic.checked q20 q51 _ 95 rfl rfl) :); (Tropic.Mag.finish _ _ q858 :) :);
     have q860 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q20 q51 32 q27 95 rfl rfl) q859 :); have q861 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q28 _ q54) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 95 32))) q860 :); have q864 := (Tropic.Mag.plus _ _ _ _ q863 _ (@Tropic.Mag.plus q20 q51 q417 _ q425 _ (@Tropic.Mag.times q20 q51 q417 _ (@Tropic.Mag.ofUnit q20 q51 q417 _ (Tropic.Mag.negUnit _ _ _ q393)) 2)) :);
     have q969 := (fun (q862 : Tropic.Promo q20 false q28 q16) => have q877 := (fun (q866 : ¬Tropic.Cmp q20 q74 q16 q15) => have q873 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q20 q51 42 q15 95 rfl rfl) q866 :);
     have q874 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 95 8)) q872 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 42))) q873 :); have q875 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q20 q51 _ q16 _
     (@Tropic.Lin.radd q20 q51 q16 _ (Tropic.spot_intro q20 q51 1 q16 95 rfl rfl) q15 _ (Tropic.spot_intro q20 q51 42 q15 95 rfl rfl) q13 _ (Tropic.spot_intro q20 q51 8 q13 95 rfl rfl) (@Tropic.Op.subRow q20 q13 q15))) _ q874 :);
     (Tropic.Lin.finish q20 q51 true q16 false (Tropic.Pack.spot (Nat.pow 95 1)) (Tropic.spot_intro q20 q51 1 q16 95 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 1)) (Tropic.Pack.spot
     (Nat.pow 95 42))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 42))))) q875 0 (@Tropic.checked q20 q51 _ 95 rfl rfl)
     (Tropic.Step.promo_sign _ _ _ _ q862) :) :); have q878 := (Tropic.Step.cmp_link _ q74 _ _ (Tropic.Step.promo_cmp _ _ _ _ q862) q295 :); have q881 := (fun (q865 : Tropic.Good q20 false false q11) =>
     have q879 := (Tropic.Step.prod_left q20 q14 (Slot.nu s) q15 rfl (Tropic.Step.prod_right q20 q9 q11 q14 rfl q865) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q877) q878 q879 :) :);
     have q882 := (Tropic.Step.prod_nz q20 q10 q11 q12 rfl (Tropic.Step.cmp_link _ q74 _ _ q585 q130) q881 :); have q883 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q20 q51 4 q10 95 rfl rfl) _ _
     (Tropic.spot_intro q20 q51 5 q11 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 6 q12 95 rfl rfl) rfl q882 :); have q884 := (Tropic.Mag.ofUnit _ _ q417 _ (Tropic.Mag.negUnit _ _ _ q883) :); have q888 := (fun
     (q885 : Tropic.Good q20 false false (Slot.nu s)) => have q886 := (Tropic.Step.prod_right q20 q14 (Slot.nu s) q15 rfl q885 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q877) q878 q886 :) :);
     have q889 := (Tropic.Step.prod_nz q20 q12 (Slot.nu s) q13 rfl q882 q888 :); have q890 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q20 q51 6 q12 95 rfl rfl) _ _ q162 _ _ (Tropic.spot_intro q20 q51 8 q13 95 rfl rfl) rfl q889 :);
     have q891 := (Tropic.Mag.ofUnit _ _ q417 _ (Tropic.Mag.negUnit _ _ _ q890) :); have q896 := (Tropic.Step.sign_cover _ _ (Tropic.Step.promo_sign _ _ _ _ q862) :); have q897 := (fun (q895 : Tropic.Promo q20 true q13 q16) =>
     Tropic.Step.promo_sign _ _ _ _ q895 q896 :); have q898 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q20 q51 1 q16 95 rfl rfl) q897 :); have q903 := (fun (q901 : Tropic.Good q20 true true q13) => Tropic.Step.prod_nz q20 q12
     (Slot.nu s) q13 rfl q882 q888 (Tropic.Step.sign_zero _ _ q871 q901) :); have q905 := (fun (q893 : ¬Tropic.Cmp q20 q74 q13 q15) => have q894 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q20 q51 42 q15 95 rfl rfl) q893 :); have q899 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 42))) q894 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 1))) q898 :);
     have q900 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q20 q51 _ q13 _ (@Tropic.Lin.radd q20 q51 q16 _ (Tropic.spot_intro q20 q51 1 q16 95 rfl rfl) q15 _ (Tropic.spot_intro q20 q51 42 q15 95 rfl rfl) q13 _
     (Tropic.spot_intro q20 q51 8 q13 95 rfl rfl) (@Tropic.Op.subRow q20 q13 q15))) _ q899 :); (Tropic.Lin.finish q20 q51 true q13 true (Tropic.Pack.spot (Nat.pow 95 8)) (Tropic.spot_intro q20 q51 8 q13 95 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 1)) (Tropic.Pack.spot (Nat.pow 95 42))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 42)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 1))))) q900 0 (@Tropic.checked q20 q51 _ 95 rfl rfl) q903 :) :); have q908 := (fun (q892 : Tropic.Good q20 false false q14) => have q906 := (Tropic.Step.prod_left q20 q14
     (Slot.nu s) q15 rfl q892 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q905) q889 q906 :) :); have q909 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q20 q51 37 q9 95 rfl rfl) _ _
     (Tropic.spot_intro q20 q51 5 q11 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 41 q14 95 rfl rfl) rfl q908 :); have q910 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q417 _ q909) 2 :); have q911 := (Tropic.Mag.plus _ _ _ _ q884 _
     (Tropic.Mag.plus _ _ _ _ q891 _ q910) :); have q912 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q20 q51 q417 _ (@Tropic.Mag.ofMul q20 q51 q14 _ (Tropic.spot_intro q20 q51 41 q14 95 rfl rfl) _ _ q162 q15 _
     (Tropic.spot_intro q20 q51 42 q15 95 rfl rfl) rfl (@Tropic.Step.cmp_link q20 q74 q13 q15 (Classical.byContradiction q905) q889))) 2 :); have q913 := (Tropic.Mag.plus _ _ _ _ q912 _ (@Tropic.Mag.plus q20 q51 q417 _ q449 _
     (@Tropic.Mag.weak q20 q51 q417 q74 q30 _ (Tropic.spot_intro q20 q51 10 q30 95 rfl rfl) _ _ (@Tropic.spot_intro q20 q51 9 _ 95 rfl rfl) (Tropic.Step.cost_lb q20 q30) (Tropic.Step.cmp_z _ _ _ _ q105) (Tropic.Mag.twoMark q20 q417))) :);
     have q915 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q864 _ q911) _ (Tropic.Mag.plus _ _ _ _ q913 _ q914) :); have q922 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q864 _ q911) _
     (Tropic.Mag.plus _ _ _ _ q913 _ q921) :); have q925 := (Tropic.Mag.plus _ _ _ _ q924 _ (@Tropic.Mag.plus q20 q51 q417 _ q916 _ (@Tropic.Mag.plus q20 q51 q417 _ (@Tropic.Mag.weak q20 q51 q417 q74 q28 _
     (Tropic.spot_intro q20 q51 30 q28 95 rfl rfl) q16 _ (Tropic.spot_intro q20 q51 1 q16 95 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q862) q295 (Tropic.Mag.twoMark q20 q417)) _ (@Tropic.Mag.weak q20 q51 q417 q74 _ _ q126 q10 _
     (Tropic.spot_intro q20 q51 4 q10 95 rfl rfl) q585 q130 (Tropic.Mag.twoMark q20 q417)))) :); have q933 := (fun (q930 : Tropic.Good q20 true true (Slot.nu s)) => have q931 := (Tropic.Step.prod_sign q20 q12
     (Slot.nu s) q13 rfl false true q870 q930 :); (Tropic.Step.prod_nz q20 q12 (Slot.nu s) q13 rfl q882 q888 (Tropic.Step.sign_zero _ _ q871 q931) :) :); have q935 := (fun (q926 : ¬Tropic.Cmp q20 q74 (Slot.nu s) q34) =>
     have q927 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q20 q51 17 q34 95 rfl rfl) q926 :); have q928 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 17))) q927 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 95 38))) q167 :); have q929 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q20 q51 _ _ _ (@Tropic.Lin.radd q20 q51 _ _ q165 q34 _ (Tropic.spot_intro q20 q51 17 q34 95 rfl rfl) _ _ q162
     (@Tropic.Op.subRow q20 _ q34))) _ q928 :); (Tropic.Lin.finish q20 q51 true (Slot.nu s) true (Tropic.Pack.spot (Nat.pow 95 7)) q162 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 38))
     (Tropic.Pack.spot (Nat.pow 95 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 38))))) q929 0
     (@Tropic.checked q20 q51 _ 95 rfl rfl) q933 :) :); have q936 := (Tropic.Mag.weak _ _ _ _ _ _ q162 _ _ (Tropic.spot_intro q20 q51 17 q34 95 rfl rfl) (Classical.byContradiction q935) q888 (Tropic.Mag.twoMark q20 q417) :);
     have q938 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q20 q51 q417 _ q488 2) _ (Tropic.Mag.plus _ _ _ _ q936 _ q937) :); have q945 := (fun (q920 : Tropic.Cmp q20 q74 q11 q42) => have q939 := (Tropic.Mag.plus _ _ _ _ q938 _
     (@Tropic.Mag.plus q20 q51 q417 _ (@Tropic.Mag.plus q20 q51 q417 _ (@Tropic.Mag.weak q20 q51 q417 q74 q11 _ (Tropic.spot_intro q20 q51 5 q11 95 rfl rfl) q42 _ (Tropic.spot_intro q20 q51 36 q42 95 rfl rfl) q920 q881
     (Tropic.Mag.twoMark q20 q417)) _ (@Tropic.Mag.weak q20 q51 q417 q74 q13 _ (Tropic.spot_intro q20 q51 8 q13 95 rfl rfl) q15 _ (Tropic.spot_intro q20 q51 42 q15 95 rfl rfl) (Classical.byContradiction q905) q889
     (Tropic.Mag.twoMark q20 q417))) _ (@Tropic.Mag.plus q20 q51 q417 _ (@Tropic.Mag.weak q20 q51 q417 q74 q31 _ (Tropic.spot_intro q20 q51 14 q31 95 rfl rfl) _ _ q142 (Classical.byContradiction q253) q133 (Tropic.Mag.twoMark q20 q417)) _
     (@Tropic.Mag.weak q20 q51 q417 q74 q16 _ (Tropic.spot_intro q20 q51 1 q16 95 rfl rfl) q15 _ (Tropic.spot_intro q20 q51 42 q15 95 rfl rfl) (Classical.byContradiction q877) q878 (Tropic.Mag.twoMark q20 q417)))) :);
     have q940 := (Tropic.Mag.plus _ _ _ _ q922 _ (Tropic.Mag.plus _ _ _ _ q925 _ q939) :); have q941 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q20 q51 12 _ 95 rfl rfl) _ _
     (Tropic.spot_intro q20 q51 2 q8 95 rfl rfl) q85 q373 _ q940 (@Tropic.checked q20 q51 _ 95 rfl rfl) :); have q942 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q941 q508) q510 :); have q943 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q942 q513) q515 :); have q944 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q943 q517) q552 :); (Tropic.Mag.finish _ _ q944 :) :); have q946 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q20 q51 36 q42 95 rfl rfl) q945 :); have q947 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 36))) q946 2 :); have q956 := (fun (q952 : Tropic.Good q20 true true q11) =>
     have q953 := (Tropic.Step.prod_sign q20 q10 q11 q12 rfl false true (Classical.byContradiction q869) q952 :); have q954 := (Tropic.Step.prod_sign q20 q12 (Slot.nu s) q13 rfl true false q953 (Classical.byContradiction q207) :);
     (Tropic.Step.prod_nz q20 q12 (Slot.nu s) q13 rfl q882 q888 (Tropic.Step.sign_zero _ _ q871 q954) :) :); have q958 := (fun (q919 : ¬Tropic.Cmp q20 q74 q11 q35) => have q948 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q20 q51 19 q35 95 rfl rfl) q919 :); have q949 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 19))) q948 2 :); have q950 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 95 51))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q523 q524) _ (Tropic.Lin.plus _ _ _ _ _ q949 _ q529) :); have q951 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q460 _ q947) _ q950 :);
     (Tropic.Lin.finish q20 q51 true q11 true (Tropic.Pack.spot (Nat.pow 95 5)) (Tropic.spot_intro q20 q51 5 q11 95 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 48)) (Tropic.Pack.spot (Nat.pow 95 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 49)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 95 50)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 49)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 51)) (Tropic.Pack.spot (Nat.pow 95 50)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 5)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 52)) (Tropic.Pack.spot (Nat.pow 95 19))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 95 48)))) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 36))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 51))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 95 19))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 52))) 2)))) q951 0 (@Tropic.checked q20 q51 _ 95 rfl rfl) q956 :) :); have q959 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q958) q881 :); have q960 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q51 19 q35 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) (Params.mod_rd q2) q959
     (@Tropic.Mag.rightMark q20 q417 _ q57 (Tropic.Mag.rootMark q20 q417)) :); have q961 := (Tropic.Mag.plus _ _ _ _ q960 _ (@Tropic.Mag.plus q20 q51 q417 _ (@Tropic.Mag.weak q20 q51 q417 q74 q28 _
     (Tropic.spot_intro q20 q51 30 q28 95 rfl rfl) q16 _ (Tropic.spot_intro q20 q51 1 q16 95 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q862) q295 (Tropic.Mag.twoMark q20 q417)) _ (@Tropic.Mag.weak q20 q51 q417 q74 _ _ q126 q10 _
     (Tropic.spot_intro q20 q51 4 q10 95 rfl rfl) q585 q130 (Tropic.Mag.twoMark q20 q417))) :); have q962 := (Tropic.Mag.plus _ _ _ _ q938 _ (@Tropic.Mag.plus q20 q51 q417 _ (@Tropic.Mag.plus q20 q51 q417 _
     (@Tropic.Mag.weak q20 q51 q417 q74 q11 _ (Tropic.spot_intro q20 q51 5 q11 95 rfl rfl) q35 _ (Tropic.spot_intro q20 q51 19 q35 95 rfl rfl) (Classical.byContradiction q958) q881 (Tropic.Mag.twoMark q20 q417)) _
     (@Tropic.Mag.weak q20 q51 q417 q74 q13 _ (Tropic.spot_intro q20 q51 8 q13 95 rfl rfl) q15 _ (Tropic.spot_intro q20 q51 42 q15 95 rfl rfl) (Classical.byContradiction q905) q889 (Tropic.Mag.twoMark q20 q417))) _
     (@Tropic.Mag.plus q20 q51 q417 _ (@Tropic.Mag.weak q20 q51 q417 q74 q31 _ (Tropic.spot_intro q20 q51 14 q31 95 rfl rfl) _ _ q142 (Classical.byContradiction q253) q133 (Tropic.Mag.twoMark q20 q417)) _
     (@Tropic.Mag.weak q20 q51 q417 q74 q16 _ (Tropic.spot_intro q20 q51 1 q16 95 rfl rfl) q15 _ (Tropic.spot_intro q20 q51 42 q15 95 rfl rfl) (Classical.byContradiction q877) q878 (Tropic.Mag.twoMark q20 q417)))) :);
     have q963 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q918 _ q961) _ q962 :); have q964 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q20 q51 12 _ 95 rfl rfl) _ _
     (Tropic.spot_intro q20 q51 2 q8 95 rfl rfl) q85 q373 _ (Tropic.Mag.plus _ _ _ _ q915 _ q963) (@Tropic.checked q20 q51 _ 95 rfl rfl) :); have q965 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q964 q508) q510 :);
     have q966 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q965 q513) q515 :); have q967 := (Tropic.Mag.joinOut _ _ _ _ q966 (@Tropic.Mag.forceOut q20 q51 q417 q39 q22 _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) q21 _
     (Tropic.spot_intro q20 q51 27 q21 95 rfl rfl) q73 q60 _ q421 (@Tropic.checked q20 q51 _ 95 rfl rfl)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q967 q552) :) :); have q970 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q20 q51 1 q16 95 rfl rfl) q969 :); have q974 := (fun (q26 : ¬Tropic.Promo q20 true q28 q25) => have q971 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q20 q51 29 q25 95 rfl rfl) q26 :);
     have q972 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 95 1)) q970 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 29))) q971 :); (Tropic.Lin.finish q20 q51 true q28 true (Tropic.Pack.spot (Nat.pow 95 30))
     (@Tropic.spot_intro q20 _ 30 q28 95 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 30)) (Tropic.Pack.spot (Nat.pow 95 31)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 32))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 29)) (Tropic.Pack.spot (Nat.pow 95 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 1))))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 95 32)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 29))))) (Tropic.Lin.plus _ _ _ _ _ q861 _ q972) 0
     (@Tropic.checked q20 q51 _ 95 rfl rfl) q635 :) :); have q975 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q974) :); have q977 := (fun (q23 : ¬Tropic.Cmp q20 q21 q22 q25) => have q976 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q20 _ 29 q25 95 rfl rfl) _ _ (@Tropic.spot_intro q20 _ 0 q22 95 rfl rfl) q23 (Tropic.Step.cmp_link _ q74 _ _ q975 q295) _ (@Tropic.Mag.plus q20 q51 q21 _ q364 _ (@Tropic.Mag.weak q20 q51 q21 q74 q28 _
     (Tropic.spot_intro q20 q51 30 q28 95 rfl rfl) q25 _ (Tropic.spot_intro q20 q51 29 q25 95 rfl rfl) q975 q295 (Tropic.Mag.twoMark q20 q21))) (@Tropic.checked q20 q51 _ 95 rfl rfl) :); (Tropic.Mag.finish _ _ q976 :) :); have q979 := (fun
     (q18 : Tropic.Cmp q20 q21 q16 q22) => @Iff.mp _ (¬Tropic.Cmp q20 q21 q22 q25) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q4 q16) q18) (Classical.byContradiction q977) :); have q991 := (fun
     (q989 : ¬Tropic.Promo q20 false q28 q24) => Tropic.Lin.finish q20 q51 true q28 true (Tropic.Pack.spot (Nat.pow 95 30)) (Tropic.spot_intro q20 q51 30 q28 95 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 30)) (Tropic.Pack.spot (Nat.pow 95 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 32))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 32))) (Tropic.Pack.spot
     (Nat.pow 95 31)))) (@Tropic.Lin.plus q20 q51 _ q28 _ (@Tropic.Lin.ofZero q20 q51 _ q28 _ (Tropic.Lin.rzNeg _ _ _ q52)) _ (@Tropic.Lin.plus q20 q51 _ q28 _ q860 _ (@Tropic.Lin.ofNotPromo q20 q51 q28 _ q24 _
     (Tropic.spot_intro q20 q51 31 q24 95 rfl rfl) q989))) 0 (@Tropic.checked q20 q51 _ 95 rfl rfl) q635 :); have q992 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q991) :); have q993 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q20 q51 31 q24 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) (@Scale.R.mod q4 q17) (Tropic.Step.cmp_link _ q74 _ _ q992 q295) (Tropic.Mag.rootMark q20 q21) :); have q996 := (fun
     (q988 : Tropic.Promo q20 false q16 q24) => have q994 := (Tropic.Mag.weak _ _ _ q74 _ _ (Tropic.spot_intro q20 q51 1 q16 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 31 q24 95 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q988)
     (Tropic.Step.cmp_z _ _ _ _ q979) (Tropic.Mag.twoMark q20 q21) :); have q995 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 1 q16 95 rfl rfl) q979 q60 _
     (Tropic.Mag.plus _ _ _ _ q993 _ q994) (@Tropic.checked q20 q51 _ 95 rfl rfl) :); (Tropic.Mag.finish _ _ q995 :) :); have q997 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q20 q51 31 q24 95 rfl rfl) q996 :);
     have q1001 := (fun (q999 : ¬Tropic.Good q20 true false q25) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q974) (Tropic.Step.sign_cover _ _ q999) :); have q1003 := (fun (q998 : Tropic.Promo q20 false q16 q25) =>
     Tropic.Step.promo_sign _ _ _ _ q998 (Classical.byContradiction q1001) :); have q1004 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q20 q51 29 q25 95 rfl rfl) q1003 :); have q1005 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 95 31)) q997 (Tropic.Pack.spot (Nat.pow 95 29)) q1004 :); have q1006 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q20 q51 _ q16 _ (@Tropic.Lin.rzNeg q20 q51 _ q53)) _ q1005 :); have q1008 := (fun
     (q987 : ¬Tropic.Good q20 true false q16) => Tropic.Lin.finish q20 q51 true q16 false (Tropic.Pack.spot (Nat.pow 95 1)) (Tropic.spot_intro q20 q51 1 q16 95 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 95 29)) (Tropic.Pack.spot (Nat.pow 95 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 31)) (Tropic.Pack.spot (Nat.pow 95 29)))) q1006 0
     (@Tropic.checked q20 q51 _ 95 rfl rfl) q987 :); have q1010 := (fun (q986 : Tropic.Good q20 true true q16) => have q1009 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q1008) q986 :);
     (Tropic.Step.cmp_z _ _ _ _ q979 q1009 :) :); have q1012 := (fun (q981 : ¬Tropic.Cmp q20 q74 q16 q13) => have q982 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q20 q51 8 q13 95 rfl rfl) q981 :);
     have q985 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 8))) q982 (Tropic.Pack.spot (Nat.pow 95 42)) q984 :); (Tropic.Lin.finish q20 q51 true q16 true (Tropic.Pack.spot (Nat.pow 95 1))
     (Tropic.spot_intro q20 q51 1 q16 95 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 1)) (Tropic.Pack.spot (Nat.pow 95 42))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 95 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 8))) (Tropic.Pack.spot (Nat.pow 95 42)))) (Tropic.Lin.plus _ _ _ _ _ q792 _ q985) 0 (@Tropic.checked q20 q51 _ 95 rfl rfl) q1010 :) :);
     have q1015 := (fun (q980 : Tropic.Good q20 false false q12) => have q1013 := (Tropic.Step.prod_left q20 q12 (Slot.nu s) q13 rfl q980 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1012)
     (Tropic.Step.cmp_z _ _ _ _ q979) q1013 :) :); have q1016 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q20 q51 4 q10 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 5 q11 95 rfl rfl) _ _
     (Tropic.spot_intro q20 q51 6 q12 95 rfl rfl) rfl q1015 :); have q1017 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q20 q51 q774 _ (@Tropic.Mag.ofMul q20 q51 q12 _ (Tropic.spot_intro q20 q51 6 q12 95 rfl rfl) _ _ q162 q13 _
     (Tropic.spot_intro q20 q51 8 q13 95 rfl rfl) rfl (@Tropic.Step.cmp_link q20 q74 q16 q13 (Classical.byContradiction q1012) (Tropic.Step.cmp_z _ _ _ _ q979)))) _ q778 :); have q1018 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.ofUnit _ _ q774 _ q1016) _ q1017 :); have q1019 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q20 q51 q774 _ (@Tropic.Mag.times q20 q51 q774 _ (Tropic.Mag.ofUnit _ _ q774 _ q69) 7) _ (@Tropic.Mag.times q20 q51 q774 _
     (@Tropic.Mag.ofUnit q20 q51 q774 _ (Tropic.Mag.negUnit _ _ _ q393)) 2)) _ q1018 :); have q1023 := (Tropic.Mag.plus _ _ _ _ q1019 _ (Tropic.Mag.plus _ _ _ _ q1021 _ q1022) :); have q1039 := (fun
     (q1036 : Tropic.Good q20 false false q11) => have q1037 := (Tropic.Step.prod_left q20 q12 (Slot.nu s) q13 rfl (Tropic.Step.prod_right q20 q10 q11 q12 rfl q1036) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1012)
     (Tropic.Step.cmp_z _ _ _ _ q979) q1037 :) :); have q1040 := (Tropic.Step.prod_nz q20 q9 q11 q14 rfl (Tropic.Step.cmp_link _ q74 _ _ q437 q87) q1039 :); have q1044 := (fun (q1041 : Tropic.Good q20 false false (Slot.nu s)) =>
     have q1042 := (Tropic.Step.prod_right q20 q12 (Slot.nu s) q13 rfl q1041 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1012) (Tropic.Step.cmp_z _ _ _ _ q979) q1042 :) :); have q1047 := (fun
     (q1035 : Tropic.Good q20 true true (Slot.nu s)) => have q1045 := (Tropic.Step.prod_sign q20 q14 (Slot.nu s) q15 rfl false true q497 q1035 :); (Tropic.Step.prod_nz q20 q14 (Slot.nu s) q15 rfl q1040 q1044
     (Tropic.Step.sign_zero _ _ q983 q1045) :) :); have q1049 := (fun (q1031 : ¬Tropic.Cmp q20 q74 (Slot.nu s) q34) => have q1032 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q20 q51 17 q34 95 rfl rfl) q1031 :);
     have q1033 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 17))) q1032 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 38))) q167 :); have q1034 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q20 q51 _ _ _ (@Tropic.Lin.radd q20 q51 _ _ q165 q34 _ (Tropic.spot_intro q20 q51 17 q34 95 rfl rfl) _ _ q162 (@Tropic.Op.subRow q20 _ q34))) _ q1033 :); (Tropic.Lin.finish q20 q51 true (Slot.nu s) true
     (Tropic.Pack.spot (Nat.pow 95 7)) q162 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 38)) (Tropic.Pack.spot (Nat.pow 95 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 7)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 38))))) q1034 0 (@Tropic.checked q20 q51 _ 95 rfl rfl) q1047 :) :); have q1050 := (Tropic.Mag.weak _ _ _ _ _ _ q162 _ _
     (Tropic.spot_intro q20 q51 17 q34 95 rfl rfl) (Classical.byContradiction q1049) q1044 (Tropic.Mag.twoMark q20 q774) :); have q1052 := (Tropic.Mag.plus _ _ _ _ q782 _ (Tropic.Mag.plus _ _ _ _ q1050 _ q1051) :);
     have q1054 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q20 q51 q774 _ (@Tropic.Mag.ofMul q20 q51 q12 _ (Tropic.spot_intro q20 q51 6 q12 95 rfl rfl) _ _ q162 q13 _ (Tropic.spot_intro q20 q51 8 q13 95 rfl rfl) rfl
     (@Tropic.Step.cmp_link q20 q74 q16 q13 (Classical.byContradiction q1012) (Tropic.Step.cmp_z _ _ _ _ q979)))) _ (Tropic.Mag.times _ _ _ _ q778 3) :); have q1055 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q20 q51 q774 _
     (@Tropic.Mag.ofUnit q20 q51 q774 _ (Tropic.Mag.negUnit _ _ _ q69)) _ (Tropic.Mag.ofUnit _ _ q774 _ q1016)) _ q1054 :); have q1056 := (Tropic.Mag.plus _ _ _ _ q1055 _ (Tropic.Mag.plus _ _ _ _ q781 _ q783) :); have q1076 := (fun
     (q1073 : Tropic.Good q20 true true q11) => have q1074 := (Tropic.Step.prod_sign q20 q9 q11 q14 rfl false true (Classical.byContradiction q496) q1073 :); (Tropic.Step.prod_nz q20 q9 q11 q14 rfl
     (Tropic.Step.cmp_link _ q74 _ _ q437 q87) q1039 (Tropic.Step.sign_zero _ _ q497 q1074) :) :); have q1087 := (fun (q1053 : Tropic.Cmp q20 q74 q10 (Slot.t s)) => have q1059 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q20 q51 q774 _
     (@Tropic.Mag.times q20 q51 q774 _ (@Tropic.Mag.weak q20 q51 q774 q74 _ _ q126 q30 _ (Tropic.spot_intro q20 q51 10 q30 95 rfl rfl) q238 q130 (Tropic.Mag.twoMark q20 q774)) 2) _ (@Tropic.Mag.weak q20 q51 q774 q74 q31 _
     (Tropic.spot_intro q20 q51 14 q31 95 rfl rfl) _ _ q142 (Classical.byContradiction q253) q133 (Tropic.Mag.twoMark q20 q774))) _ (@Tropic.Mag.plus q20 q51 q774 _ (@Tropic.Mag.weak q20 q51 q774 q74 q10 _
     (Tropic.spot_intro q20 q51 4 q10 95 rfl rfl) _ _ q126 q1053 (Tropic.Step.cmp_link _ q74 _ _ q585 q130) (Tropic.Mag.twoMark q20 q774)) _ (@Tropic.Mag.weak q20 q51 q774 q74 q16 _ (Tropic.spot_intro q20 q51 1 q16 95 rfl rfl) q13 _
     (Tropic.spot_intro q20 q51 8 q13 95 rfl rfl) (Classical.byContradiction q1012) (Tropic.Step.cmp_z _ _ _ _ q979) (Tropic.Mag.twoMark q20 q774))) :); have q1066 := (fun (q1058 : Tropic.Cmp q20 q74 q11 q42) =>
     have q1060 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q20 q51 q774 _ (@Tropic.Mag.plus q20 q51 q774 _ q782 _ q1050) _ (@Tropic.Mag.plus q20 q51 q774 _ q1051 _ (@Tropic.Mag.weak q20 q51 q774 q74 q11 _
     (Tropic.spot_intro q20 q51 5 q11 95 rfl rfl) q42 _ (Tropic.spot_intro q20 q51 36 q42 95 rfl rfl) q1058 q1039 (Tropic.Mag.twoMark q20 q774)))) _ q1059 :); have q1061 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q20 q51 q774 _ q1055 _ q789) _ q1060 :); have q1062 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 1 q16 95 rfl rfl) q979 q60 _ q1061
     (@Tropic.checked q20 q51 _ 95 rfl rfl) :); have q1063 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q1062 q804) q806 :); have q1064 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q1063 q809) q811 :);
     have q1065 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q1064 q814) q816 :); (Tropic.Mag.finish _ _ q1065 :) :); have q1067 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q20 q51 36 q42 95 rfl rfl) q1066 :); have q1068 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 36))) q1067 2 :); have q1078 := (fun (q1057 : ¬Tropic.Cmp q20 q74 q11 q35) =>
     have q1069 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q20 q51 19 q35 95 rfl rfl) q1057 :); have q1070 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 19))) q1069 2 :);
     have q1071 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 51))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q523 q524) _ (Tropic.Lin.plus _ _ _ _ _ q1070 _ q529) :); have q1072 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q460 _ q1068) _ q1071 :); (Tropic.Lin.finish q20 q51 true q11 true (Tropic.Pack.spot (Nat.pow 95 5)) (Tropic.spot_intro q20 q51 5 q11 95 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 48)) (Tropic.Pack.spot (Nat.pow 95 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 49)))) 2) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 50)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 49)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 95 51)) (Tropic.Pack.spot (Nat.pow 95 50))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 5)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 52)) (Tropic.Pack.spot (Nat.pow 95 19)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 48)))) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 36))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 51))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 19))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 52))) 2)))) q1072 0 (@Tropic.checked q20 q51 _ 95 rfl rfl) q1076 :) :);
     have q1079 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1078) q1039 :); have q1080 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q51 19 q35 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl)
     (Params.mod_rd q2) q1079 (@Tropic.Mag.rightMark q20 q774 _ q57 (Tropic.Mag.rootMark q20 q774)) :); have q1081 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q1080 _ q1050) _ (@Tropic.Mag.plus q20 q51 q774 _ q1051 _
     (@Tropic.Mag.weak q20 q51 q774 q74 q11 _ (Tropic.spot_intro q20 q51 5 q11 95 rfl rfl) q35 _ (Tropic.spot_intro q20 q51 19 q35 95 rfl rfl) (Classical.byContradiction q1078) q1039 (Tropic.Mag.twoMark q20 q774))) :);
     have q1082 := (Tropic.Mag.plus _ _ _ _ q1056 _ (Tropic.Mag.plus _ _ _ _ q1081 _ q1059) :); have q1083 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _
     (Tropic.spot_intro q20 q51 1 q16 95 rfl rfl) q979 q60 _ q1082 (@Tropic.checked q20 q51 _ 95 rfl rfl) :); have q1084 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q1083 q804) q806 :);
     have q1085 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q1084 q809) q811 :); have q1086 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q1085 q814) q816 :); (Tropic.Mag.finish _ _ q1086 :) :);
     have q1088 := (Tropic.Mag.strong _ _ q774 _ _ _ q126 _ _ (Tropic.spot_intro q20 q51 4 q10 95 rfl rfl) q1087 q130 :); have q1090 := (Tropic.Lin.ofSmall _ _ true _ true _ _ q126 q1087 :); have q1095 := (fun
     (q1089 : ¬Tropic.Cmp q20 q74 q10 q29) => have q1091 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q20 q51 3 q29 95 rfl rfl) q1089 :); have q1092 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 95 13))) q1090 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 3))) q1091 :); have q1093 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q20 q51 _ q10 _ (@Tropic.Lin.rzPlus q20 q51 _ (@Tropic.Lin.rzNeg q20 q51 _ q429) _
     (@Tropic.Lin.radd q20 q51 _ _ q126 q9 _ (Tropic.spot_intro q20 q51 37 q9 95 rfl rfl) q10 _ (Tropic.spot_intro q20 q51 4 q10 95 rfl rfl) rfl))) _ q1092 :); (Tropic.Lin.finish q20 q51 true q10 true (Tropic.Pack.spot (Nat.pow 95 4))
     (Tropic.spot_intro q20 q51 4 q10 95 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 37)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 95 3)) 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 13)) (Tropic.Pack.spot (Nat.pow 95 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 4))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 95 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 3))))) q1093 0 (@Tropic.checked q20 q51 _ 95 rfl rfl) q840 :) :); have q1096 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q20 q51 4 q10 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 3 q29 95 rfl rfl) (Classical.byContradiction q1095) (Tropic.Step.cmp_link _ q74 _ _ q585 q130) (Tropic.Mag.twoMark q20 q774) :);
     have q1097 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q51 1 q16 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 8 q13 95 rfl rfl) (Classical.byContradiction q1012) (Tropic.Step.cmp_z _ _ _ _ q979)
     (Tropic.Mag.twoMark q20 q774) :); have q1098 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q1096 2) _ q1097 :); have q1106 := (fun (q1026 : Tropic.Cmp q20 q74 q11 q42) => have q1099 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q20 q51 q774 _ (@Tropic.Mag.weak q20 q51 q774 q74 q11 _ (Tropic.spot_intro q20 q51 5 q11 95 rfl rfl) q42 _ (Tropic.spot_intro q20 q51 36 q42 95 rfl rfl) q1026 q1039 (Tropic.Mag.twoMark q20 q774)) _
     (@Tropic.Mag.weak q20 q51 q774 q74 q31 _ (Tropic.spot_intro q20 q51 14 q31 95 rfl rfl) _ _ q142 (Classical.byContradiction q253) q133 (Tropic.Mag.twoMark q20 q774))) _ (Tropic.Mag.plus _ _ _ _ q1088 _ q1098) :);
     have q1100 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q1030 _ q1052) _ q1099 :); have q1101 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q1019 _ q1029) _ q1100 :); have q1102 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 1 q16 95 rfl rfl) q979 q60 _ q1101 (@Tropic.checked q20 q51 _ 95 rfl rfl) :); have q1103 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q1102 q804) q806 :); have q1104 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q1103 q809) q811 :); have q1105 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q1104 q814) q816 :);
     (Tropic.Mag.finish _ _ q1105 :) :); have q1107 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q20 q51 36 q42 95 rfl rfl) q1106 :); have q1108 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 95 36))) q1107 2 :); have q1114 := (fun (q1025 : ¬Tropic.Cmp q20 q74 q11 q35) => have q1109 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q20 q51 19 q35 95 rfl rfl) q1025 :);
     have q1110 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 19))) q1109 2 :); have q1111 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 51)))
     (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q523 q524) _ (Tropic.Lin.plus _ _ _ _ _ q1110 _ q529) :); have q1112 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q460 _ q1108) _ q1111 :); (Tropic.Lin.finish q20 q51 true q11 true
     (Tropic.Pack.spot (Nat.pow 95 5)) (Tropic.spot_intro q20 q51 5 q11 95 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 95 48)) (Tropic.Pack.spot (Nat.pow 95 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 49)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 50)) 1) (Tropic.Pack.swap
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 95 49)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 51)) (Tropic.Pack.spot (Nat.pow 95 50))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 95 5)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 95 52)) (Tropic.Pack.spot (Nat.pow 95 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 48)))) 2))) (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 36))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 51))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 19))) 2)
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 95 52))) 2)))) q1112 0 (@Tropic.checked q20 q51 _ 95 rfl rfl) q1076 :) :); have q1115 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q1114) q1039 :);
     have q1116 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q51 19 q35 95 rfl rfl) _ _ (Tropic.spot_intro q20 q51 0 q22 95 rfl rfl) (Params.mod_rd q2) q1115 (@Tropic.Mag.rightMark q20 q774 _ q57
     (Tropic.Mag.rootMark q20 q774)) :); have q1117 := (Tropic.Mag.plus _ _ _ _ q1116 _ (Tropic.Mag.plus _ _ _ _ q1050 _ q1051) :); have q1118 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q1024 _ q1117) _
     (@Tropic.Mag.plus q20 q51 q774 _ (@Tropic.Mag.plus q20 q51 q774 _ (@Tropic.Mag.weak q20 q51 q774 q74 q11 _ (Tropic.spot_intro q20 q51 5 q11 95 rfl rfl) q35 _ (Tropic.spot_intro q20 q51 19 q35 95 rfl rfl)
     (Classical.byContradiction q1114) q1039 (Tropic.Mag.twoMark q20 q774)) _ (@Tropic.Mag.weak q20 q51 q774 q74 q31 _ (Tropic.spot_intro q20 q51 14 q31 95 rfl rfl) _ _ q142 (Classical.byContradiction q253) q133
     (Tropic.Mag.twoMark q20 q774))) _ (Tropic.Mag.plus _ _ _ _ q1088 _ q1098)) :); have q1119 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 95 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q16 95 rfl rfl) q979 q60 _
     (Tropic.Mag.plus _ _ _ _ q1023 _ q1118) (@Tropic.checked q20 q51 _ 95 rfl rfl) :); have q1120 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q1119 q804) q806 :); have q1121 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q1120 q809) q811 :); have q1122 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q1121 q814) q816 :); (Tropic.Mag.finish _ _ q1122 :)
   exact Classical.byContradiction q1123)

set_option maxHeartbeats 4000000 in
theorem cost_ratio_le :
    z.cost s p .ratio ≤ z.cost s p .sep + z.G.res (s.t * p.log * s.nu) := by
  have he : z.d.Mod (z.load (z.ratioBill s)) := by (set_option backward.isDefEq.respectTransparency false in
                                                    let q2 := z.toParams
                                                    let q3 := Params.d q2
                                                    let q4 : (Hy ℤ) := hnatCast (Params.ratioBill q2 s)
                                                    have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                    let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                    let q7 := Tropic.Step.two q6
                                                    let q8 := q2.toSettings
                                                    let q9 := Tropic.Step.one q6
                                                    have q10 := @Iff.mp _ (¬Tropic.Cmp q6 q7 (Scale.v q8.G) q9) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                                    let q11 := Scale.v q8.sharp
                                                    have q12 := Tropic.Step.cmp_link q6 q11 (Scale.v q8.G) q9 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q10)
                                                    have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                    let q15 := Tropic.Op.inv q6 2
                                                    have q16 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q6 q9 2) (Tropic.Op.oneRow q6)
                                                    let q17 : (Hy ℝ) := hnatCast q8.n
                                                    let q18 := hintCast q4 / q17
                                                    let q19 := Params.slotCap q2
                                                    let q20 := Tropic.Op.sub q6 (Slot.t s) q19
                                                    let q21 := Tropic.Op.inv q6 q17
                                                    let q22 := Tropic.Op.sub q6 q18 (Slot.t s + 1 / q17)
                                                    let q23 := Tropic.Op.sub q6 q19 q9
                                                    let q24 := Params.floorWide q2
                                                    let q25 : (Tropic.Basis q6) := { base := 29, env := Tropic.fork q6 10 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q18) (Tropic.fork q6 2 (fun h =>
                                                                                       HPrime.log p) (Tropic.fork q6 3 (fun h => q15) fun h => Scale.v q3))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (Scale.v q3))
                                                                                       (Tropic.fork q6 6 (fun h => 1 / 2) fun h => Tropic.Op.sub q6 (1 / 2) (HPrime.log p))) (Tropic.fork q6 8 (fun h => q20) (Tropic.fork q6 9 (fun h => q19)
                                                                                       fun h => Slot.t s)))) (Tropic.fork q6 16 (Tropic.fork q6 13 (Tropic.fork q6 11 (fun h => 1 / q17) (Tropic.fork q6 12 (fun h => q21) fun h =>
                                                      Slot.t s + 1 / q17)) (Tropic.fork q6 14 (fun h => q22) (Tropic.fork q6 15 (fun h => q23) fun h => hnatCast q8.T ^ 4))) (Tropic.fork q6 19 (Tropic.fork q6 17 (fun h => q17)
                                                      (Tropic.fork q6 18 (fun h => hnatCast q8.T) fun h => Tropic.Step.cost q6 q19)) (Tropic.fork q6 20 (fun h => q24) (Tropic.fork q6 21 (fun h => Tropic.Step.cost q6 q24) fun h =>
                                                      Tropic.Op.sub q6 (Slot.t s) q18)))) }
                                                    have q26 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q25 6 (1 / 2) 29 rfl rfl) _ _ (Tropic.spot_intro q6 q25 3 q15 29 rfl rfl) _ _ q16
                                                    have q27 := Tropic.spot_intro q6 q25 2 (HPrime.log p) 29 rfl rfl
                                                    have q28 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q6 q25 7 _ 29 rfl rfl) _ _ q27 _ _ (Tropic.spot_intro q6 q25 6 (1 / 2) 29 rfl rfl) (Tropic.Op.subRow q6 (1 / 2) (HPrime.log p))
                                                    have q29 := Tropic.Lin.ofZero _ _ true q15 _ (Tropic.Lin.rzPlus _ _ _ q26 _ q28)
                                                    have q30 := Tropic.spot_intro q6 q25 7 (Tropic.Op.sub q6 (1 / 2) (HPrime.log p)) 29 rfl rfl
                                                    have q31 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q6 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
                                                    have q33 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q6 2)
                                                    have q35 := fun (q13 : ¬Tropic.Promo q6 true q15 (HPrime.log p)) => have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))
                                                      (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q27 q13) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q30 q31) :);
                                                      (Tropic.Lin.finish q6 q25 true q15 true (Tropic.Pack.spot (Nat.pow 29 3)) (@Tropic.spot_intro q6 _ 3 q15 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 3)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 29 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q32) 0 (@Tropic.checked q6 q25 _ 29 rfl rfl)
                                                         (Tropic.Op.scalePos _ _ _ _ q33) :)
                                                    have q36 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q35)
                                                    have q39 := fun (q37 : Tropic.Good q6 false false q15) => Tropic.Op.scalePos _ _ _ _ q33 (Tropic.Step.of_zero _ _ true q37)
                                                    let q40 := Scale.v q8.u
                                                    have q41 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Scale.v q3) q40)
                                                    have q42 := Tropic.Mag.weak _ _ _ _ _ _ q27 _ _ (Tropic.spot_intro q6 q25 0 q9 29 rfl rfl) (Tropic.Op.impApp _ _ (Settings.on_p q8 p) hp) (Tropic.Step.cmp_link _ q7 _ _ q36 q39)
                                                      (Tropic.Mag.rightMark _ _ _ _ q41)
                                                    have q44 := Tropic.spot_intro q6 q25 10 (Slot.t s) 29 rfl rfl
                                                    have q45 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q25 8 q20 29 rfl rfl) _ _ (Tropic.spot_intro q6 q25 9 q19 29 rfl rfl) _ _ q44 (Tropic.Op.subRow q6 (Slot.t s) q19)
                                                    have q46 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q6 q25 _ _ (@Tropic.spot_intro q6 q25 11 _ 29 rfl rfl) q21 _ (@Tropic.spot_intro q6 q25 12 q21 29 rfl rfl) 1 1
                                                      (@Tropic.Op.scaleMul q6 q9 q21 _ 1 1 (@Tropic.Op.divRow q6 q9 q17) (Tropic.Op.oneRow q6)))
                                                    have q47 := Tropic.Lin.rzPlus _ _ _ q46 _ (@Tropic.Lin.radd q6 q25 _ _ q44 _ _ (@Tropic.spot_intro q6 q25 11 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q25 13 _ 29 rfl rfl) rfl)
                                                    have q48 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q25 q22 _ (@Tropic.spot_intro q6 q25 14 q22 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q25 13 _ 29 rfl rfl) q18 _
                                                      (Tropic.spot_intro q6 q25 1 q18 29 rfl rfl) (@Tropic.Op.subRow q6 q18 _)) _ (@Tropic.Lin.rzPlus q6 q25 _ (@Tropic.Lin.radd q6 q25 q23 _ (@Tropic.spot_intro q6 q25 15 q23 29 rfl rfl) q9 _
                                                      (Tropic.spot_intro q6 q25 0 q9 29 rfl rfl) q19 _ (Tropic.spot_intro q6 q25 9 q19 29 rfl rfl) (@Tropic.Op.subRow q6 q19 q9)) _ (@Tropic.Lin.rscale q6 q25 q15 _
                                                      (Tropic.spot_intro q6 q25 3 q15 29 rfl rfl) q9 _ (Tropic.spot_intro q6 q25 0 q9 29 rfl rfl) 2 1 q33))
                                                    have q49 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q45 _ q47) _ q48
                                                    have q52 := @Iff.mp _ (¬Tropic.Cmp q6 q11 (hnatCast q8.T) q9) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q8))
                                                    have q54 := fun (q51 : (Tropic.Good q6 false false (hnatCast q8.T ^ 4) :)) => have q53 := (@Iff.mp (Tropic.Good q6 false false (hnatCast q8.T ^ 4) :) (Tropic.Good q6 false false
                                                      (hnatCast q8.T)) (@Tropic.Step.pow_zero_link q6 _ _ 3 rfl) q51 :); (Tropic.Step.cmp_z _ _ _ _ q52 q53 :)
                                                    have q55 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q25 0 q9 29 rfl rfl)
                                                    have q56 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q11 _ q55) 5
                                                    have q57 := @Iff.mp _ (¬Tropic.Cmp q6 q11 q17 (hnatCast q8.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q8))
                                                    have q58 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q6 q25 17 q17 29 rfl rfl) _ _ (Tropic.spot_intro q6 q25 12 q21 29 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q57)
                                                    have q59 := Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q58)
                                                    have q61 := Tropic.Mag.ofUnit _ _ q11 _ (@Tropic.Mag.negUnit q6 q25 _ (@Tropic.Mag.ofPow q6 q25 _ _ (@Tropic.spot_intro q6 q25 18 _ 29 rfl rfl) _ _
                                                      (@Tropic.spot_intro q6 q25 16 _ 29 rfl rfl) 4 rfl (@Tropic.Step.cmp_z q6 q11 _ q9 q52)))
                                                    have q69 := Tropic.spot_intro q6 q25 19 (Tropic.Step.cost q6 q19) 29 rfl rfl
                                                    have q70 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v q3) q19) q24)
                                                    have q71 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q70)
                                                    have q72 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q25 _ _ q55) _ (Tropic.Mag.marked _ _ _ _ _ q69 q71)
                                                    have q73 := @Iff.mp _ (¬Tropic.Cmp q6 q40 q19 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                    have q74 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v q3) q19) q24)
                                                    have q75 := Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q25 9 q19 29 rfl rfl) _ _ q69 (Tropic.Step.cost_lb q6 q19) (Tropic.Step.cmp_z _ _ _ _ q73) q74
                                                    have q79 := Tropic.Op.ltNot q6 (Tropic.Step.zero q6) (Slot.t s)
                                                    have q81 := fun (q78 : ¬Tropic.Good q6 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q6 true true (Slot.t s)) q79 (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q78)
                                                    have q82 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ q44 (Classical.byContradiction q81)
                                                    have q97 := @Iff.mp _ (¬Tropic.Cmp q6 q19 q24 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                    have q98 := @Iff.mp _ (¬Tropic.Cmp q6 q40 q24 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                    have q99 := Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q25 20 q24 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q25 21 _ 29 rfl rfl) (Tropic.Step.cost_lb q6 q24)
                                                      (Tropic.Step.cmp_z _ _ _ _ q98) q74
                                                    have q100 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q25 _ q24 _ (@Tropic.spot_intro q6 q25 21 _ 29 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ q24 q70)) _ q99
                                                    have q101 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q25 _ _ q55) _ q100
                                                    have q102 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q25 0 q9 29 rfl rfl) _ _ (Tropic.spot_intro q6 q25 20 q24 29 rfl rfl) q97 q12 _ q101
                                                      (@Tropic.checked q6 q25 _ 29 rfl rfl)
                                                    have q103 := @Iff.mp _ (¬Tropic.Cmp q6 q24 (Scale.v q3) q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                    have q104 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q25 _ _ q55) _ (@Tropic.Mag.plus q6 q25 _ _ (@Tropic.Mag.marked q6 q25 _ _ _ (@Tropic.spot_intro q6 q25 5 _ 29 rfl rfl)
                                                      (@Tropic.Mag.leftMark q6 _ _ q19 (Tropic.Mag.leftMark _ _ _ _ q70))) _ (@Tropic.Mag.weak q6 q25 _ q7 _ _ (@Tropic.spot_intro q6 q25 4 _ 29 rfl rfl) _ _
                                                      (@Tropic.spot_intro q6 q25 5 _ 29 rfl rfl) (@Tropic.Step.cost_lb q6 _) (@Tropic.Step.cmp_z q6 q24 _ q9 q103) q74))
                                                    have q105 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q25 0 q9 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q25 4 _ 29 rfl rfl) q103 q12 _ q104 (@Tropic.checked q6 q25 _ 29 rfl rfl)
                                                    have q112 := Tropic.Mag.plus _ _ _ _ q61 _ (@Tropic.Mag.times q6 q25 q11 _ (@Tropic.Mag.strong q6 q25 q11 q11 q9 _ (Tropic.spot_intro q6 q25 0 q9 29 rfl rfl) _ _
                                                      (@Tropic.spot_intro q6 q25 18 _ 29 rfl rfl) q52 q12) 4)
                                                    have q115 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 q25 _ (@Tropic.Lin.radd q6 q25 _ _ (@Tropic.spot_intro q6 q25 22 _ 29 rfl rfl) q18 _
                                                      (Tropic.spot_intro q6 q25 1 q18 29 rfl rfl) _ _ q44 (@Tropic.Op.subRow q6 _ q18)) _ q46) _ (@Tropic.Lin.rzPlus q6 q25 _ (@Tropic.Lin.radd q6 q25 _ _ q44 _ _
                                                      (@Tropic.spot_intro q6 q25 11 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q25 13 _ 29 rfl rfl) rfl) _ (@Tropic.Lin.radd q6 q25 q22 _ (Tropic.spot_intro q6 q25 14 q22 29 rfl rfl) _ _
                                                      (@Tropic.spot_intro q6 q25 13 _ 29 rfl rfl) q18 _ (Tropic.spot_intro q6 q25 1 q18 29 rfl rfl) (@Tropic.Op.subRow q6 q18 _)))
                                                    have q117 := Tropic.spot_intro q6 q25 22 (Tropic.Op.sub q6 (Slot.t s) q18) 29 rfl rfl
                                                    have q118 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Slot.t s) q18)) (Tropic.Op.leSub q6 (Slot.t s) q18) (@And.left _ _ (@Params.ratioBill_load q2 s))
                                                    have q136 := Tropic.Lin.ofZero _ _ true q23 _ (@Tropic.Lin.rzNeg q6 q25 _ (@Tropic.Lin.radd q6 q25 q23 _ (Tropic.spot_intro q6 q25 15 q23 29 rfl rfl) q9 _
                                                      (Tropic.spot_intro q6 q25 0 q9 29 rfl rfl) q19 _ (Tropic.spot_intro q6 q25 9 q19 29 rfl rfl) (@Tropic.Op.subRow q6 q19 q9)))
                                                    have q139 := fun (q137 : ¬Tropic.Good q6 true false q9) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q137)
                                                    have q140 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (Tropic.spot_intro q6 q25 0 q9 29 rfl rfl) (Classical.byContradiction q139)
                                                    have q145 := fun (q143 : Tropic.Good q6 true true q23) => @Iff.mp (1 < q19) _ (Tropic.Op.ltNot q6 q9 q19) (@And.left _ _ (@Params.gaps_slotCap q2)) (@Iff.mpr _ _
                                                      (@Tropic.Op.leSub q6 q19 q9) q143)
                                                    have q147 := fun (q135 : ¬Tropic.Promo q6 true q23 q19) => have q141 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q25 9 q19 29 rfl rfl) q135 :);
                                                      have q142 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 0)) q140 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))) q141 :);
                                                      (Tropic.Lin.finish q6 q25 true q23 true (Tropic.Pack.spot (Nat.pow 29 15)) (Tropic.spot_intro q6 q25 15 q23 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 15)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                         (Nat.pow 29 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))))) (Tropic.Lin.plus _ _ _ _ _ q136 _ q142) 0 (@Tropic.checked q6 q25 _ 29 rfl rfl) q145 :)
                                                    have q148 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q147)
                                                    have q152 := fun (q149 : Tropic.Good q6 false false q23) => have q150 := (@Iff.mpr _ (Tropic.Good q6 true true q23) (Tropic.Op.leSub q6 q19 q9) (Tropic.Step.of_zero _ _ true q149) :);
                                                      (@Iff.mp (1 < q19) _ (Tropic.Op.ltNot q6 q9 q19) (And.left (Params.gaps_slotCap q2)) q150 :)
                                                    have q153 := Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q25 15 q23 29 rfl rfl) _ _ (Tropic.spot_intro q6 q25 9 q19 29 rfl rfl) q148 q152 q74
                                                    have q166 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Scale.v q3) q40)
                                                    have q169 := Tropic.checked q6 q25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2))
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1))))))) 29 rfl rfl
                                                    have q171 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q25 _ _ q55) _ (@Tropic.Mag.plus q6 q25 _ _ (@Tropic.Mag.marked q6 q25 _ _ _ (@Tropic.spot_intro q6 q25 5 _ 29 rfl rfl)
                                                      (@Tropic.Mag.leftMark q6 _ _ q40 q41)) _ (@Tropic.Mag.weak q6 q25 _ q7 _ _ (@Tropic.spot_intro q6 q25 4 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q25 5 _ 29 rfl rfl)
                                                      (@Tropic.Step.cost_lb q6 _) (@Tropic.Step.cmp_z q6 q24 _ q9 q103) q166))
                                                    have q172 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q25 0 q9 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q25 4 _ 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                      (@Params.gaps_d q2))) q12 _ q171 (@Tropic.checked q6 q25 _ 29 rfl rfl)
                                                    have q174 := fun (q1 : ¬Scale.Mod q3 (Params.load q2 q4)) => have q60 := (Tropic.Mag.plus _ _ _ _ q59 _ (@Tropic.Mag.strong q6 q25 q11 _ q9 _
                                                      (Tropic.spot_intro q6 q25 0 q9 29 rfl rfl) q18 _ (Tropic.spot_intro q6 q25 1 q18 29 rfl rfl) q1 q12) :); have q66 := (fun (q50 : Tropic.Cmp q6 q7 q18 q21) =>
                                                      have q62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q25 1 q18 29 rfl rfl) _ _ (Tropic.spot_intro q6 q25 12 q21 29 rfl rfl) q50 (@Tropic.Step.cmp_z q6 _ q18 q9 q1)
                                                      (Tropic.Mag.twoMark q6 q11) :); have q63 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q25 q11 _ (@Tropic.Mag.strong q6 q25 q11 q11 q9 _
                                                      (Tropic.spot_intro q6 q25 0 q9 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q25 18 _ 29 rfl rfl) q52 q12) 4) _ q62 :); have q64 := (Tropic.Mag.plus _ _ _ _
                                                      (Tropic.Mag.plus _ _ _ _ q56 _ q60) _ (Tropic.Mag.plus _ _ _ _ q61 _ q63) :); have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 q25 16 _ 29 rfl rfl) _ _
                                                      (Tropic.spot_intro q6 q25 17 q17 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.bounds q8))) q54 _ q64 (@Tropic.checked q6 q25 _ 29 rfl rfl) :);
                                                      (Tropic.Mag.finish _ _ q65 :) :); have q67 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q25 12 q21 29 rfl rfl) q66 :); have q107 := (fun
                                                      (q68 : Tropic.Cmp q6 q7 q18 q20) => have q88 := (fun (q85 : Tropic.Good q6 true false q20) => have q86 := (Tropic.Step.sign_zero _ _ q85 (@Iff.mp _ _ (@Tropic.Op.leSub q6 _ q19)
                                                      (@And.right _ _ (@And.right _ _ hs))) :); (Tropic.Step.cmp_link _ _ _ _ q68 (@Tropic.Step.cmp_z q6 _ q18 q9 q1) q86 :) :); have q90 := (fun (q76 : ¬Tropic.Promo q6 true q20 q19) =>
                                                      have q77 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q25 9 q19 29 rfl rfl) q76 :); have q83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 29 9))) q77 (Tropic.Pack.spot (Nat.pow 29 10)) q82 :); have q84 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q25 _ q20 _ q45) _ q83 :);
                                                      (Tropic.Lin.finish q6 q25 true q20 false (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.spot_intro q6 q25 8 q20 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 29 9))) (Tropic.Pack.spot (Nat.pow 29 10)))) q84 0 (@Tropic.checked q6 q25 _ 29 rfl rfl) q88 :) :); have q91 := (Tropic.Step.promo_cmp _ _ _ _
                                                      (Classical.byContradiction q90) :); have q92 := (Tropic.Step.cmp_link _ _ _ _ q68 (@Tropic.Step.cmp_z q6 _ q18 q9 q1) :); have q93 := (Tropic.Mag.weak _ _ _ q7 _ _
                                                      (Tropic.spot_intro q6 q25 8 q20 29 rfl rfl) _ _ (Tropic.spot_intro q6 q25 9 q19 29 rfl rfl) q91 q92 q74 :); have q94 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q25 _ q7 q18 _
                                                      (Tropic.spot_intro q6 q25 1 q18 29 rfl rfl) q20 _ (Tropic.spot_intro q6 q25 8 q20 29 rfl rfl) q68 (@Tropic.Step.cmp_z q6 _ q18 q9 q1) q74) _ q93 :);
                                                      have q95 := (Tropic.Mag.plus _ _ _ _ q72 _ (Tropic.Mag.plus _ _ _ _ q75 _ q94) :); have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q25 0 q9 29 rfl rfl) _ _
                                                      (Tropic.spot_intro q6 q25 1 q18 29 rfl rfl) q1 q12 _ q95 (@Tropic.checked q6 q25 _ 29 rfl rfl) :); have q106 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q96 q102) q105 :);
                                                      (Tropic.Mag.finish _ _ q106 :) :); have q108 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q25 8 q20 29 rfl rfl) q107 :); have q109 := (Tropic.Lin.plus _ _ _ _
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) q67 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))) q108 :); have q110 := (Tropic.Lin.plus _ _ _ _ _
                                                      (Tropic.Lin.ofZero _ _ false q18 _ q49) _ q109 :); have q132 := (fun (q111 : Tropic.Cmp q6 q7 q18 q22) => have q113 := (Tropic.Mag.weak _ _ _ _ _ _
                                                      (Tropic.spot_intro q6 q25 1 q18 29 rfl rfl) _ _ (Tropic.spot_intro q6 q25 14 q22 29 rfl rfl) q111 (@Tropic.Step.cmp_z q6 _ q18 q9 q1) (Tropic.Mag.twoMark q6 q11) :); have q124 := (fun
                                                      (q121 : Tropic.Good q6 true false q22) => have q122 := (Tropic.Step.sign_zero _ _ q121 (@Iff.mp _ _ (@Tropic.Op.leSub q6 q18 _) (@And.right _ _ (@Params.ratioBill_load q2 s))) :);
                                                      (Tropic.Step.cmp_link _ _ _ _ q111 (@Tropic.Step.cmp_z q6 _ q18 q9 q1) q122 :) :); have q126 := (fun (q114 : ¬Tropic.Cmp q6 q7 q22 q21) =>
                                                      have q116 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q25 12 q21 29 rfl rfl) q114 :); have q119 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 29 12))) q116 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 22))) (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q117 q118) :); have q120 := (Tropic.Lin.plus _ _ _ _ _
                                                      (Tropic.Lin.ofZero _ _ true q22 _ q115) _ q119 :); (Tropic.Lin.finish q6 q25 true q22 false (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.spot_intro q6 q25 14 q22 29 rfl rfl)
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 22)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 29 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                      (Nat.pow 29 12)) 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 29 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1))))))
                                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 22))))) q120 0 (@Tropic.checked q6 q25 _ 29 rfl rfl) q124 :) :);
                                                      have q127 := (Tropic.Step.cmp_link _ _ _ _ q111 (@Tropic.Step.cmp_z q6 _ q18 q9 q1) :); have q128 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q25 14 q22 29 rfl rfl) _ _
                                                      (Tropic.spot_intro q6 q25 12 q21 29 rfl rfl) (Classical.byContradiction q126) q127 (Tropic.Mag.twoMark q6 q11) :); have q129 := (Tropic.Mag.plus _ _ _ _ q112 _
                                                      (Tropic.Mag.plus _ _ _ _ q113 _ q128) :); have q130 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q56 _ q60) _ q129 :); have q131 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                      (@Tropic.spot_intro q6 q25 16 _ 29 rfl rfl) _ _ (Tropic.spot_intro q6 q25 17 q17 29 rfl rfl) q57 q54 _ q130 (@Tropic.checked q6 q25 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q131 :) :);
                                                      have q133 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q25 14 q22 29 rfl rfl) q132 :); have q158 := (fun (q134 : Tropic.Cmp q6 q7 q18 q23) =>
                                                      have q154 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q25 _ q7 q18 _ (Tropic.spot_intro q6 q25 1 q18 29 rfl rfl) q23 _ (Tropic.spot_intro q6 q25 15 q23 29 rfl rfl) q134
                                                      (@Tropic.Step.cmp_z q6 _ q18 q9 q1) q74) _ q153 :); have q155 := (Tropic.Mag.plus _ _ _ _ q72 _ (Tropic.Mag.plus _ _ _ _ q75 _ q154) :); have q156 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                      (Tropic.spot_intro q6 q25 0 q9 29 rfl rfl) _ _ (Tropic.spot_intro q6 q25 1 q18 29 rfl rfl) q1 q12 _ q155 (@Tropic.checked q6 q25 _ 29 rfl rfl) :);
                                                      have q157 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q156 q102) q105 :); (Tropic.Mag.finish _ _ q157 :) :); have q159 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                      (Tropic.spot_intro q6 q25 15 q23 29 rfl rfl) q158 :); have q165 := (fun (q43 : ¬Tropic.Cmp q6 q7 q18 q15) => have q160 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                      (Tropic.spot_intro q6 q25 3 q15 29 rfl rfl) q43 :); have q161 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) q160 2 :);
                                                      have q162 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15))) q159 _ q161 :); have q163 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 29 14))) q133 _ q162 :); (Tropic.Lin.finish q6 q25 false q18 true (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.spot_intro q6 q25 1 q18 29 rfl rfl) (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 29 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                      (Tropic.Pack.spot (Nat.pow 29 12)) 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 29 13)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 15)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 29 9)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 3)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 0)) 1))))))
                                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 29 14))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) 2))))
                                                      (Tropic.Lin.plus _ _ _ _ _ q110 _ q163) 0 (@Tropic.checked q6 q25 _ 29 rfl rfl) (@Tropic.Step.cmp_z q6 _ q18 q9 q1) :) :); have q167 := (Tropic.Mag.weak _ _ _ _ _ _
                                                      (Tropic.spot_intro q6 q25 1 q18 29 rfl rfl) _ _ (Tropic.spot_intro q6 q25 3 q15 29 rfl rfl) (Classical.byContradiction q165) (Tropic.Step.cmp_z q6 (Scale.v q3) q18 q9 q1) q166 :);
                                                      have q168 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q25 _ q7 q15 _ (Tropic.spot_intro q6 q25 3 q15 29 rfl rfl) _ _ q27 q36 q39 (@Tropic.Mag.twoMark q6 _)) _ q167 :);
                                                      have q170 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q25 0 q9 29 rfl rfl) _ _ (Tropic.spot_intro q6 q25 1 q18 29 rfl rfl) q1 q12 _
                                                      (Tropic.Mag.plus _ _ _ _ q42 _ q168) q169 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q170 q172) :)
                                                    exact Classical.byContradiction q174)
  have h := z.cost_mono hs hp (z.valid_ratio.twist he) z.valid_sep (z.sub_ratio s p)
  rw [z.cost_twist hs hp z.valid_ratio he, sub_le_iff_le_add] at h
  refine h.trans (add_le_add le_rfl ?_)
  rw [z.fare_eq]
  have b : z.G.res (z.load (z.ratioBill s)) = z.G.res s.t := by (set_option backward.isDefEq.respectTransparency false in
                                                                 let q2 := z.toParams
                                                                 let q3 := q2.toSettings
                                                                 let q4 := q3.G
                                                                 let q5 : (Hy ℤ) := hnatCast (Params.ratioBill q2 s)
                                                                 let q6 := Params.load q2 q5
                                                                 let q7 := Scale.res q4 q6
                                                                 let q8 := Scale.res q4 (Slot.t s)
                                                                 have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                 let q11 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q10 }
                                                                 let q12 := Scale.v q4
                                                                 let q13 : (Hy ℝ) := hnatCast q3.n
                                                                 let q14 := hintCast q5 / q13
                                                                 let q15 := Tropic.Step.one q11
                                                                 let q16 := q3.bar
                                                                 have q17 := @Iff.mp _ (¬Tropic.Cmp q11 (Scale.v q3.u) q16 q15) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                 let q18 := Scale.v q3.r
                                                                 have q19 := Tropic.Step.cmp_link q11 q18 q16 q15 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q17)
                                                                 have q20 := Tropic.Mag.rootMark q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Scale.v (Params.d q2)) q18) (Scale.v q3.h)) q12)
                                                                 have q21 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q20)
                                                                 let q22 := Scale.R.val q7
                                                                 let q23 := q6 - q22
                                                                 let q24 := Scale.R.val q8
                                                                 let q25 := Slot.t s - q24
                                                                 let q26 := Tropic.Op.sub q11 q22 q24
                                                                 let q27 := Tropic.Op.inv q11 q13
                                                                 let q28 := Tropic.Op.sub q11 q14 (Slot.t s + 1 / q13)
                                                                 let q29 : (Tropic.Basis q11) := { base := 29, env := Tropic.fork q11 9 (Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q23) fun h => q15) (Tropic.fork q11 2
                                                                                                     (fun h => Slot.t s) (Tropic.fork q11 3 (fun h => q16) fun h => Scale.v q3.h))) (Tropic.fork q11 6 (Tropic.fork q11 5 (fun h =>
                                                                                                     Tropic.Step.cost q11 (Scale.v q3.h)) fun h => q12) (Tropic.fork q11 7 (fun h => Tropic.Step.cost q11 q12) (Tropic.fork q11 8 (fun h => q14)
                                                                                                     fun h => q22)))) (Tropic.fork q11 14 (Tropic.fork q11 11 (Tropic.fork q11 10 (fun h => Tropic.Op.sub q11 (Slot.t s) q14) fun h => q25)
                                                                   (Tropic.fork q11 12 (fun h => q26) (Tropic.fork q11 13 (fun h => q24) fun h => 1 / q13))) (Tropic.fork q11 17 (Tropic.fork q11 15 (fun h => q27) (Tropic.fork q11 16
                                                                   (fun h => Slot.t s + 1 / q13) fun h => q28)) (Tropic.fork q11 18 (fun h => hnatCast q3.T ^ 4) (Tropic.fork q11 19 (fun h => q13) fun h => hnatCast q3.T)))) }
                                                                 have q30 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q29 3 q16 29 rfl rfl) _ _ (Tropic.spot_intro q11 q29 1 q15 29 rfl rfl) (And.right (Settings.on_r q3))
                                                                   (Tropic.Step.cmp_z _ _ _ _ q17) (Tropic.Mag.rightMark _ _ _ _ q21)
                                                                 have q31 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q11 _ 1 q15 29 rfl rfl) _ _ (@Tropic.spot_intro q11 _ 3 _ 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                   (@And.right _ _ (@Params.gaps_d q2))) q19 _ q30 (@Tropic.checked q11 q29 _ 29 rfl rfl)
                                                                 have q32 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                 have q33 := @Iff.mp _ (¬Tropic.Cmp q11 q18 (Scale.v q3.h) q15) (@Iff.refl _) (And.left (And.right q32))
                                                                 have q34 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q29 _ _ (@Tropic.Mag.ofOne q11 q29 _ (Tropic.spot_intro q11 q29 1 q15 29 rfl rfl))) _ (@Tropic.Mag.plus q11 q29 _ _
                                                                   (@Tropic.Mag.marked q11 q29 _ _ _ (@Tropic.spot_intro q11 q29 5 _ 29 rfl rfl) (@Tropic.Mag.rightMark q11 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q20))) _
                                                                   (@Tropic.Mag.weak q11 q29 _ _ _ _ (@Tropic.spot_intro q11 q29 4 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q11 q29 5 _ 29 rfl rfl) (@Tropic.Step.cost_lb q11 _)
                                                                   (@Tropic.Step.cmp_z q11 q18 _ q15 q33) (@Tropic.Mag.twoMark q11 _)))
                                                                 have q35 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q29 1 q15 29 rfl rfl) _ _ (@Tropic.spot_intro q11 q29 4 _ 29 rfl rfl) q33 q19 _ q34
                                                                   (@Tropic.checked q11 q29 _ 29 rfl rfl)
                                                                 let q36 := Tropic.Step.two q11
                                                                 have q37 := Tropic.spot_intro q11 q29 7 (Tropic.Step.cost q11 q12) 29 rfl rfl
                                                                 have q38 := @Iff.mp _ (¬Tropic.Cmp q11 (Scale.v q3.h) q12 q15) (@Iff.refl _) (@And.right _ _ (And.right q32))
                                                                 have q39 := Tropic.Mag.twoMark q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Scale.v (Params.d q2)) q18) (Scale.v q3.h)) q12)
                                                                 have q40 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q11 q29 6 q12 29 rfl rfl) _ _ q37 (Tropic.Step.cost_lb q11 q12) (Tropic.Step.cmp_z _ _ _ _ q38) q39
                                                                 have q41 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q11 q29 _ q12 _ (@Tropic.spot_intro q11 q29 7 _ 29 rfl rfl) (@Tropic.Mag.rightMark q11 _ _ q12 q20)) _ q40
                                                                 have q42 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q29 _ _ (@Tropic.Mag.ofOne q11 q29 _ (Tropic.spot_intro q11 q29 1 q15 29 rfl rfl))) _ q41
                                                                 have q43 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q29 1 q15 29 rfl rfl) _ _ (Tropic.spot_intro q11 q29 6 q12 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                   (@And.right _ _ (And.right q32))) q19 _ q42 (@Tropic.checked q11 q29 _ 29 rfl rfl)
                                                                 have q44 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q31 q35) q43
                                                                 have q46 := fun (q9 : ¬Tropic.Cmp q11 q12 q14 q15) => have q45 := (Tropic.Mag.joinOut _ _ _ _ q44 (@Tropic.Mag.forceOut q11 q29 _ q12 q15 _
                                                                   (Tropic.spot_intro q11 q29 1 q15 29 rfl rfl) q14 _ (@Tropic.spot_intro q11 q29 8 q14 29 rfl rfl) q9 q19 _ (@Tropic.Mag.weak q11 q29 _ _ q14 _
                                                                   (@Tropic.spot_intro q11 q29 8 q14 29 rfl rfl) q15 _ (Tropic.spot_intro q11 q29 1 q15 29 rfl rfl) he (@Tropic.Step.cmp_z q11 q12 q14 q15 q9)
                                                                   (@Tropic.Mag.leftMark q11 _ _ q18 q21)) (@Tropic.checked q11 q29 _ 29 rfl rfl)) :); (Tropic.Mag.finish _ _ q45 :)
                                                                 have q47 := Tropic.Op.impApp _ _ (@Scale.res_approx q4 q6) (Classical.byContradiction q46)
                                                                 have q48 := @Iff.mp _ (¬Tropic.Cmp q11 q12 q15 q23) (@Iff.refl _) q47
                                                                 have q50 := Tropic.spot_intro q11 q29 2 (Slot.t s) 29 rfl rfl
                                                                 have q51 := Tropic.Lin.ofZero _ _ true (Slot.t s) _ (@Tropic.Lin.rzPlus q11 q29 _ (@Tropic.Lin.radd q11 q29 q23 _ (@Tropic.spot_intro q11 q29 0 q23 29 rfl rfl) q22 _
                                                                   (@Tropic.spot_intro q11 q29 9 q22 29 rfl rfl) q14 _ (@Tropic.spot_intro q11 q29 8 q14 29 rfl rfl) (@Tropic.Op.subRow q11 q14 q22)) _ (@Tropic.Lin.radd q11 q29 _ _
                                                                   (@Tropic.spot_intro q11 q29 10 _ 29 rfl rfl) q14 _ (@Tropic.spot_intro q11 q29 8 q14 29 rfl rfl) _ _ q50 (@Tropic.Op.subRow q11 _ q14)))
                                                                 have q56 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q29 11 q25 29 rfl rfl) _ _ (Tropic.spot_intro q11 q29 13 q24 29 rfl rfl) _ _ q50 (Tropic.Op.subRow q11
                                                                   (Slot.t s) q24)
                                                                 have q57 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q29 _ (@Tropic.Lin.radd q11 q29 q23 _ (@Tropic.spot_intro q11 q29 0 q23 29 rfl rfl) q22 _
                                                                   (Tropic.spot_intro q11 q29 9 q22 29 rfl rfl) q14 _ (@Tropic.spot_intro q11 q29 8 q14 29 rfl rfl) (@Tropic.Op.subRow q11 q14 q22))) _ q56
                                                                 have q58 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q29 _ (@Tropic.Lin.radd q11 q29 q26 _ (Tropic.spot_intro q11 q29 12 q26 29 rfl rfl) q24 _
                                                                   (@Tropic.spot_intro q11 q29 13 q24 29 rfl rfl) q22 _ (Tropic.spot_intro q11 q29 9 q22 29 rfl rfl) (@Tropic.Op.subRow q11 q22 q24))) _ q57
                                                                 have q59 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q11 q29 _ _ (@Tropic.spot_intro q11 q29 14 _ 29 rfl rfl) q27 _ (@Tropic.spot_intro q11 q29 15 q27 29 rfl rfl) 1 1
                                                                   (@Tropic.Op.scaleMul q11 q15 q27 _ 1 1 (@Tropic.Op.divRow q11 q15 q13) (@Tropic.Op.oneRow q11)))
                                                                 have q60 := Tropic.Lin.rzPlus _ _ _ q59 _ (@Tropic.Lin.rzPlus q11 q29 _ (@Tropic.Lin.radd q11 q29 _ _ q50 _ _ (@Tropic.spot_intro q11 q29 14 _ 29 rfl rfl) _ _
                                                                   (@Tropic.spot_intro q11 q29 16 _ 29 rfl rfl) rfl) _ (@Tropic.Lin.radd q11 q29 q28 _ (@Tropic.spot_intro q11 q29 17 q28 29 rfl rfl) _ _
                                                                   (@Tropic.spot_intro q11 q29 16 _ 29 rfl rfl) q14 _ (@Tropic.spot_intro q11 q29 8 q14 29 rfl rfl) (@Tropic.Op.subRow q11 q14 _)))
                                                                 have q61 := Tropic.Lin.ofZero _ _ false q26 _ (Tropic.Lin.rzPlus _ _ _ q58 _ q60)
                                                                 let q64 := Scale.v q3.sharp
                                                                 have q65 := @Iff.mp _ (¬Tropic.Cmp q11 q64 (hnatCast q3.T) q15) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q3))
                                                                 have q67 := fun (q63 : (Tropic.Good q11 false false (hnatCast q3.T ^ 4) :)) => have q66 := (@Iff.mp (Tropic.Good q11 false false (hnatCast q3.T ^ 4) :)
                                                                   (Tropic.Good q11 false false (hnatCast q3.T)) (@Tropic.Step.pow_zero_link q11 _ _ 3 rfl) q63 :); (Tropic.Step.cmp_z _ _ _ _ q65 q66 :)
                                                                 have q68 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q11 q29 1 q15 29 rfl rfl)
                                                                 have q69 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q64 _ q68) 5
                                                                 have q76 := Tropic.Mag.ofUnit _ _ q64 _ (Tropic.Mag.negUnit _ _ _ q68)
                                                                 have q81 := @Iff.mp _ (¬Tropic.Cmp q11 q36 q12 q15) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q3))
                                                                 have q82 := Tropic.checked q11 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1))))
                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                   (Nat.pow 29 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))))) 29 rfl rfl
                                                                 have q84 := fun (q77 : Tropic.Cmp q11 q36 (Tropic.Step.cost q11 q12) q15) => have q78 := (Tropic.Mag.forceMark _ _ _ _ _ q37 _ (@Tropic.Mag.plus q11 q29 q36 _
                                                                   (@Tropic.Mag.ofUnit q11 q29 q36 _ (Tropic.Mag.negUnit _ _ _ q68)) _ (@Tropic.Mag.weak q11 q29 q36 q36 _ _ q37 q15 _ (Tropic.spot_intro q11 q29 1 q15 29 rfl rfl) q77
                                                                   (@Tropic.Step.cmp_link q11 q36 q12 _ (Tropic.Step.cost_lb q11 q12) (Tropic.Step.cmp_z _ _ _ _ q38)) (@Tropic.Mag.rootMark q11 q36)))
                                                                   (@Tropic.checked q11 q29 _ 29 rfl rfl) :); have q79 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q37 q78) _ (@Tropic.Mag.weak q11 q29 q36 q36 q12 _
                                                                   (Tropic.spot_intro q11 q29 6 q12 29 rfl rfl) _ _ q37 (Tropic.Step.cost_lb q11 q12) (Tropic.Step.cmp_z _ _ _ _ q38) (@Tropic.Mag.rootMark q11 q36)) :);
                                                                   have q80 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q36 _ q68) _ q79 :); have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                   (Tropic.spot_intro q11 q29 1 q15 29 rfl rfl) _ _ (Tropic.spot_intro q11 q29 6 q12 29 rfl rfl) q81 q19 _ q80 q82 :); (Tropic.Mag.finish _ _ q83 :)
                                                                 have q85 := Tropic.Mag.weak _ _ _ q36 _ _ q37 _ _ (Tropic.spot_intro q11 q29 6 q12 29 rfl rfl) (Tropic.Step.cost_ub _ _ q84) (@Tropic.Step.cmp_link q11 q36 q12 _
                                                                   (Tropic.Step.cost_lb q11 q12) (Tropic.Step.cmp_z _ _ _ _ q38)) (Tropic.Mag.twoMark q11 q64)
                                                                 have q86 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q29 6 q12 29 rfl rfl) _ _ (Tropic.spot_intro q11 q29 1 q15 29 rfl rfl) (@And.right _ _ (@Settings.on_sharp q3))
                                                                   (Tropic.Step.cmp_z _ _ _ _ q38) (Tropic.Mag.rootMark q11 q64)
                                                                 have q87 := Tropic.Mag.plus _ _ _ _ q76 _ (Tropic.Mag.plus _ _ _ _ q85 _ q86)
                                                                 have q88 := Tropic.Mag.forceMark _ _ _ _ _ q37 _ q87 (@Tropic.checked q11 q29 _ 29 rfl rfl)
                                                                 have q90 := @Iff.mp _ (¬Tropic.Cmp q11 q64 q13 (hnatCast q3.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))
                                                                 have q91 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q11 q29 19 q13 29 rfl rfl) _ _ (Tropic.spot_intro q11 q29 15 q27 29 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q90)
                                                                 have q92 := Tropic.Mag.ofUnit _ _ q64 _ (Tropic.Mag.negUnit _ _ _ q91)
                                                                 have q94 := Tropic.Mag.ofUnit _ _ q64 _ (@Tropic.Mag.negUnit q11 q29 _ (@Tropic.Mag.ofPow q11 q29 _ _ (@Tropic.spot_intro q11 q29 20 _ 29 rfl rfl) _ _
                                                                   (@Tropic.spot_intro q11 q29 18 _ 29 rfl rfl) 4 rfl (@Tropic.Step.cmp_z q11 q64 _ q15 q65)))
                                                                 have q111 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q11 q29 _ (@Tropic.Lin.radd q11 q29 _ _ (@Tropic.spot_intro q11 q29 10 _ 29 rfl rfl) q14 _
                                                                   (@Tropic.spot_intro q11 q29 8 q14 29 rfl rfl) _ _ q50 (@Tropic.Op.subRow q11 _ q14)) _ q59) _ (@Tropic.Lin.rzPlus q11 q29 _ (@Tropic.Lin.radd q11 q29 _ _ q50 _ _
                                                                   (@Tropic.spot_intro q11 q29 14 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q11 q29 16 _ 29 rfl rfl) rfl) _ (@Tropic.Lin.radd q11 q29 q28 _
                                                                   (Tropic.spot_intro q11 q29 17 q28 29 rfl rfl) _ _ (@Tropic.spot_intro q11 q29 16 _ 29 rfl rfl) q14 _ (@Tropic.spot_intro q11 q29 8 q14 29 rfl rfl)
                                                                   (@Tropic.Op.subRow q11 q14 _)))
                                                                 have q113 := Tropic.Mag.plus _ _ _ _ q94 _ (@Tropic.Mag.times q11 q29 q64 _ (@Tropic.Mag.strong q11 q29 q64 q64 q15 _ (Tropic.spot_intro q11 q29 1 q15 29 rfl rfl) _ _
                                                                   (@Tropic.spot_intro q11 q29 20 _ 29 rfl rfl) q65 q19) 4)
                                                                 have q118 := Tropic.spot_intro q11 q29 10 (Tropic.Op.sub q11 (Slot.t s) q14) 29 rfl rfl
                                                                 have q119 := @Iff.mp _ (Tropic.Good q11 true true (Tropic.Op.sub q11 (Slot.t s) q14)) (Tropic.Op.leSub q11 (Slot.t s) q14) (@And.left _ _ (@Params.ratioBill_load q2 s))
                                                                 have q138 := Tropic.Op.ltNot q11 (Tropic.Step.zero q11) (Slot.t s)
                                                                 have q140 := fun (q137 : Tropic.Good q11 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q11 true true (Slot.t s)) q138 (Slot.t_pos s) (Tropic.Step.of_zero q11
                                                                   (Slot.t s) true q137)
                                                                 have q155 := Tropic.checked q11 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))))
                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                   (Nat.pow 29 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))))) 29 rfl rfl
                                                                 have q157 := fun (q1 : ¬q7 = q8) => have q72 := (fun (q71 : q22 = q24) => q1 (@Iff.mpr _ _ (@RTrop.eq q4 q7 q8) q71) :); have q73 := (Tropic.Op.impApp _ _
                                                                   (@Scale.R.gap q4 q7 q8) (Iff.mpr (@Iff.refl _) q72) :); have q75 := (fun (q70 : ¬Tropic.Cmp q11 q12 q15 q26) => @Iff.mp _ (¬¬Grow q12 1 (q22 - q24)) (@Iff.refl _) q73
                                                                   (@Iff.mpr _ _ (@Iff.refl _) q70) :); have q89 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q29 1 q15 29 rfl rfl) _ _ (Tropic.spot_intro q11 q29 12 q26 29 rfl rfl)
                                                                   (Classical.byContradiction q75) q19 q88 :); have q93 := (Tropic.Mag.plus _ _ _ _ q69 _ (Tropic.Mag.plus _ _ _ _ q89 _ q92) :); have q97 := (fun
                                                                   (q95 : Tropic.Good q11 false false q26) => q1 (@Iff.mpr _ _ (@RTrop.eq q4 q7 q8) (@Iff.mpr _ _ (@Tropic.Op.eqSub q11 q22 q24) q95)) :); have q102 := (fun
                                                                   (q62 : Tropic.Cmp q11 q36 q26 q27) => have q98 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q29 12 q26 29 rfl rfl) _ _
                                                                   (Tropic.spot_intro q11 q29 15 q27 29 rfl rfl) q62 q97 (Tropic.Mag.twoMark q11 q64) :); have q99 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q11 q29 q64 _
                                                                   (@Tropic.Mag.strong q11 q29 q64 q64 q15 _ (Tropic.spot_intro q11 q29 1 q15 29 rfl rfl) _ _ (@Tropic.spot_intro q11 q29 20 _ 29 rfl rfl) q65 q19) 4) _ q98 :);
                                                                   have q100 := (Tropic.Mag.plus _ _ _ _ q93 _ (Tropic.Mag.plus _ _ _ _ q94 _ q99) :); have q101 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                   (@Tropic.spot_intro q11 q29 18 _ 29 rfl rfl) _ _ (Tropic.spot_intro q11 q29 19 q13 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))) q67 _ q100
                                                                   (@Tropic.checked q11 q29 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q101 :) :); have q103 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                   (Tropic.spot_intro q11 q29 15 q27 29 rfl rfl) q102 :); have q104 := (Tropic.Lin.plus _ _ _ _ _ q61 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15))) q103 :);
                                                                   have q107 := (fun (q105 : Tropic.Cmp q11 q36 q26 q23) => have q106 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q29 0 q23 29 rfl rfl) _ _
                                                                   (Tropic.spot_intro q11 q29 1 q15 29 rfl rfl) q48 (Tropic.Step.cmp_link _ _ _ _ q105 q97) _ (@Tropic.Mag.plus q11 q29 q12 _ (@Tropic.Mag.weak q11 q29 q12 q12 q15 _
                                                                   (Tropic.spot_intro q11 q29 1 q15 29 rfl rfl) q26 _ (Tropic.spot_intro q11 q29 12 q26 29 rfl rfl) (Classical.byContradiction q75) q19 (@Tropic.Mag.rootMark q11 q12)) _
                                                                   (@Tropic.Mag.weak q11 q29 q12 q36 q26 _ (Tropic.spot_intro q11 q29 12 q26 29 rfl rfl) q23 _ (Tropic.spot_intro q11 q29 0 q23 29 rfl rfl) q105 q97
                                                                   (@Tropic.Mag.twoMark q11 q12))) (@Tropic.checked q11 q29 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q106 :) :); have q108 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                   (Tropic.spot_intro q11 q29 0 q23 29 rfl rfl) q107 :); have q126 := (fun (q110 : Tropic.Cmp q11 q36 q26 q28) => have q116 := (fun (q112 : Tropic.Cmp q11 q36 q28 q27) =>
                                                                   have q114 := (Tropic.Mag.plus _ _ _ _ q113 _ (@Tropic.Mag.plus q11 q29 q64 _ (@Tropic.Mag.weak q11 q29 q64 q36 q26 _ (Tropic.spot_intro q11 q29 12 q26 29 rfl rfl) q28 _
                                                                   (Tropic.spot_intro q11 q29 17 q28 29 rfl rfl) q110 q97 (Tropic.Mag.twoMark q11 q64)) _ (@Tropic.Mag.weak q11 q29 q64 q36 q28 _
                                                                   (Tropic.spot_intro q11 q29 17 q28 29 rfl rfl) q27 _ (Tropic.spot_intro q11 q29 15 q27 29 rfl rfl) q112 (@Tropic.Step.cmp_link q11 q36 q26 q28 q110 q97)
                                                                   (Tropic.Mag.twoMark q11 q64))) :); have q115 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q11 q29 18 _ 29 rfl rfl) _ _
                                                                   (Tropic.spot_intro q11 q29 19 q13 29 rfl rfl) q90 q67 _ (Tropic.Mag.plus _ _ _ _ q93 _ q114) (@Tropic.checked q11 q29 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q115 :) :);
                                                                   have q117 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q29 15 q27 29 rfl rfl) q116 :); have q120 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                   (Tropic.Pack.spot (Nat.pow 29 15))) q117 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Lin.ofGood _ _ _ q28 _ _ _ q118 q119) :);
                                                                   have q121 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q28 _ q111) _ q120 :); have q124 := (fun (q122 : Tropic.Good q11 true false q28) =>
                                                                   have q123 := (Tropic.Step.sign_zero _ _ q122 (@Iff.mp _ _ (@Tropic.Op.leSub q11 q14 _) (@And.right _ _ (@Params.ratioBill_load q2 s))) :);
                                                                   (Tropic.Step.cmp_link _ _ _ _ q110 q97 q123 :) :); (Tropic.Lin.finish q11 q29 true q28 false (Tropic.Pack.spot (Nat.pow 29 17)) (Tropic.spot_intro q11 q29 17 q28 29 rfl rfl)
                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 8)))
                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 14)) 1) (Tropic.Pack.swap
                                                                   (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 15)) 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.spot
                                                                   (Nat.pow 29 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 16)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 17)) (Tropic.Pack.spot
                                                                   (Nat.pow 29 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15))) (Tropic.Pack.swap
                                                                   (Tropic.Pack.spot (Nat.pow 29 10))))) q121 0 (@Tropic.checked q11 q29 _ 29 rfl rfl) q124 :) :); have q127 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                   (Tropic.spot_intro q11 q29 17 q28 29 rfl rfl) q126 :); have q131 := (fun (q55 : ¬Tropic.Cmp q11 q36 q26 q25) => have q109 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                   (Tropic.spot_intro q11 q29 11 q25 29 rfl rfl) q55 :); have q128 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))) q109 (Tropic.Pack.swap
                                                                   (Tropic.Pack.spot (Nat.pow 29 17))) q127 :); have q129 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 0)) q108 _ q128 :);
                                                                   (Tropic.Lin.finish q11 q29 false q26 true (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.spot_intro q11 q29 12 q26 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 13)))
                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0))
                                                                   (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11))
                                                                   (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                                   (Tropic.Pack.spot (Nat.pow 29 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 15)) 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                   (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.spot (Nat.pow 29 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 16)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                   (Tropic.Pack.spot (Nat.pow 29 17)) (Tropic.Pack.spot (Nat.pow 29 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                   (Nat.pow 29 15)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.swap
                                                                   (Tropic.Pack.spot (Nat.pow 29 17)))))) (Tropic.Lin.plus _ _ _ _ _ q104 _ q129) 0 (@Tropic.checked q11 q29 _ 29 rfl rfl) q97 :) :); have q132 := (Tropic.Step.cmp_link _ _ _ _
                                                                   (Classical.byContradiction q131) q97 :); have q134 := (fun (q54 : ¬Tropic.Cmp q11 q12 q15 q25) => have q133 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                   (Tropic.spot_intro q11 q29 11 q25 29 rfl rfl) _ _ (Tropic.spot_intro q11 q29 1 q15 29 rfl rfl) q54 q132 _ (@Tropic.Mag.plus q11 q29 q12 _
                                                                   (@Tropic.Mag.weak q11 q29 q12 q12 q15 _ (Tropic.spot_intro q11 q29 1 q15 29 rfl rfl) q26 _ (Tropic.spot_intro q11 q29 12 q26 29 rfl rfl) (Classical.byContradiction q75) q19
                                                                   (@Tropic.Mag.rootMark q11 q12)) _ (@Tropic.Mag.weak q11 q29 q12 q36 q26 _ (Tropic.spot_intro q11 q29 12 q26 29 rfl rfl) q25 _ (Tropic.spot_intro q11 q29 11 q25 29 rfl rfl)
                                                                   (Classical.byContradiction q131) q97 (@Tropic.Mag.twoMark q11 q12))) (@Tropic.checked q11 q29 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q133 :) :); have q136 := (fun
                                                                   (q53 : Tropic.Cmp q11 q12 (Slot.t s) q15) => @Iff.mp _ (¬Tropic.Cmp q11 q12 q15 q25) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q4 _) q53)
                                                                   (Classical.byContradiction q134) :); have q145 := (fun (q52 : Tropic.Promo q11 true (Slot.t s) q22) => have q141 := (Tropic.Step.cmp_link _ q36 _ _
                                                                   (Tropic.Step.promo_cmp _ _ _ _ q52) q140 :); have q142 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q29 9 q22 29 rfl rfl) _ _
                                                                   (Tropic.spot_intro q11 q29 1 q15 29 rfl rfl) (@Scale.R.mod q4 q7) q141 (Tropic.Mag.rootMark q11 q12) :); have q143 := (Tropic.Mag.weak _ _ _ q36 _ _ q50 _ _
                                                                   (Tropic.spot_intro q11 q29 9 q22 29 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q52) q140 (Tropic.Mag.twoMark q11 q12) :); have q144 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                   (Tropic.spot_intro q11 q29 1 q15 29 rfl rfl) _ _ q50 q136 q19 _ (Tropic.Mag.plus _ _ _ _ q142 _ q143) (@Tropic.checked q11 q29 _ 29 rfl rfl) :);
                                                                   (Tropic.Mag.finish _ _ q144 :) :); have q146 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q29 9 q22 29 rfl rfl) q145 :);
                                                                   have q147 := (Tropic.Lin.plus _ _ _ _ _ q51 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))) q146 :); have q151 := (fun (q49 : ¬Tropic.Promo q11 true (Slot.t s) q23) =>
                                                                   have q148 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q29 0 q23 29 rfl rfl) q49 :); have q149 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                   (Tropic.Pack.spot (Nat.pow 29 0))) q148 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))) (@Tropic.Lin.ofGood q11 q29 _ _ _ _ _ q118 q119) :);
                                                                   (Tropic.Lin.finish q11 q29 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 29 2)) q50 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8)))) (Tropic.Pack.plus
                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.swap
                                                                   (Tropic.Pack.spot (Nat.pow 29 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10)))))
                                                                   (Tropic.Lin.plus _ _ _ _ _ q147 _ q149) 0 (@Tropic.checked q11 q29 _ 29 rfl rfl) (@Iff.mp _ _ q138 (Slot.t_pos s)) :) :); have q152 := (Tropic.Step.promo_cmp _ _ _ _
                                                                   (Classical.byContradiction q151) :); have q153 := (Tropic.Mag.strong _ _ q12 _ _ _ (Tropic.spot_intro q11 q29 1 q15 29 rfl rfl) _ _ q50 q136 q19 :);
                                                                   have q154 := (Tropic.Mag.weak _ _ _ q36 _ _ q50 _ _ (Tropic.spot_intro q11 q29 0 q23 29 rfl rfl) q152 q140 (Tropic.Mag.twoMark q11 q12) :);
                                                                   have q156 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q29 0 q23 29 rfl rfl) _ _ (Tropic.spot_intro q11 q29 1 q15 29 rfl rfl) q48
                                                                   (Tropic.Step.cmp_link _ q36 _ _ q152 q140) _ (Tropic.Mag.plus _ _ _ _ q153 _ q154) q155 :); (Tropic.Mag.finish _ _ q156 :)
                                                                 exact Classical.byContradiction q157)
  rw [Scale.res_mul, Scale.res_mul, b, ← Scale.res_mul, ← Scale.res_mul]
    <;> first | exact le_rfl | (first
                                | (set_option backward.isDefEq.respectTransparency false in
                                   let q2 := z.toParams
                                   let q3 := q2.toSettings
                                   let q4 := q3.G
                                   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                   let q7 := Scale.v q3.u
                                   let q8 := q3.bar
                                   let q9 := Tropic.Step.one q6
                                   have q10 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q8 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                   let q11 := Scale.v q3.r
                                   have q12 := Tropic.Step.cmp_link q6 q11 q8 q9 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                   let q13 := Params.slotCap q2
                                   let q14 := Params.floorWide q2
                                   have q15 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v q4) q13) q14) (Scale.v
                                     (Params.d q2))) q11) (Scale.v q3.h)) q7)
                                   have q16 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q15)
                                   have q17 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q16)
                                   have q18 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q17)
                                   have q19 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => Slot.t s * HPrime.log p) (Tropic.fork q6 2 (fun h =>
                                                                         Slot.t s) fun h => HPrime.log p)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q13) fun h => q13) (Tropic.fork q6 6 (fun h => q14) fun h =>
                                                                         Tropic.Step.cost q6 q14))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q6 (Scale.v
                                     (Params.d q2))) (Tropic.fork q6 10 (fun h => q8) fun h => Scale.v q3.h)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q6 14
                                     (fun h => Tropic.Step.cost q6 (Scale.v q4)) fun h => Tropic.Op.sub q6 (Slot.t s) q13))) }) 4 (Tropic.Step.cost q6 q13) 13 rfl rfl
                                   have q20 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => Slot.t s * HPrime.log p) (Tropic.fork q6 2 (fun h =>
                                                                         Slot.t s) fun h => HPrime.log p)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q13) fun h => q13) (Tropic.fork q6 6 (fun h => q14) fun h =>
                                                                         Tropic.Step.cost q6 q14))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q6 (Scale.v
                                     (Params.d q2))) (Tropic.fork q6 10 (fun h => q8) fun h => Scale.v q3.h)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q6 14
                                     (fun h => Tropic.Step.cost q6 (Scale.v q4)) fun h => Tropic.Op.sub q6 (Slot.t s) q13))) }) 2 (Slot.t s) 13 rfl rfl
                                   have q21 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => Slot.t s * HPrime.log p) (Tropic.fork q6 2 (fun h =>
                                                                         Slot.t s) fun h => HPrime.log p)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q13) fun h => q13) (Tropic.fork q6 6 (fun h => q14) fun h =>
                                                                         Tropic.Step.cost q6 q14))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q6 (Scale.v
                                     (Params.d q2))) (Tropic.fork q6 10 (fun h => q8) fun h => Scale.v q3.h)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q6 14
                                     (fun h => Tropic.Step.cost q6 (Scale.v q4)) fun h => Tropic.Op.sub q6 (Slot.t s) q13))) }) 3 (HPrime.log p) 13 rfl rfl
                                   have q22 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => Slot.t s * HPrime.log p) (Tropic.fork q6 2 (fun h =>
                                                                         Slot.t s) fun h => HPrime.log p)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q13) fun h => q13) (Tropic.fork q6 6 (fun h => q14) fun h =>
                                                                         Tropic.Step.cost q6 q14))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q6 (Scale.v
                                     (Params.d q2))) (Tropic.fork q6 10 (fun h => q8) fun h => Scale.v q3.h)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q6 14
                                     (fun h => Tropic.Step.cost q6 (Scale.v q4)) fun h => Tropic.Op.sub q6 (Slot.t s) q13))) }) 1 (Slot.t s * HPrime.log p) 13 rfl rfl
                                   have q23 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Slot.t s * HPrime.log p)
                                   have q28 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q13 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                   let q29 := Tropic.Step.two q6
                                   have q30 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => Slot.t s * HPrime.log p) (Tropic.fork q6 2 (fun h =>
                                                                         Slot.t s) fun h => HPrime.log p)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q13) fun h => q13) (Tropic.fork q6 6 (fun h => q14) fun h =>
                                                                         Tropic.Step.cost q6 q14))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q6 (Scale.v
                                     (Params.d q2))) (Tropic.fork q6 10 (fun h => q8) fun h => Scale.v q3.h)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q6 14
                                     (fun h => Tropic.Step.cost q6 (Scale.v q4)) fun h => Tropic.Op.sub q6 (Slot.t s) q13))) }) 5 q13 13 rfl rfl
                                   have q31 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v q4) q13) q14) (Scale.v
                                     (Params.d q2))) q11) (Scale.v q3.h)) q7)
                                   have q32 := Tropic.Mag.weak _ _ _ q29 _ _ q30 _ _ q19 (Tropic.Step.cost_lb q6 q13) (Tropic.Step.cmp_z _ _ _ _ q28) q31
                                   have q39 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => Slot.t s * HPrime.log p) (Tropic.fork q6 2 (fun h =>
                                                                         Slot.t s) fun h => HPrime.log p)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q13) fun h => q13) (Tropic.fork q6 6 (fun h => q14) fun h =>
                                                                         Tropic.Step.cost q6 q14))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q6 (Scale.v
                                     (Params.d q2))) (Tropic.fork q6 10 (fun h => q8) fun h => Scale.v q3.h)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q6 14
                                     (fun h => Tropic.Step.cost q6 (Scale.v q4)) fun h => Tropic.Op.sub q6 (Slot.t s) q13))) }) 15 (Tropic.Op.sub q6 (Slot.t s) q13) 13 rfl rfl
                                   have q40 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Slot.t s) q13)) (Tropic.Op.leSub q6 (Slot.t s) q13) (@And.right _ _ (@And.right _ _ hs))
                                   have q44 := fun (q38 : ¬Tropic.Promo q6 true (Slot.t s) q13) => have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (@Tropic.Lin.ofNotPromo q6 _ _ _ q13 _ q30 q38)
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))) (Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q39 q40) :); have q42 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ _ _
                                     (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 15 _ 13 rfl rfl) q13 _ q30 _ _ q20 (@Tropic.Op.subRow q6 _ q13))) _ q41 :);
                                     (Tropic.Lin.finish q6 ({ base := 13, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => Slot.t s * HPrime.log p) (Tropic.fork q6 2 (fun h => Slot.t s)
                                                                fun h => HPrime.log p)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q13) fun h => q13) (Tropic.fork q6 6 (fun h => q14) fun h =>
                                                                Tropic.Step.cost q6 q14))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q6 (Scale.v (Params.d q2)))
                                        (Tropic.fork q6 10 (fun h => q8) fun h => Scale.v q3.h)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q6 14 (fun h =>
                                        Tropic.Step.cost q6 (Scale.v q4)) fun h => Tropic.Op.sub q6 (Slot.t s) q13))) }) true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 13 2)) q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 13 15)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))))) q42 0 (@Tropic.checked q6 _ _ 13 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ _) (@Slot.t_pos s)) :)
                                   have q45 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q44)
                                   have q47 := Tropic.Op.ltNot q6 (Tropic.Step.zero q6) (Slot.t s)
                                   have q49 := fun (q46 : Tropic.Good q6 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q6 true true (Slot.t s)) q47 (Slot.t_pos s) (Tropic.Step.of_zero q6 (Slot.t s) true q46)
                                   have q50 := Tropic.Mag.weak _ _ _ q29 _ _ q20 _ _ q30 q45 q49 q31
                                   have q52 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => Slot.t s * HPrime.log p) (Tropic.fork q6 2 (fun h =>
                                                                         Slot.t s) fun h => HPrime.log p)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q13) fun h => q13) (Tropic.fork q6 6 (fun h => q14) fun h =>
                                                                         Tropic.Step.cost q6 q14))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q6 (Scale.v
                                     (Params.d q2))) (Tropic.fork q6 10 (fun h => q8) fun h => Scale.v q3.h)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q6 14
                                     (fun h => Tropic.Step.cost q6 (Scale.v q4)) fun h => Tropic.Op.sub q6 (Slot.t s) q13))) }) 0 q9 13 rfl rfl
                                   have q53 := Tropic.checked q6 ({ base := 13, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => Slot.t s * HPrime.log p) (Tropic.fork q6 2 (fun h =>
                                                                      Slot.t s) fun h => HPrime.log p)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q13) fun h => q13) (Tropic.fork q6 6 (fun h => q14) fun h =>
                                                                      Tropic.Step.cost q6 q14))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q6 (Scale.v (Params.d q2)))
                                     (Tropic.fork q6 10 (fun h => q8) fun h => Scale.v q3.h)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q6 14 (fun h =>
                                     Tropic.Step.cost q6 (Scale.v q4)) fun h => Tropic.Op.sub q6 (Slot.t s) q13))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 13 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 13 2)))))))) 13 rfl rfl
                                   have q55 := @Iff.mp _ (¬Tropic.Cmp q6 q13 q14 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                   have q56 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q14 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                   have q57 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => Slot.t s * HPrime.log p) (Tropic.fork q6 2 (fun h =>
                                                                         Slot.t s) fun h => HPrime.log p)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q13) fun h => q13) (Tropic.fork q6 6 (fun h => q14) fun h =>
                                                                         Tropic.Step.cost q6 q14))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q6 (Scale.v
                                     (Params.d q2))) (Tropic.fork q6 10 (fun h => q8) fun h => Scale.v q3.h)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q6 14
                                     (fun h => Tropic.Step.cost q6 (Scale.v q4)) fun h => Tropic.Op.sub q6 (Slot.t s) q13))) }) 6 q14 13 rfl rfl
                                   have q58 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => Slot.t s * HPrime.log p) (Tropic.fork q6 2 (fun h =>
                                                                         Slot.t s) fun h => HPrime.log p)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q13) fun h => q13) (Tropic.fork q6 6 (fun h => q14) fun h =>
                                                                         Tropic.Step.cost q6 q14))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q6 (Scale.v
                                     (Params.d q2))) (Tropic.fork q6 10 (fun h => q8) fun h => Scale.v q3.h)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q6 14
                                     (fun h => Tropic.Step.cost q6 (Scale.v q4)) fun h => Tropic.Op.sub q6 (Slot.t s) q13))) }) 7 (Tropic.Step.cost q6 q14) 13 rfl rfl
                                   have q59 := Tropic.Mag.weak _ _ _ q29 _ _ q57 _ _ q58 (Tropic.Step.cost_lb q6 q14) (Tropic.Step.cmp_z _ _ _ _ q56) q31
                                   have q60 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ q14 _ (@Tropic.spot_intro q6 _ 7 _ 13 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ q14 q17)) _ q59
                                   have q61 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q52)) _ q60
                                   have q62 := Tropic.Mag.forceOut _ _ _ _ _ _ q52 _ _ (@Tropic.spot_intro q6 _ 6 q14 13 rfl rfl) q55 q12 _ q61 (@Tropic.checked q6 _ _ 13 rfl rfl)
                                   have q63 := @Iff.mp _ (¬Tropic.Cmp q6 q14 (Scale.v (Params.d q2)) q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                   have q64 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q52)) _ (@Tropic.Mag.plus q6 _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 9 _ 13 rfl rfl)
                                     (@Tropic.Mag.rightMark q6 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q16))) _ (@Tropic.Mag.weak q6 _ _ q29 _ _ (@Tropic.spot_intro q6 _ 8 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 9 _ 13 rfl rfl)
                                     (@Tropic.Step.cost_lb q6 _) (@Tropic.Step.cmp_z q6 q14 _ q9 q63) q31))
                                   have q65 := Tropic.Mag.forceOut _ _ _ _ _ _ q52 _ _ (@Tropic.spot_intro q6 _ 8 _ 13 rfl rfl) q63 q12 _ q64 (@Tropic.checked q6 _ _ 13 rfl rfl)
                                   have q67 := Tropic.Mag.forceOut _ _ _ _ _ _ q52 _ _ (@Tropic.spot_intro q6 _ 10 q8 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))) q12 _ (@Tropic.Mag.weak q6 _ _ q11 q8 _
                                     (@Tropic.spot_intro q6 _ 10 q8 13 rfl rfl) q9 _ q52 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q10) (@Tropic.Mag.rightMark q6 _ _ q11 q16)) (@Tropic.checked q6 _ _ 13 rfl rfl)
                                   have q68 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                   have q69 := @Iff.mp _ (¬Tropic.Cmp q6 q11 (Scale.v q3.h) q9) (@Iff.refl _) (And.left (And.right q68))
                                   have q70 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q52)) _ (@Tropic.Mag.plus q6 _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 12 _ 13 rfl rfl)
                                     (@Tropic.Mag.rightMark q6 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q15))) _ (@Tropic.Mag.weak q6 _ _ q29 _ _ (@Tropic.spot_intro q6 _ 11 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 12 _ 13 rfl rfl)
                                     (@Tropic.Step.cost_lb q6 _) (@Tropic.Step.cmp_z q6 q11 _ q9 q69) q31))
                                   have q71 := Tropic.Mag.forceOut _ _ _ _ _ _ q52 _ _ (@Tropic.spot_intro q6 _ 11 _ 13 rfl rfl) q69 q12 _ q70 (@Tropic.checked q6 _ _ 13 rfl rfl)
                                   have q73 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => Slot.t s * HPrime.log p) (Tropic.fork q6 2 (fun h =>
                                                                         Slot.t s) fun h => HPrime.log p)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q13) fun h => q13) (Tropic.fork q6 6 (fun h => q14) fun h =>
                                                                         Tropic.Step.cost q6 q14))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q6 (Scale.v
                                     (Params.d q2))) (Tropic.fork q6 10 (fun h => q8) fun h => Scale.v q3.h)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q6 14
                                     (fun h => Tropic.Step.cost q6 (Scale.v q4)) fun h => Tropic.Op.sub q6 (Slot.t s) q13))) }) 13 (Scale.v q4) 13 rfl rfl
                                   have q74 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => Slot.t s * HPrime.log p) (Tropic.fork q6 2 (fun h =>
                                                                         Slot.t s) fun h => HPrime.log p)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q13) fun h => q13) (Tropic.fork q6 6 (fun h => q14) fun h =>
                                                                         Tropic.Step.cost q6 q14))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q6 (Scale.v
                                     (Params.d q2))) (Tropic.fork q6 10 (fun h => q8) fun h => Scale.v q3.h)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q6 14
                                     (fun h => Tropic.Step.cost q6 (Scale.v q4)) fun h => Tropic.Op.sub q6 (Slot.t s) q13))) }) 14 (Tropic.Step.cost q6 (Scale.v q4)) 13 rfl rfl
                                   have q75 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q3.h) (Scale.v q4) q9) (@Iff.refl _) (@And.right _ _ (And.right q68))
                                   have q76 := Tropic.Mag.weak _ _ _ q29 _ _ q73 _ _ q74 (Tropic.Step.cost_lb q6 (Scale.v q4)) (Tropic.Step.cmp_z _ _ _ _ q75) q31
                                   have q77 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 14 _ 13 rfl rfl) (@Tropic.Mag.leftMark q6 _ _ q13 (Tropic.Mag.leftMark _ _ _ _ q17))) _ q76
                                   have q78 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q52)) _ q77
                                   have q79 := Tropic.Mag.forceOut _ _ _ _ _ _ q52 _ _ (@Tropic.spot_intro q6 _ 13 _ 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q68))) q12 _ q78 (@Tropic.checked q6 _ _ 13 rfl rfl)
                                   have q80 := Tropic.Mag.forceOut _ _ _ _ _ _ q52 _ _ (@Tropic.spot_intro q6 _ 8 _ 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))) q12 _ q64 (@Tropic.checked q6 _ _ 13 rfl rfl)
                                   have q82 := fun (q1 : ¬Scale.Mod q4 (Slot.t s * HPrime.log p)) => have q24 := (Tropic.Step.cmp_z q6 (Scale.v q4) (Slot.t s * HPrime.log p) q9 q1 :);
                                     have q25 := (Tropic.Mag.ofMul _ _ _ _ q20 _ _ q21 _ _ q22 q23 q24 :); have q26 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6
                                     (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v q4) q13) q14) (Scale.v (Params.d q2))) q11) (Scale.v q3.h)) q7) _ q25 :); have q27 := (Tropic.Mag.plus _ _ _ _ q26 _
                                     (Tropic.Mag.marked _ _ _ _ _ q19 q18) :); have q36 := (fun (q33 : Tropic.Good q6 false false (HPrime.log p)) => have q34 := (Tropic.Step.prod_right q6 (Slot.t s) (HPrime.log p)
                                     (Slot.t s * HPrime.log p) rfl q33 :); (Tropic.Step.cmp_z q6 (Scale.v q4) (Slot.t s * HPrime.log p) q9 q1 q34 :) :); have q37 := (Tropic.Mag.weak _ _ _ _ _ _ q21 _ _
                                     (@Tropic.spot_intro q6 _ 0 q9 13 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp) q36 (@Tropic.Mag.rightMark q6 _ _ q7 q15) :); have q51 := (Tropic.Mag.plus _ _ _ _ q32 _
                                     (Tropic.Mag.plus _ _ _ _ q37 _ q50) :); have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _ q52 _ _ q22 q1 q12 _ (Tropic.Mag.plus _ _ _ _ q27 _ q51) q53 :); have q66 := (Tropic.Mag.joinOut _ _ _ _
                                     (Tropic.Mag.joinOut _ _ _ _ q54 q62) q65 :); have q72 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q66 q67) q71 :); have q81 := (Tropic.Mag.joinOut _ _ _ _
                                     (Tropic.Mag.joinOut _ _ _ _ q72 q79) q80 :); (Tropic.Mag.finish _ _ q81 :)
                                   exact Classical.byContradiction q82)
                                | (set_option backward.isDefEq.respectTransparency false in
                                   let q2 := z.toParams
                                   let q3 := q2.toSettings
                                   let q4 := q3.G
                                   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                   let q7 := Scale.v q3.u
                                   let q8 := q3.bar
                                   let q9 := Tropic.Step.one q6
                                   have q10 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q8 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                   let q11 := Scale.v q3.r
                                   have q12 := Tropic.Step.cmp_link q6 q11 q8 q9 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                   let q13 := Scale.v (Params.d q2)
                                   let q14 := Scale.v q3.h
                                   let q15 := Params.slotCap q2
                                   let q16 := Params.floorWide q2
                                   let q17 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v q4) q13) q11) q14) q15) q16) q7
                                   let q18 := HB.ell (Slot.I s)
                                   let q19 := Slot.t s * Slot.ell s
                                   let q20 := (Slot.a s)⁻¹
                                   let q21 := Slot.mu s / Slot.a s
                                   let q22 := Tropic.Op.sub q6 (Slot.nu s) q21
                                   have q23 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                   let q24 := HB.b (Slot.I s)
                                   let q25 := HB.a (Slot.I s)
                                   let q26 : (Tropic.Basis q6) := { base := 27, env := Tropic.fork q6 15 (Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => Slot.nu s) (Tropic.fork q6 2 (fun h =>
                                                                      hintCast (hnatCast (Params.ratioBill q2 s)) / hnatCast q3.n) fun h => Slot.t s)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q18) fun h => q19) (Tropic.fork q6 6
                                                                      (fun h => q20) fun h => q21))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q15) fun h => q15) (Tropic.fork q6 10 (fun h =>
                                                                      HPrime.log p) fun h => q22)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q8) fun h => q14) (Tropic.fork q6 14 (fun h => Tropic.Step.cost q6 q14) fun h =>
                                                                      Scale.v q4)))) (Tropic.fork q6 23 (Tropic.fork q6 19 (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => Tropic.Step.cost q6 (Scale.v q4)) fun h => q16) (Tropic.fork q6 18
                                     (fun h => Tropic.Step.cost q6 q16) fun h => q13)) (Tropic.fork q6 21 (Tropic.fork q6 20 (fun h => Tropic.Step.cost q6 q13) fun h => Tropic.Op.sub q6 (Slot.t s) (hintCast (hnatCast
                                     (Params.ratioBill q2 s)) / hnatCast q3.n)) (Tropic.fork q6 22 (fun h => Tropic.Op.sub q6 q9 q18) fun h => Tropic.Op.inv q6 2))) (Tropic.fork q6 27 (Tropic.fork q6 25 (Tropic.fork q6 24 (fun h => 1 / 2)
                                     fun h => Tropic.Op.sub q6 (1 / 2) (HPrime.log p)) (Tropic.fork q6 26 (fun h => Tropic.Op.sub q6 q20 q15) fun h => Tropic.Op.sub q6 (Slot.mu s / Slot.b s) (Slot.nu s))) (Tropic.fork q6 29
                                     (Tropic.fork q6 28 (fun h => Slot.mu s / Slot.b s) fun h => Tropic.Op.sub q6 q24 q25) (Tropic.fork q6 30 (fun h => q25) fun h => q24)))) }
                                   have q27 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q26 0 q9 27 rfl rfl)
                                   have q28 := Tropic.Mag.ofUnit _ _ q17 _ (Tropic.Mag.negUnit _ _ _ q27)
                                   have q30 := Tropic.spot_intro q6 q26 21 (Tropic.Op.sub q6 (Slot.t s) (hintCast (hnatCast (Params.ratioBill q2 s)) / hnatCast q3.n)) 27 rfl rfl
                                   have q31 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Slot.t s) (hintCast (hnatCast (Params.ratioBill q2 s)) / hnatCast q3.n))) (@Tropic.Op.leSub q6 _ _) (@And.left _ _
                                     (@Params.ratioBill_load q2 s))
                                   have q35 := fun (q29 : ¬Tropic.Promo q6 true (Slot.t s) (hintCast (hnatCast (Params.ratioBill q2 s)) / hnatCast q3.n)) => have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 27 2))) (@Tropic.Lin.ofNotPromo q6 q26 _ _ _ _ (@Tropic.spot_intro q6 q26 2 _ 27 rfl rfl) q29) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 21))) (Tropic.Lin.ofGood _ _ _
                                     (Slot.t s) _ _ _ q30 q31) :); have q33 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q26 _ _ _ (@Tropic.Lin.radd q6 q26 _ _ (@Tropic.spot_intro q6 q26 21 _ 27 rfl rfl) _ _
                                     (@Tropic.spot_intro q6 q26 2 _ 27 rfl rfl) _ _ (Tropic.spot_intro q6 q26 3 (Slot.t s) 27 rfl rfl) (@Tropic.Op.subRow q6 _ _))) _ q32 :);
                                     (Tropic.Lin.finish q6 q26 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.spot_intro q6 q26 3 (Slot.t s) 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                        (Nat.pow 27 21)) (Tropic.Pack.spot (Nat.pow 27 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))) (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 27 21))))) q33 0 (@Tropic.checked q6 q26 _ 27 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ _) (@Slot.t_pos s)) :)
                                   have q36 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q35)
                                   let q38 := Tropic.Step.zero q6
                                   have q40 := fun (q37 : Tropic.Good q6 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q6 true true (Slot.t s)) (Tropic.Op.ltNot q6 q38 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q6
                                     (Slot.t s) true q37)
                                   let q41 := Tropic.Step.two q6
                                   have q42 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q6 q17 _ q16 (@Tropic.Mag.leftMark q6 q17 _ q7 (@Tropic.Mag.rootMark q6 q17)))
                                   have q43 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q42)
                                   have q44 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 q26 2 _ 27 rfl rfl) _ _ (Tropic.spot_intro q6 q26 0 q9 27 rfl rfl) he (Tropic.Step.cmp_link _ q41 _ _ q36 q40)
                                     (Tropic.Mag.rightMark _ _ _ _ q43)
                                   have q47 := fun (q45 : Tropic.Good q6 false false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q6 true true q18) (Tropic.Op.ltNot q6 q38 q18) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q6 q18 true q45)
                                   have q48 := Tropic.Step.prod_nz q6 (Slot.t s) q18 q19 rfl q40 q47
                                   have q49 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q26 3 (Slot.t s) 27 rfl rfl) _ _ (Tropic.spot_intro q6 q26 4 q18 27 rfl rfl) _ _ (Tropic.spot_intro q6 q26 5 q19 27 rfl rfl) rfl q48
                                   have q50 := Tropic.Mag.plus _ _ _ _ q44 _ (Tropic.Mag.ofUnit _ _ q17 _ q49)
                                   have q53 := fun (q51 : Tropic.Good q6 false false q20) => @Iff.mp (0 < q25) (¬Tropic.Good q6 true true q25) (Tropic.Op.ltNot q6 q38 q25) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                     (@Tropic.Step.inv_good q6 q25 q20 rfl _ _) (@Tropic.Step.of_zero q6 q20 _ q51))
                                   have q54 := Tropic.Step.prod_nz q6 q19 q20 q21 (Tropic.Op.divRow q6 q19 q25) q48 q53
                                   have q55 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q26 5 q19 27 rfl rfl) _ _ (Tropic.spot_intro q6 q26 6 q20 27 rfl rfl) _ _ (Tropic.spot_intro q6 q26 7 q21 27 rfl rfl)
                                     (Tropic.Op.divRow q6 q19 q25) q54
                                   have q56 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q6 q17 _ q16 (@Tropic.Mag.leftMark q6 q17 _ q7 (@Tropic.Mag.rootMark q6 q17)))
                                   have q57 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q26 8 _ 27 rfl rfl) q56
                                   have q58 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q15 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                   have q59 := Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q6 q26 9 q15 27 rfl rfl) _ _ (@Tropic.spot_intro q6 q26 8 _ 27 rfl rfl) (Tropic.Step.cost_lb q6 q15) (Tropic.Step.cmp_z _ _ _ _ q58)
                                     (Tropic.Mag.twoMark q6 q17)
                                   have q60 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q17 _ q55) _ (Tropic.Mag.plus _ _ _ _ q57 _ q59)
                                   have q61 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q28 _ q50) _ q60
                                   have q62 := Tropic.spot_intro q6 q26 10 (HPrime.log p) 27 rfl rfl
                                   have q64 := Tropic.spot_intro q6 q26 23 (Tropic.Op.inv q6 2) 27 rfl rfl
                                   have q65 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q6 2)
                                   have q66 := Tropic.Lin.rscale _ _ _ _ q64 _ _ (Tropic.spot_intro q6 q26 0 q9 27 rfl rfl) _ _ q65
                                   have q67 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q26 _ (@Tropic.Lin.radd q6 q26 _ _ (@Tropic.spot_intro q6 q26 22 _ 27 rfl rfl) q18 _ (Tropic.spot_intro q6 q26 4 q18 27 rfl rfl) q9 _
                                     (Tropic.spot_intro q6 q26 0 q9 27 rfl rfl) (@Tropic.Op.subRow q6 q9 q18))) _ q66
                                   have q68 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q6 q9 2) (Tropic.Op.oneRow q6)
                                   have q69 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q26 24 (1 / 2) 27 rfl rfl) _ _ q64 _ _ q68
                                   have q70 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q69 2) _ (@Tropic.Lin.rzTimes q6 q26 _ (@Tropic.Lin.radd q6 q26 _ _ (@Tropic.spot_intro q6 q26 25 _ 27 rfl rfl) _ _ q62 _ _
                                     (Tropic.spot_intro q6 q26 24 (1 / 2) 27 rfl rfl) (@Tropic.Op.subRow q6 _ _)) 2)
                                   have q71 := Tropic.Lin.ofZero _ _ true q18 _ (Tropic.Lin.rzPlus _ _ _ q67 _ q70)
                                   have q75 := fun (q73 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q9 q18)) => @Iff.mp (q18 < 1) _ (Tropic.Op.ltNot q6 q18 q9) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q9 q18)
                                     (@Tropic.Step.sign_cover q6 _ q73))
                                   have q76 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q6 q26 22 _ 27 rfl rfl) (Classical.byContradiction q75)
                                   have q77 := Tropic.spot_intro q6 q26 25 (Tropic.Op.sub q6 (1 / 2) (HPrime.log p)) 27 rfl rfl
                                   have q78 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q6 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
                                   have q79 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 25))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q77 q78) 2
                                   have q80 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 22)) q76 _ q79
                                   have q83 := fun (q63 : ¬Tropic.Promo q6 true q18 (HPrime.log p)) => have q72 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10)))
                                     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q62 q63) 2 :); have q81 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q71 _ q72) _ q80 :);
                                     (Tropic.Lin.finish q6 q26 true q18 true (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.spot_intro q6 q26 4 q18 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 22)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))) (Tropic.Pack.plus
                                        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 23)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 0)) 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 24)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 23)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 27 25)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 24)))) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 27 10))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 22)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 25))) 2))) q81 0 (@Tropic.checked q6 q26 _ 27 rfl rfl)
                                        (@Iff.mp _ _ (Tropic.Op.ltNot q6 q38 q18) (HB.ell_pos (Slot.I s))) :)
                                   have q84 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q83)
                                   have q85 := Tropic.Mag.weak _ _ _ _ _ _ q62 _ _ (Tropic.spot_intro q6 q26 0 q9 27 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp) (Tropic.Step.cmp_link _ q41 _ _ q84 q47)
                                     (@Tropic.Mag.rightMark q6 q17 _ q7 (@Tropic.Mag.rootMark q6 q17))
                                   have q86 := Tropic.Mag.plus _ _ _ _ q85 _ (@Tropic.Mag.plus q6 q26 q17 _ (@Tropic.Mag.weak q6 q26 q17 q41 _ _ (Tropic.spot_intro q6 q26 3 (Slot.t s) 27 rfl rfl) _ _
                                     (@Tropic.spot_intro q6 q26 2 _ 27 rfl rfl) q36 q40 (Tropic.Mag.twoMark q6 q17)) _ (@Tropic.Mag.weak q6 q26 q17 q41 q18 _ (Tropic.spot_intro q6 q26 4 q18 27 rfl rfl) _ _ q62 q84 q47
                                     (Tropic.Mag.twoMark q6 q17)))
                                   have q87 := Tropic.spot_intro q6 q26 1 (Slot.nu s) 27 rfl rfl
                                   have q89 := Tropic.Lin.ofZero _ _ false (Slot.nu s) _ (@Tropic.Lin.rzNeg q6 q26 _ (@Tropic.Lin.radd q6 q26 q22 _ (Tropic.spot_intro q6 q26 11 q22 27 rfl rfl) q21 _
                                     (Tropic.spot_intro q6 q26 7 q21 27 rfl rfl) _ _ q87 (@Tropic.Op.subRow q6 _ q21)))
                                   have q91 := Tropic.Mag.plus _ _ _ _ q59 _ (@Tropic.Mag.plus q6 q26 q17 _ q85 _ (@Tropic.Mag.weak q6 q26 q17 q41 _ _ (Tropic.spot_intro q6 q26 3 (Slot.t s) 27 rfl rfl) _ _
                                     (@Tropic.spot_intro q6 q26 2 _ 27 rfl rfl) q36 q40 (Tropic.Mag.twoMark q6 q17)))
                                   have q92 := Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q6 q26 4 q18 27 rfl rfl) _ _ q62 q84 q47 (Tropic.Mag.twoMark q6 q17)
                                   have q96 := Tropic.spot_intro q6 q26 26 (Tropic.Op.sub q6 q20 q15) 27 rfl rfl
                                   have q97 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q20 q15)) (Tropic.Op.leSub q6 q20 q15) (@And.left _ _ (@And.right _ _ hs))
                                   have q102 := fun (q100 : Tropic.Good q6 true true q20) => @Iff.mp (0 < q25) (¬Tropic.Good q6 true true q25) (Tropic.Op.ltNot q6 q38 q25) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                     (@Tropic.Step.inv_good q6 q25 q20 rfl _ _) q100)
                                   have q104 := fun (q94 : ¬Tropic.Promo q6 true q20 q15) => have q95 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q26 9 q15 27 rfl rfl) q94 :); have q98 := (Tropic.Lin.plus _ _ _ _
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) q95 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 26))) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q96 q97) :); have q99 := (Tropic.Lin.plus _ _ _ _ _
                                     (@Tropic.Lin.ofZero q6 q26 _ q20 _ (@Tropic.Lin.radd q6 q26 _ _ (@Tropic.spot_intro q6 q26 26 _ 27 rfl rfl) q15 _ (Tropic.spot_intro q6 q26 9 q15 27 rfl rfl) q20 _
                                     (Tropic.spot_intro q6 q26 6 q20 27 rfl rfl) (@Tropic.Op.subRow q6 q20 q15))) _ q98 :);
                                     (Tropic.Lin.finish q6 q26 true q20 true (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.spot_intro q6 q26 6 q20 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                        (Nat.pow 27 26)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 27 26))))) q99 0 (@Tropic.checked q6 q26 _ 27 rfl rfl) q102 :)
                                   have q105 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q104)
                                   have q106 := Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q6 q26 6 q20 27 rfl rfl) _ _ (Tropic.spot_intro q6 q26 9 q15 27 rfl rfl) q105 q53 (Tropic.Mag.twoMark q6 q17)
                                   have q110 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q26 12 q8 27 rfl rfl) _ _ (Tropic.spot_intro q6 q26 0 q9 27 rfl rfl) (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                     (@Tropic.Mag.rightMark q6 q17 _ q11 (Tropic.Mag.leftMark _ _ _ _ q42))
                                   have q111 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 0 q9 27 rfl rfl) _ _ (Tropic.spot_intro q6 q26 12 q8 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                     (@Params.gaps_d q2))) q12 _ q110 (@Tropic.checked q6 q26 _ 27 rfl rfl)
                                   have q112 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                   have q113 := @Iff.mp _ (¬Tropic.Cmp q6 q11 q14 q9) (@Iff.refl _) (And.left (And.right q112))
                                   have q114 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q17 _ q27) _ (@Tropic.Mag.plus q6 q26 q17 _ (@Tropic.Mag.marked q6 q26 q17 q14 _ (@Tropic.spot_intro q6 q26 14 _ 27 rfl rfl)
                                     (@Tropic.Mag.rightMark q6 q17 _ q14 q42)) _ (@Tropic.Mag.weak q6 q26 q17 q41 q14 _ (Tropic.spot_intro q6 q26 13 q14 27 rfl rfl) _ _ (@Tropic.spot_intro q6 q26 14 _ 27 rfl rfl)
                                     (@Tropic.Step.cost_lb q6 q14) (@Tropic.Step.cmp_z q6 q11 q14 q9 q113) (Tropic.Mag.twoMark q6 q17)))
                                   have q115 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 0 q9 27 rfl rfl) _ _ (Tropic.spot_intro q6 q26 13 q14 27 rfl rfl) q113 q12 _ q114 (@Tropic.checked q6 q26 _ 27 rfl rfl)
                                   have q117 := Tropic.Mag.weak _ _ _ q41 _ _ (@Tropic.spot_intro q6 q26 15 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q6 q26 16 _ 27 rfl rfl) (@Tropic.Step.cost_lb q6 _) (@Tropic.Step.cmp_z q6 q14 _ q9
                                     (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q112)))) (Tropic.Mag.twoMark q6 q17)
                                   have q118 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q26 q17 _ _ (@Tropic.spot_intro q6 q26 16 _ 27 rfl rfl) (@Tropic.Mag.leftMark q6 q17 _ q13 q43)) _ q117
                                   have q119 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q17 _ q27) _ q118
                                   have q120 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 0 q9 27 rfl rfl) _ _ (@Tropic.spot_intro q6 q26 15 _ 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                     (And.right q112))) q12 _ q119 (@Tropic.checked q6 q26 _ 27 rfl rfl)
                                   have q121 := @Iff.mp _ (¬Tropic.Cmp q6 q15 q16 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                   have q122 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q26 18 _ 27 rfl rfl) (@Tropic.Mag.rightMark q6 q17 _ q16 (@Tropic.Mag.leftMark q6 q17 _ q7 (@Tropic.Mag.rootMark q6 q17)))
                                   have q123 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q16 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                   have q124 := Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q6 q26 17 q16 27 rfl rfl) _ _ (@Tropic.spot_intro q6 q26 18 _ 27 rfl rfl) (Tropic.Step.cost_lb q6 q16) (Tropic.Step.cmp_z _ _ _ _ q123)
                                     (Tropic.Mag.twoMark q6 q17)
                                   have q125 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q17 _ q27) _ (Tropic.Mag.plus _ _ _ _ q122 _ q124)
                                   have q126 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 0 q9 27 rfl rfl) _ _ (Tropic.spot_intro q6 q26 17 q16 27 rfl rfl) q121 q12 _ q125 (@Tropic.checked q6 q26 _ 27 rfl rfl)
                                   have q128 := @Iff.mp _ (¬Tropic.Cmp q6 q16 q13 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                   have q129 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q17 _ q27) _ (@Tropic.Mag.plus q6 q26 q17 _ (@Tropic.Mag.marked q6 q26 q17 q13 _ (@Tropic.spot_intro q6 q26 20 _ 27 rfl rfl)
                                     (Tropic.Mag.rightMark _ _ _ _ q43)) _ (@Tropic.Mag.weak q6 q26 q17 q41 q13 _ (Tropic.spot_intro q6 q26 19 q13 27 rfl rfl) _ _ (@Tropic.spot_intro q6 q26 20 _ 27 rfl rfl) (@Tropic.Step.cost_lb q6 q13)
                                     (@Tropic.Step.cmp_z q6 q16 q13 q9 q128) (Tropic.Mag.twoMark q6 q17)))
                                   have q130 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 0 q9 27 rfl rfl) _ _ (Tropic.spot_intro q6 q26 19 q13 27 rfl rfl) q128 q12 _ q129 (@Tropic.checked q6 q26 _ 27 rfl rfl)
                                   have q131 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 0 q9 27 rfl rfl) _ _ (Tropic.spot_intro q6 q26 19 q13 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                     (@Params.gaps_d q2))) q12 _ q129 (@Tropic.checked q6 q26 _ 27 rfl rfl)
                                   have q141 := Tropic.Lin.ofZero _ _ true q22 _ (@Tropic.Lin.rzPlus q6 q26 _ (@Tropic.Lin.radd q6 q26 _ _ (@Tropic.spot_intro q6 q26 27 _ 27 rfl rfl) _ _ q87 _ _ (@Tropic.spot_intro q6 q26 28 _ 27 rfl rfl)
                                     (@Tropic.Op.subRow q6 _ _)) _ (@Tropic.Lin.radd q6 q26 q22 _ (Tropic.spot_intro q6 q26 11 q22 27 rfl rfl) q21 _ (Tropic.spot_intro q6 q26 7 q21 27 rfl rfl) _ _ q87 (@Tropic.Op.subRow q6 _ q21)))
                                   have q142 := Tropic.spot_intro q6 q26 28 (Slot.mu s / Slot.b s) 27 rfl rfl
                                   have q146 := fun (q144 : ¬Tropic.Good q6 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q6 true true (Slot.t s)) (Tropic.Op.ltNot q6 q38 (Slot.t s)) (Slot.t_pos s)
                                     (Tropic.Step.sign_cover _ _ q144)
                                   have q149 := fun (q147 : ¬Tropic.Good q6 true false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q6 true true q18) (Tropic.Op.ltNot q6 q38 q18) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ q147)
                                   have q150 := Tropic.Step.prod_sign q6 (Slot.t s) q18 q19 rfl false false (Classical.byContradiction q146) (Classical.byContradiction q149)
                                   let q151 := Tropic.Op.inv q6 q24
                                   have q153 := Tropic.Lin.ofZero _ _ true q24 _ (@Tropic.Lin.rzNeg q6 q26 _ (@Tropic.Lin.radd q6 q26 _ _ (@Tropic.spot_intro q6 q26 29 _ 27 rfl rfl) q25 _ (@Tropic.spot_intro q6 q26 30 q25 27 rfl rfl) q24 _
                                     (Tropic.spot_intro q6 q26 31 q24 27 rfl rfl) (@Tropic.Op.subRow q6 q24 q25)))
                                   have q156 := fun (q154 : ¬Tropic.Good q6 true false q20) => @Iff.mp (0 < q25) (¬Tropic.Good q6 true true q25) (Tropic.Op.ltNot q6 q38 q25) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                     (@Tropic.Step.inv_good q6 q25 q20 rfl _ _) (@Tropic.Step.sign_cover q6 q20 q154))
                                   have q157 := Iff.mp (Tropic.Step.inv_good q6 q25 q20 rfl true false) (Classical.byContradiction q156)
                                   have q158 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro q6 q26 30 q25 27 rfl rfl) q157
                                   have q161 := fun (q159 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q24 q25)) => Iff.mp (Tropic.Op.ltNot q6 q25 q24) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q24 q25)
                                     (@Tropic.Step.sign_cover q6 _ q159))
                                   have q162 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (@Tropic.spot_intro q6 q26 29 _ 27 rfl rfl) (Classical.byContradiction q161)
                                   have q163 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 30)) q158 (Tropic.Pack.spot (Nat.pow 27 29)) q162
                                   have q165 := fun (q152 : ¬Tropic.Good q6 true false q24) => Tropic.Lin.finish q6 q26 true q24 false (Tropic.Pack.spot (Nat.pow 27 31)) (Tropic.spot_intro q6 q26 31 q24 27 rfl rfl) (Tropic.Pack.plus
                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 29)) (Tropic.Pack.spot (Nat.pow 27 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 31))))) (Tropic.Pack.plus
                                     (Tropic.Pack.spot (Nat.pow 27 30)) (Tropic.Pack.spot (Nat.pow 27 29)))) (Tropic.Lin.plus _ _ _ _ _ q153 _ q163) 0 (@Tropic.checked q6 q26 _ 27 rfl rfl) q152
                                   have q166 := Iff.mpr (Tropic.Step.inv_good q6 q24 q151 rfl true false) (Classical.byContradiction q165)
                                   have q167 := Tropic.Step.prod_sign q6 q19 q151 (Slot.mu s / Slot.b s) (Tropic.Op.divRow q6 q19 q24) false false q150 q166
                                   have q168 := fun (q143 : Tropic.Promo q6 false q22 (Slot.mu s / Slot.b s)) => Tropic.Step.promo_sign _ _ _ _ q143 q167
                                   have q169 := Tropic.Lin.plus _ _ _ _ _ q141 (Tropic.Pack.spot (Nat.pow 27 28)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q142 q168)
                                   have q170 := Tropic.spot_intro q6 q26 27 (Tropic.Op.sub q6 (Slot.mu s / Slot.b s) (Slot.nu s)) 27 rfl rfl
                                   have q171 := Tropic.Op.leSub q6 (Slot.mu s / Slot.b s) (Slot.nu s)
                                   have q172 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Slot.mu s / Slot.b s) (Slot.nu s))) q171 (And.left (Slot.nu_bounds s))
                                   have q185 := Tropic.checked q6 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 27 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 27 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 27 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))))))))) 27 rfl rfl
                                   have q190 := fun (q1 : ¬Scale.Mod q4 (Slot.nu s)) => have q133 := (fun (q90 : Tropic.Cmp q6 q41 (Slot.nu s) q21) => have q93 := (Tropic.Mag.weak _ _ _ _ _ _ q87 _ _
                                     (Tropic.spot_intro q6 q26 7 q21 27 rfl rfl) q90 (@Tropic.Step.cmp_z q6 _ _ q9 q1) (Tropic.Mag.twoMark q6 q17) :); have q107 := (Tropic.Mag.plus _ _ _ _ q92 _ (Tropic.Mag.plus _ _ _ _ q93 _ q106) :);
                                     have q108 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q26 q17 _ (@Tropic.Mag.plus q6 q26 q17 _ q28 _ q44) _ (@Tropic.Mag.plus q6 q26 q17 _ (Tropic.Mag.ofUnit _ _ q17 _ q49) _
                                     (@Tropic.Mag.plus q6 q26 q17 _ (Tropic.Mag.ofUnit _ _ q17 _ q55) _ q57))) _ (Tropic.Mag.plus _ _ _ _ q91 _ q107) :); have q109 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                     (Tropic.spot_intro q6 q26 0 q9 27 rfl rfl) _ _ q87 q1 q12 _ q108 (@Tropic.checked q6 q26 _ 27 rfl rfl) :); have q116 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q109 q111) q115 :);
                                     have q127 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q116 q120) q126 :); have q132 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q127 q130) q131 :);
                                     (Tropic.Mag.finish _ _ q132 :) :); have q134 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q26 7 q21 27 rfl rfl) q133 :); have q138 := (fun (q88 : ¬Tropic.Cmp q6 q41
                                     (Slot.nu s) q22) => have q135 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q26 11 q22 27 rfl rfl) q88 :); have q136 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                     (Nat.pow 27 7)) q134 (Tropic.Pack.spot (Nat.pow 27 11)) q135 :); (Tropic.Lin.finish q6 q26 false (Slot.nu s) false (Tropic.Pack.spot (Nat.pow 27 1)) q87 (Tropic.Pack.plus (Tropic.Pack.swap
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 11)))) (Tropic.Lin.plus _ _ _ _ _ q89 _ q136) 0 (@Tropic.checked q6 q26 _ 27 rfl rfl) (@Tropic.Step.cmp_z q6 _ _ q9 q1) :) :);
                                     have q139 := (Tropic.Mag.weak _ _ _ _ _ _ q87 _ _ (Tropic.spot_intro q6 q26 11 q22 27 rfl rfl) (Classical.byContradiction q138) (@Tropic.Step.cmp_z q6 _ _ q9 q1) (Tropic.Mag.twoMark q6 q17) :);
                                     have q178 := (fun (q175 : Tropic.Good q6 true false q22) => have q176 := (Tropic.Step.sign_zero _ _ q175 (@Iff.mp _ _ (@Tropic.Op.leSub q6 _ q21) (@And.right _ _ (Slot.nu_bounds s))) :);
                                     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q138) (@Tropic.Step.cmp_z q6 _ _ q9 q1) q176 :) :); have q180 := (fun (q140 : ¬Tropic.Cmp q6 q41 q22 q21) =>
                                     have q173 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q26 7 q21 27 rfl rfl) q140 :); have q174 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 27)))
                                     (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q170 q172) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) q173 :); (Tropic.Lin.finish q6 q26 true q22 false (Tropic.Pack.spot (Nat.pow 27 11))
                                     (Tropic.spot_intro q6 q26 11 q22 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 27)) (Tropic.Pack.spot
                                     (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 28)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 27 1))))) (Tropic.Pack.spot (Nat.pow 27 28))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))))
                                     (Tropic.Lin.plus _ _ _ _ _ q169 _ q174) 0 (@Tropic.checked q6 q26 _ 27 rfl rfl) q178 :) :); have q181 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q138)
                                     (@Tropic.Step.cmp_z q6 _ _ q9 q1) :); have q182 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q26 11 q22 27 rfl rfl) _ _ (Tropic.spot_intro q6 q26 7 q21 27 rfl rfl)
                                     (Classical.byContradiction q180) q181 (Tropic.Mag.twoMark q6 q17) :); have q183 := (Tropic.Mag.plus _ _ _ _ q139 _ (Tropic.Mag.plus _ _ _ _ q106 _ q182) :); have q184 := (Tropic.Mag.plus _ _ _ _ q61 _
                                     (Tropic.Mag.plus _ _ _ _ q86 _ q183) :); have q186 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 0 q9 27 rfl rfl) _ _ q87 q1 q12 _ q184 q185 :); have q187 := (Tropic.Mag.joinOut _ _ _ _
                                     (Tropic.Mag.joinOut _ _ _ _ q186 q111) q115 :); have q188 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q187 q120) q126 :); have q189 := (Tropic.Mag.joinOut _ _ _ _
                                     (Tropic.Mag.joinOut _ _ _ _ q188 q130) q131 :); (Tropic.Mag.finish _ _ q189 :)
                                   exact Classical.byContradiction q190)
                                | (set_option backward.isDefEq.respectTransparency false in
                                   let q2 := z.toParams
                                   let q3 := q2.toSettings
                                   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                   let q6 := Scale.v q3.u
                                   let q7 := q3.bar
                                   let q8 := Tropic.Step.one q5
                                   have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q7 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                   let q10 := Scale.v q3.r
                                   have q11 := Tropic.Step.cmp_link q5 q10 q7 q8 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q9)
                                   let q12 := Params.slotCap q2
                                   let q13 := Params.floorWide q2
                                   have q14 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v q3.G) q12) q13) (Scale.v (Params.d q2))) q10) (Scale.v q3.h))
                                   have q15 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q14)
                                   have q16 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q15)
                                   have q17 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => Slot.t s) fun h => Tropic.Step.cost q5 q12))
                                                                         (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q12) fun h => q13) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q13) fun h => Scale.v (Params.d q2))))
                                                                         (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 (Scale.v (Params.d q2))) (Tropic.fork q5 8 (fun h => q7) fun h => Scale.v q3.h)) (Tropic.fork q5 11
                                     (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 (Scale.v q3.G)) fun h => Tropic.Op.sub q5 (Slot.t s) q12))) }) 2
                                     (Tropic.Step.cost q5 q12) 9 rfl rfl
                                   have q18 := Tropic.Mag.marked _ _ _ _ _ q17 (Tropic.Mag.rightMark _ _ _ _ q16)
                                   have q19 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q8 9 rfl rfl))) _ q18
                                   have q20 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q12 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                   let q21 := Tropic.Step.two q5
                                   have q22 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => Slot.t s) fun h => Tropic.Step.cost q5 q12))
                                                                         (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q12) fun h => q13) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q13) fun h => Scale.v (Params.d q2))))
                                                                         (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 (Scale.v (Params.d q2))) (Tropic.fork q5 8 (fun h => q7) fun h => Scale.v q3.h)) (Tropic.fork q5 11
                                     (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 (Scale.v q3.G)) fun h => Tropic.Op.sub q5
                                     (Slot.t s) q12))) }) 3 q12 9 rfl rfl
                                   have q23 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v q3.G) q12) q13) (Scale.v (Params.d q2))) q10) (Scale.v q3.h))
                                   have q24 := Tropic.Mag.weak _ _ _ q21 _ _ q22 _ _ q17 (Tropic.Step.cost_lb q5 q12) (Tropic.Step.cmp_z _ _ _ _ q20) q23
                                   have q26 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => Slot.t s) fun h => Tropic.Step.cost q5 q12))
                                                                         (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q12) fun h => q13) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q13) fun h => Scale.v (Params.d q2))))
                                                                         (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 (Scale.v (Params.d q2))) (Tropic.fork q5 8 (fun h => q7) fun h => Scale.v q3.h)) (Tropic.fork q5 11
                                     (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 (Scale.v q3.G)) fun h => Tropic.Op.sub q5 (Slot.t s) q12))) }) 13
                                     (Tropic.Op.sub q5 (Slot.t s) q12) 9 rfl rfl
                                   have q27 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Slot.t s) q12)) (Tropic.Op.leSub q5 (Slot.t s) q12) (@And.right _ _ (@And.right _ _ hs))
                                   have q31 := fun (q25 : ¬Tropic.Promo q5 true (Slot.t s) q12) => have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (@Tropic.Lin.ofNotPromo q5 _ _ _ q12 _ q22 q25)
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 13))) (Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q26 q27) :); have q29 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ _ _
                                     (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 13 _ 9 rfl rfl) q12 _ q22 _ _ (@Tropic.spot_intro q5 _ 1 _ 9 rfl rfl) (@Tropic.Op.subRow q5 _ q12))) _ q28 :);
                                     (Tropic.Lin.finish q5 ({ base := 9, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => Slot.t s) fun h => Tropic.Step.cost q5 q12)) (Tropic.fork q5 4
                                                                (Tropic.fork q5 3 (fun h => q12) fun h => q13) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q13) fun h => Scale.v (Params.d q2)))) (Tropic.fork q5 9 (Tropic.fork q5 7
                                        (fun h => Tropic.Step.cost q5 (Scale.v (Params.d q2))) (Tropic.fork q5 8 (fun h => q7) fun h => Scale.v q3.h)) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 (Scale.v q3.h))
                                        fun h => Scale.v q3.G) (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 (Scale.v q3.G)) fun h => Tropic.Op.sub q5 (Slot.t s) q12))) }) true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 9 1))
                                        (@Tropic.spot_intro q5 _ 1 _ 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 13)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 13))))) q29 0 (@Tropic.checked q5 _ _ 9 rfl rfl) (@Iff.mp _ _
                                     (@Tropic.Op.ltNot q5 _ _) (@Slot.t_pos s)) :)
                                   have q32 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q31)
                                   have q34 := Tropic.Op.ltNot q5 (Tropic.Step.zero q5) (Slot.t s)
                                   have q36 := fun (q33 : Tropic.Good q5 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q5 true true (Slot.t s)) q34 (Slot.t_pos s) (Tropic.Step.of_zero q5 (Slot.t s) true q33)
                                   have q37 := Tropic.Mag.weak _ _ _ q21 _ _ (@Tropic.spot_intro q5 _ 1 _ 9 rfl rfl) _ _ q22 q32 q36 q23
                                   have q38 := Tropic.Mag.plus _ _ _ _ q19 _ (Tropic.Mag.plus _ _ _ _ q24 _ q37)
                                   have q39 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => Slot.t s) fun h => Tropic.Step.cost q5 q12))
                                                                         (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q12) fun h => q13) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q13) fun h => Scale.v (Params.d q2))))
                                                                         (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 (Scale.v (Params.d q2))) (Tropic.fork q5 8 (fun h => q7) fun h => Scale.v q3.h)) (Tropic.fork q5 11
                                     (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 (Scale.v q3.G)) fun h => Tropic.Op.sub q5
                                     (Slot.t s) q12))) }) 0 q8 9 rfl rfl
                                   have q40 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => Slot.t s) fun h => Tropic.Step.cost q5 q12))
                                                                         (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q12) fun h => q13) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q13) fun h => Scale.v (Params.d q2))))
                                                                         (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 (Scale.v (Params.d q2))) (Tropic.fork q5 8 (fun h => q7) fun h => Scale.v q3.h)) (Tropic.fork q5 11
                                     (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 (Scale.v q3.G)) fun h => Tropic.Op.sub q5 (Slot.t s) q12))) }) 1
                                     (Slot.t s) 9 rfl rfl
                                   have q41 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => Slot.t s) fun h => Tropic.Step.cost q5 q12))
                                                                      (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q12) fun h => q13) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q13) fun h => Scale.v (Params.d q2)))) (Tropic.fork q5 9
                                     (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 (Scale.v (Params.d q2))) (Tropic.fork q5 8 (fun h => q7) fun h => Scale.v q3.h)) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5
                                     (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 (Scale.v q3.G)) fun h => Tropic.Op.sub q5 (Slot.t s) q12))) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3))
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                                   have q43 := @Iff.mp _ (¬Tropic.Cmp q5 q12 q13 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                   have q44 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q13 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                   have q45 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => Slot.t s) fun h => Tropic.Step.cost q5 q12))
                                                                         (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q12) fun h => q13) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q13) fun h => Scale.v (Params.d q2))))
                                                                         (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 (Scale.v (Params.d q2))) (Tropic.fork q5 8 (fun h => q7) fun h => Scale.v q3.h)) (Tropic.fork q5 11
                                     (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 (Scale.v q3.G)) fun h => Tropic.Op.sub q5
                                     (Slot.t s) q12))) }) 4 q13 9 rfl rfl
                                   have q46 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => Slot.t s) fun h => Tropic.Step.cost q5 q12))
                                                                         (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q12) fun h => q13) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q13) fun h => Scale.v (Params.d q2))))
                                                                         (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 (Scale.v (Params.d q2))) (Tropic.fork q5 8 (fun h => q7) fun h => Scale.v q3.h)) (Tropic.fork q5 11
                                     (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 (Scale.v q3.G)) fun h => Tropic.Op.sub q5 (Slot.t s) q12))) }) 5
                                     (Tropic.Step.cost q5 q13) 9 rfl rfl
                                   have q47 := Tropic.Mag.weak _ _ _ q21 _ _ q45 _ _ q46 (Tropic.Step.cost_lb q5 q13) (Tropic.Step.cmp_z _ _ _ _ q44) q23
                                   have q48 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ q13 _ (@Tropic.spot_intro q5 _ 5 _ 9 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q13 (Tropic.Mag.leftMark _ _ _ _ q15))) _ q47
                                   have q49 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q39)) _ q48
                                   have q50 := Tropic.Mag.forceOut _ _ _ _ _ _ q39 _ _ (@Tropic.spot_intro q5 _ 4 q13 9 rfl rfl) q43 q11 _ q49 (@Tropic.checked q5 _ _ 9 rfl rfl)
                                   have q51 := @Iff.mp _ (¬Tropic.Cmp q5 q13 (Scale.v (Params.d q2)) q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                   have q52 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q39)) _ (@Tropic.Mag.plus q5 _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 7 _ 9 rfl rfl)
                                     (@Tropic.Mag.rightMark q5 _ _ _ q15)) _ (@Tropic.Mag.weak q5 _ _ q21 _ _ (@Tropic.spot_intro q5 _ 6 _ 9 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 7 _ 9 rfl rfl) (@Tropic.Step.cost_lb q5 _)
                                     (@Tropic.Step.cmp_z q5 q13 _ q8 q51) q23))
                                   have q53 := Tropic.Mag.forceOut _ _ _ _ _ _ q39 _ _ (@Tropic.spot_intro q5 _ 6 _ 9 rfl rfl) q51 q11 _ q52 (@Tropic.checked q5 _ _ 9 rfl rfl)
                                   have q55 := Tropic.Mag.forceOut _ _ _ _ _ _ q39 _ _ (@Tropic.spot_intro q5 _ 8 q7 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))) q11 _ (@Tropic.Mag.weak q5 _ _ q10 q7 _
                                     (@Tropic.spot_intro q5 _ 8 q7 9 rfl rfl) q8 _ q39 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.rightMark q5 _ _ q10 (Tropic.Mag.leftMark _ _ _ _ q14)))
                                     (@Tropic.checked q5 _ _ 9 rfl rfl)
                                   have q56 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                   have q57 := @Iff.mp _ (¬Tropic.Cmp q5 q10 (Scale.v q3.h) q8) (@Iff.refl _) (And.left (And.right q56))
                                   have q58 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q39)) _ (@Tropic.Mag.plus q5 _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 10 _ 9 rfl rfl)
                                     (@Tropic.Mag.rightMark q5 _ _ _ q14)) _ (@Tropic.Mag.weak q5 _ _ q21 _ _ (@Tropic.spot_intro q5 _ 9 _ 9 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 10 _ 9 rfl rfl) (@Tropic.Step.cost_lb q5 _)
                                     (@Tropic.Step.cmp_z q5 q10 _ q8 q57) q23))
                                   have q59 := Tropic.Mag.forceOut _ _ _ _ _ _ q39 _ _ (@Tropic.spot_intro q5 _ 9 _ 9 rfl rfl) q57 q11 _ q58 (@Tropic.checked q5 _ _ 9 rfl rfl)
                                   have q61 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => Slot.t s) fun h => Tropic.Step.cost q5 q12))
                                                                         (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q12) fun h => q13) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q13) fun h => Scale.v (Params.d q2))))
                                                                         (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 (Scale.v (Params.d q2))) (Tropic.fork q5 8 (fun h => q7) fun h => Scale.v q3.h)) (Tropic.fork q5 11
                                     (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 (Scale.v q3.G)) fun h => Tropic.Op.sub q5 (Slot.t s) q12))) }) 11
                                     (Scale.v q3.G) 9 rfl rfl
                                   have q62 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => Slot.t s) fun h => Tropic.Step.cost q5 q12))
                                                                         (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q12) fun h => q13) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q13) fun h => Scale.v (Params.d q2))))
                                                                         (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 (Scale.v (Params.d q2))) (Tropic.fork q5 8 (fun h => q7) fun h => Scale.v q3.h)) (Tropic.fork q5 11
                                     (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 (Scale.v q3.G)) fun h => Tropic.Op.sub q5 (Slot.t s) q12))) }) 12
                                     (Tropic.Step.cost q5 (Scale.v q3.G)) 9 rfl rfl
                                   have q63 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q3.h) (Scale.v q3.G) q8) (@Iff.refl _) (@And.right _ _ (And.right q56))
                                   have q64 := Tropic.Mag.weak _ _ _ q21 _ _ q61 _ _ q62 (Tropic.Step.cost_lb q5 (Scale.v q3.G)) (Tropic.Step.cmp_z _ _ _ _ q63) q23
                                   have q65 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 12 _ 9 rfl rfl) (@Tropic.Mag.leftMark q5 _ _ q12 q16)) _ q64
                                   have q66 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q39)) _ q65
                                   have q67 := Tropic.Mag.forceOut _ _ _ _ _ _ q39 _ _ (@Tropic.spot_intro q5 _ 11 _ 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q56))) q11 _ q66 (@Tropic.checked q5 _ _ 9 rfl rfl)
                                   have q69 := fun (q1 : ¬Scale.Mod q3.G (Slot.t s)) => have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ q39 _ _ q40 q1 q11 _ q38 q41 :); have q54 := (Tropic.Mag.joinOut _ _ _ _
                                     (Tropic.Mag.joinOut _ _ _ _ q42 q50) q53 :); have q60 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q54 q55) q59 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q60 q67) :)
                                   exact Classical.byContradiction q69)
                                | (set_option backward.isDefEq.respectTransparency false in
                                   let q2 := z.toParams
                                   let q3 := q2.toSettings
                                   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                   let q6 := Scale.v q3.u
                                   let q7 := q3.bar
                                   let q8 := Tropic.Step.one q5
                                   have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q7 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                   let q10 := Scale.v q3.r
                                   have q11 := Tropic.Step.cmp_link q5 q10 q7 q8 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q9)
                                   let q12 := Params.slotCap q2
                                   let q13 := Params.floorWide q2
                                   have q14 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v (Params.d q2)) q10) (Scale.v q3.h))
                                     (Scale.v q3.G)) q6) q12) q13)
                                   have q15 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q14)
                                   have q16 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q15)
                                   have q17 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q16)
                                   have q18 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => q7) fun h => Scale.v q3.h)) (Tropic.fork q5 3 (fun h =>
                                                                         Tropic.Step.cost q5 (Scale.v q3.h)) (Tropic.fork q5 4 (fun h => Scale.v q3.G) fun h => Tropic.Step.cost q5 (Scale.v q3.G)))) (Tropic.fork q5 8 (Tropic.fork q5 6
                                     (fun h => HPrime.log p) (Tropic.fork q5 7 (fun h => q12) fun h => Tropic.Step.cost q5 q12)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q13) fun h => Tropic.Step.cost q5 q13) (Tropic.fork q5 11
                                     (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q5 (Scale.v (Params.d q2))))) }) 1 q7 7 rfl rfl
                                   have q19 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => q7) fun h => Scale.v q3.h)) (Tropic.fork q5 3 (fun h =>
                                                                         Tropic.Step.cost q5 (Scale.v q3.h)) (Tropic.fork q5 4 (fun h => Scale.v q3.G) fun h => Tropic.Step.cost q5 (Scale.v q3.G)))) (Tropic.fork q5 8 (Tropic.fork q5 6
                                     (fun h => HPrime.log p) (Tropic.fork q5 7 (fun h => q12) fun h => Tropic.Step.cost q5 q12)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q13) fun h => Tropic.Step.cost q5 q13) (Tropic.fork q5 11
                                     (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q5 (Scale.v (Params.d q2))))) }) 0 q8 7 rfl rfl
                                   have q20 := Tropic.Mag.weak _ _ _ _ _ _ q18 _ _ q19 (And.right (Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q9) q17
                                   have q21 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))) q11 _ q20
                                     (@Tropic.checked q5 _ _ 7 rfl rfl)
                                   have q22 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                   have q23 := @Iff.mp _ (¬Tropic.Cmp q5 q10 (Scale.v q3.h) q8) (@Iff.refl _) (And.left (And.right q22))
                                   have q24 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q19)) _ (@Tropic.Mag.plus q5 _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl)
                                     (@Tropic.Mag.rightMark q5 _ _ _ q16)) _ (@Tropic.Mag.weak q5 _ _ _ _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) (@Tropic.Step.cost_lb q5 _)
                                     (@Tropic.Step.cmp_z q5 q10 _ q8 q23) (@Tropic.Mag.twoMark q5 _)))
                                   have q25 := Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q23 q11 _ q24 (@Tropic.checked q5 _ _ 7 rfl rfl)
                                   let q26 := Tropic.Step.two q5
                                   have q27 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => q7) fun h => Scale.v q3.h)) (Tropic.fork q5 3 (fun h =>
                                                                         Tropic.Step.cost q5 (Scale.v q3.h)) (Tropic.fork q5 4 (fun h => Scale.v q3.G) fun h => Tropic.Step.cost q5 (Scale.v q3.G)))) (Tropic.fork q5 8 (Tropic.fork q5 6
                                     (fun h => HPrime.log p) (Tropic.fork q5 7 (fun h => q12) fun h => Tropic.Step.cost q5 q12)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q13) fun h => Tropic.Step.cost q5 q13) (Tropic.fork q5 11
                                     (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q5 (Scale.v (Params.d q2))))) }) 4 (Scale.v q3.G) 7 rfl rfl
                                   have q28 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => q7) fun h => Scale.v q3.h)) (Tropic.fork q5 3 (fun h =>
                                                                         Tropic.Step.cost q5 (Scale.v q3.h)) (Tropic.fork q5 4 (fun h => Scale.v q3.G) fun h => Tropic.Step.cost q5 (Scale.v q3.G)))) (Tropic.fork q5 8 (Tropic.fork q5 6
                                     (fun h => HPrime.log p) (Tropic.fork q5 7 (fun h => q12) fun h => Tropic.Step.cost q5 q12)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q13) fun h => Tropic.Step.cost q5 q13) (Tropic.fork q5 11
                                     (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q5 (Scale.v (Params.d q2))))) }) 5 (Tropic.Step.cost q5 (Scale.v q3.G)) 7 rfl rfl
                                   have q29 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q3.h) (Scale.v q3.G) q8) (@Iff.refl _) (@And.right _ _ (And.right q22))
                                   have q30 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v (Params.d q2)) q10) (Scale.v q3.h))
                                     (Scale.v q3.G)) q6) q12) q13)
                                   have q31 := Tropic.Mag.weak _ _ _ q26 _ _ q27 _ _ q28 (Tropic.Step.cost_lb q5 (Scale.v q3.G)) (Tropic.Step.cmp_z _ _ _ _ q29) q30
                                   have q32 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 5 _ 7 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q15))) _ q31
                                   have q33 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q19)) _ q32
                                   have q34 := Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ (@Tropic.spot_intro q5 _ 4 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q22))) q11 _ q33 (@Tropic.checked q5 _ _ 7 rfl rfl)
                                   have q35 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q21 q25) q34
                                   have q37 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q12 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                   have q38 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q19)) _ (@Tropic.Mag.plus q5 _ _ _ (@Tropic.Mag.marked q5 _ _ q12 _ (@Tropic.spot_intro q5 _ 8 _ 7 rfl rfl)
                                     (@Tropic.Mag.rightMark q5 _ _ q12 (Tropic.Mag.leftMark _ _ _ _ q14))) _ (@Tropic.Mag.weak q5 _ _ q26 q12 _ (@Tropic.spot_intro q5 _ 7 q12 7 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 8 _ 7 rfl rfl)
                                     (@Tropic.Step.cost_lb q5 q12) (@Tropic.Step.cmp_z q5 q6 q12 q8 q37) q30))
                                   have q39 := Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ (@Tropic.spot_intro q5 _ 7 q12 7 rfl rfl) q37 q11 _ q38 (@Tropic.checked q5 _ _ 7 rfl rfl)
                                   have q41 := @Iff.mp _ (¬Tropic.Cmp q5 q12 q13 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                   have q42 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q13 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                   have q43 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => q7) fun h => Scale.v q3.h)) (Tropic.fork q5 3 (fun h =>
                                                                         Tropic.Step.cost q5 (Scale.v q3.h)) (Tropic.fork q5 4 (fun h => Scale.v q3.G) fun h => Tropic.Step.cost q5 (Scale.v q3.G)))) (Tropic.fork q5 8 (Tropic.fork q5 6
                                     (fun h => HPrime.log p) (Tropic.fork q5 7 (fun h => q12) fun h => Tropic.Step.cost q5 q12)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q13) fun h => Tropic.Step.cost q5 q13) (Tropic.fork q5 11
                                     (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q5 (Scale.v (Params.d q2))))) }) 9 q13 7 rfl rfl
                                   have q44 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => q7) fun h => Scale.v q3.h)) (Tropic.fork q5 3 (fun h =>
                                                                         Tropic.Step.cost q5 (Scale.v q3.h)) (Tropic.fork q5 4 (fun h => Scale.v q3.G) fun h => Tropic.Step.cost q5 (Scale.v q3.G)))) (Tropic.fork q5 8 (Tropic.fork q5 6
                                     (fun h => HPrime.log p) (Tropic.fork q5 7 (fun h => q12) fun h => Tropic.Step.cost q5 q12)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q13) fun h => Tropic.Step.cost q5 q13) (Tropic.fork q5 11
                                     (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q5 (Scale.v (Params.d q2))))) }) 10 (Tropic.Step.cost q5 q13) 7 rfl rfl
                                   have q45 := Tropic.Mag.weak _ _ _ q26 _ _ q43 _ _ q44 (Tropic.Step.cost_lb q5 q13) (Tropic.Step.cmp_z _ _ _ _ q42) q30
                                   have q46 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ q13 _ (@Tropic.spot_intro q5 _ 10 _ 7 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q13 q14)) _ q45
                                   have q47 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q19)) _ q46
                                   have q48 := Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ (@Tropic.spot_intro q5 _ 9 q13 7 rfl rfl) q41 q11 _ q47 (@Tropic.checked q5 _ _ 7 rfl rfl)
                                   have q49 := @Iff.mp _ (¬Tropic.Cmp q5 q13 (Scale.v (Params.d q2)) q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                   have q50 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q19)) _ (@Tropic.Mag.plus q5 _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 12 _ 7 rfl rfl)
                                     (@Tropic.Mag.leftMark q5 _ _ q10 (Tropic.Mag.leftMark _ _ _ _ q16))) _ (@Tropic.Mag.weak q5 _ _ q26 _ _ (@Tropic.spot_intro q5 _ 11 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 12 _ 7 rfl rfl)
                                     (@Tropic.Step.cost_lb q5 _) (@Tropic.Step.cmp_z q5 q13 _ q8 q49) q30))
                                   have q51 := Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ (@Tropic.spot_intro q5 _ 11 _ 7 rfl rfl) q49 q11 _ q50 (@Tropic.checked q5 _ _ 7 rfl rfl)
                                   have q53 := fun (q1 : ¬Scale.Mod q3.G (HPrime.log p)) => have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ (@Tropic.spot_intro q5 _ 6 _ 7 rfl rfl) q1 q11 _ (@Tropic.Mag.weak q5 _ _ q6 _ _
                                     (@Tropic.spot_intro q5 _ 6 _ 7 rfl rfl) q8 _ q19 (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp) (@Tropic.Step.cmp_z q5 _ _ q8 q1) (@Tropic.Mag.rightMark q5 _ _ q6 q15))
                                     (@Tropic.checked q5 _ _ 7 rfl rfl) :); have q40 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q35 q36) q39 :); have q52 := (Tropic.Mag.joinOut _ _ _ _
                                     (Tropic.Mag.joinOut _ _ _ _ q40 q48) q51 :); (Tropic.Mag.finish _ _ q52 :)
                                   exact Classical.byContradiction q53)
                                | (set_option backward.isDefEq.respectTransparency false in
                                   let q2 := z.toParams
                                   let q3 := q2.toSettings
                                   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                   let q6 := q3.bar
                                   let q7 := Tropic.Step.one q5
                                   have q8 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q3.u) q6 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                   let q9 := Scale.v q3.r
                                   have q10 := Tropic.Step.cmp_link q5 q9 q6 q7 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q8)
                                   have q11 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v (Params.d q2)) q9) (Scale.v q3.h)) (Scale.v q3.G))
                                   have q12 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q11)
                                   have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q6) fun h => Scale.v q3.h)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h =>
                                     Tropic.Step.cost q5 (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (Scale.v q3.G)) fun h => hintCast (hnatCast
                                     (Params.ratioBill q2 s)) / hnatCast q3.n)) }) 1 q6 7 rfl rfl
                                   have q14 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q6) fun h => Scale.v q3.h)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h =>
                                     Tropic.Step.cost q5 (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (Scale.v q3.G)) fun h => hintCast (hnatCast
                                     (Params.ratioBill q2 s)) / hnatCast q3.n)) }) 0 q7 7 rfl rfl
                                   have q15 := Tropic.Mag.weak _ _ _ _ _ _ q13 _ _ q14 (And.right (Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q8) (Tropic.Mag.rightMark _ _ _ _ q12)
                                   have q16 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))) q10 _ q15
                                     (@Tropic.checked q5 _ _ 7 rfl rfl)
                                   have q17 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                   have q18 := @Iff.mp _ (¬Tropic.Cmp q5 q9 (Scale.v q3.h) q7) (@Iff.refl _) (And.left (And.right q17))
                                   have q19 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q14)) _ (@Tropic.Mag.plus q5 _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl)
                                     (@Tropic.Mag.rightMark q5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q11))) _ (@Tropic.Mag.weak q5 _ _ _ _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl)
                                     (@Tropic.Step.cost_lb q5 _) (@Tropic.Step.cmp_z q5 q9 _ q7 q18) (@Tropic.Mag.twoMark q5 _)))
                                   have q20 := Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q18 q10 _ q19 (@Tropic.checked q5 _ _ 7 rfl rfl)
                                   have q21 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q6) fun h => Scale.v q3.h)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h =>
                                     Tropic.Step.cost q5 (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (Scale.v q3.G)) fun h => hintCast (hnatCast (Params.ratioBill q2 s)) / hnatCast q3.n)) }) 4
                                     (Scale.v q3.G) 7 rfl rfl
                                   have q22 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q6) fun h => Scale.v q3.h)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h =>
                                     Tropic.Step.cost q5 (Scale.v q3.h)) fun h => Scale.v q3.G) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (Scale.v q3.G)) fun h => hintCast (hnatCast (Params.ratioBill q2 s)) / hnatCast q3.n)) }) 5
                                     (Tropic.Step.cost q5 (Scale.v q3.G)) 7 rfl rfl
                                   have q23 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q3.h) (Scale.v q3.G) q7) (@Iff.refl _) (@And.right _ _ (And.right q17))
                                   have q24 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v (Params.d q2)) q9) (Scale.v q3.h)) (Scale.v q3.G))
                                   have q25 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q5) _ _ q21 _ _ q22 (Tropic.Step.cost_lb q5 (Scale.v q3.G)) (Tropic.Step.cmp_z _ _ _ _ q23) q24
                                   have q26 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 5 _ 7 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ q11)) _ q25
                                   have q27 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q14)) _ q26
                                   have q28 := Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ (@Tropic.spot_intro q5 _ 4 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q17))) q10 _ q27 (@Tropic.checked q5 _ _ 7 rfl rfl)
                                   have q29 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q16 q20) q28
                                   have q31 := fun (q1 : ¬Scale.Mod q3.G (Params.load q2 (hnatCast (Params.ratioBill q2 s)))) => have q30 := (Tropic.Mag.joinOut _ _ _ _ q29 (@Tropic.Mag.forceOut q5 _ _ _ q7 _ q14 _ _
                                     (@Tropic.spot_intro q5 _ 6 _ 7 rfl rfl) q1 q10 _ (@Tropic.Mag.weak q5 _ _ _ _ _ (@Tropic.spot_intro q5 _ 6 _ 7 rfl rfl) q7 _ q14 he (@Tropic.Step.cmp_z q5 _ _ q7 q1) (@Tropic.Mag.leftMark q5 _ _ q9 q12))
                                     (@Tropic.checked q5 _ _ 7 rfl rfl)) :); (Tropic.Mag.finish _ _ q30 :)
                                   exact Classical.byContradiction q31)
                                | (set_option backward.isDefEq.respectTransparency false in
                                   let q2 := z.toParams
                                   let q3 := q2.toSettings
                                   let q4 := q3.G
                                   let q5 : (Hy ℤ) := hnatCast (Params.ratioBill q2 s)
                                   let q6 := Params.load q2 q5 * HPrime.log p
                                   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                   let q9 := Scale.v q3.u
                                   let q10 := q3.bar
                                   let q11 := Tropic.Step.one q8
                                   have q12 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q10 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                   let q13 := Scale.v q3.r
                                   have q14 := Tropic.Step.cmp_link q8 q13 q10 q11 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q12)
                                   let q15 := Scale.v (Params.d q2)
                                   let q16 := Scale.v q3.h
                                   let q17 := Scale.v q4
                                   let q18 := Params.slotCap q2
                                   let q19 := Params.floorWide q2
                                   have q20 := Tropic.Mag.rootMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q15 q13) q16) q17) q9) q18) q19)
                                   have q21 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q20)
                                   have q22 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q21)
                                   have q23 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q22)
                                   have q24 := Tropic.spot_intro q8 ({ base := 11, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q11) (Tropic.fork q8 1 (fun h => q10) fun h => q16)) (Tropic.fork q8 4
                                                                         (Tropic.fork q8 3 (fun h => Tropic.Step.cost q8 q16) fun h => q17) (Tropic.fork q8 5 (fun h => Tropic.Step.cost q8 q17) fun h => q6))) (Tropic.fork q8 10
                                     (Tropic.fork q8 8 (Tropic.fork q8 7 (fun h => hintCast q5 / hnatCast q3.n) fun h => HPrime.log p) (Tropic.fork q8 9 (fun h => q18) fun h => Tropic.Step.cost q8 q18)) (Tropic.fork q8 12 (Tropic.fork q8 11
                                     (fun h => q19) fun h => Tropic.Step.cost q8 q19) (Tropic.fork q8 13 (fun h => q15) fun h => Tropic.Step.cost q8 q15))) }) 1 q10 11 rfl rfl
                                   have q25 := Tropic.spot_intro q8 ({ base := 11, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q11) (Tropic.fork q8 1 (fun h => q10) fun h => q16)) (Tropic.fork q8 4
                                                                         (Tropic.fork q8 3 (fun h => Tropic.Step.cost q8 q16) fun h => q17) (Tropic.fork q8 5 (fun h => Tropic.Step.cost q8 q17) fun h => q6))) (Tropic.fork q8 10
                                     (Tropic.fork q8 8 (Tropic.fork q8 7 (fun h => hintCast q5 / hnatCast q3.n) fun h => HPrime.log p) (Tropic.fork q8 9 (fun h => q18) fun h => Tropic.Step.cost q8 q18)) (Tropic.fork q8 12 (Tropic.fork q8 11
                                     (fun h => q19) fun h => Tropic.Step.cost q8 q19) (Tropic.fork q8 13 (fun h => q15) fun h => Tropic.Step.cost q8 q15))) }) 0 q11 11 rfl rfl
                                   have q26 := Tropic.Mag.weak _ _ _ _ _ _ q24 _ _ q25 (And.right (Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q12) q23
                                   have q27 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))) q14 _ q26
                                     (@Tropic.checked q8 _ _ 11 rfl rfl)
                                   have q28 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                   have q29 := @Iff.mp _ (¬Tropic.Cmp q8 q13 q16 q11) (@Iff.refl _) (And.left (And.right q28))
                                   have q30 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ q25)) _ (@Tropic.Mag.plus q8 _ _ _ (@Tropic.Mag.marked q8 _ _ q16 _ (@Tropic.spot_intro q8 _ 3 _ 11 rfl rfl)
                                     (@Tropic.Mag.rightMark q8 _ _ q16 q22)) _ (@Tropic.Mag.weak q8 _ _ _ q16 _ (@Tropic.spot_intro q8 _ 2 q16 11 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 3 _ 11 rfl rfl) (@Tropic.Step.cost_lb q8 q16)
                                     (@Tropic.Step.cmp_z q8 q13 q16 q11 q29) (@Tropic.Mag.twoMark q8 _)))
                                   have q31 := Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ (@Tropic.spot_intro q8 _ 2 q16 11 rfl rfl) q29 q14 _ q30 (@Tropic.checked q8 _ _ 11 rfl rfl)
                                   have q32 := @Iff.mp _ (¬Tropic.Cmp q8 q16 q17 q11) (@Iff.refl _) (@And.right _ _ (And.right q28))
                                   let q33 := Tropic.Step.two q8
                                   have q34 := Tropic.spot_intro q8 ({ base := 11, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q11) (Tropic.fork q8 1 (fun h => q10) fun h => q16)) (Tropic.fork q8 4
                                                                         (Tropic.fork q8 3 (fun h => Tropic.Step.cost q8 q16) fun h => q17) (Tropic.fork q8 5 (fun h => Tropic.Step.cost q8 q17) fun h => q6))) (Tropic.fork q8 10
                                     (Tropic.fork q8 8 (Tropic.fork q8 7 (fun h => hintCast q5 / hnatCast q3.n) fun h => HPrime.log p) (Tropic.fork q8 9 (fun h => q18) fun h => Tropic.Step.cost q8 q18)) (Tropic.fork q8 12 (Tropic.fork q8 11
                                     (fun h => q19) fun h => Tropic.Step.cost q8 q19) (Tropic.fork q8 13 (fun h => q15) fun h => Tropic.Step.cost q8 q15))) }) 4 q17 11 rfl rfl
                                   have q35 := Tropic.spot_intro q8 ({ base := 11, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q11) (Tropic.fork q8 1 (fun h => q10) fun h => q16)) (Tropic.fork q8 4
                                                                         (Tropic.fork q8 3 (fun h => Tropic.Step.cost q8 q16) fun h => q17) (Tropic.fork q8 5 (fun h => Tropic.Step.cost q8 q17) fun h => q6))) (Tropic.fork q8 10
                                     (Tropic.fork q8 8 (Tropic.fork q8 7 (fun h => hintCast q5 / hnatCast q3.n) fun h => HPrime.log p) (Tropic.fork q8 9 (fun h => q18) fun h => Tropic.Step.cost q8 q18)) (Tropic.fork q8 12 (Tropic.fork q8 11
                                     (fun h => q19) fun h => Tropic.Step.cost q8 q19) (Tropic.fork q8 13 (fun h => q15) fun h => Tropic.Step.cost q8 q15))) }) 5 (Tropic.Step.cost q8 q17) 11 rfl rfl
                                   have q36 := Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q15 q13) q16) q17) q9) q18) q19)
                                   have q37 := Tropic.Mag.weak _ _ _ q33 _ _ q34 _ _ q35 (Tropic.Step.cost_lb q8 q17) (Tropic.Step.cmp_z _ _ _ _ q32) q36
                                   have q38 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 _ _ q17 _ (@Tropic.spot_intro q8 _ 5 _ 11 rfl rfl) (@Tropic.Mag.rightMark q8 _ _ q17 (Tropic.Mag.leftMark _ _ _ _ q21))) _ q37
                                   have q39 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ q25)) _ q38
                                   have q40 := Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ (@Tropic.spot_intro q8 _ 4 q17 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q28))) q14 _ q39 (@Tropic.checked q8 _ _ 11 rfl rfl)
                                   have q41 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q27 q31) q40
                                   have q42 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q15 q13) q16) q17) q9) q18) q19) _
                                     (@Tropic.Mag.negUnit q8 _ _ (@Tropic.Mag.ofOne q8 _ _ q25))
                                   have q43 := Tropic.spot_intro q8 ({ base := 11, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q11) (Tropic.fork q8 1 (fun h => q10) fun h => q16)) (Tropic.fork q8 4
                                                                         (Tropic.fork q8 3 (fun h => Tropic.Step.cost q8 q16) fun h => q17) (Tropic.fork q8 5 (fun h => Tropic.Step.cost q8 q17) fun h => q6))) (Tropic.fork q8 10
                                     (Tropic.fork q8 8 (Tropic.fork q8 7 (fun h => hintCast q5 / hnatCast q3.n) fun h => HPrime.log p) (Tropic.fork q8 9 (fun h => q18) fun h => Tropic.Step.cost q8 q18)) (Tropic.fork q8 12 (Tropic.fork q8 11
                                     (fun h => q19) fun h => Tropic.Step.cost q8 q19) (Tropic.fork q8 13 (fun h => q15) fun h => Tropic.Step.cost q8 q15))) }) 7 (hintCast q5 / hnatCast q3.n) 11 rfl rfl
                                   have q44 := Tropic.spot_intro q8 ({ base := 11, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q11) (Tropic.fork q8 1 (fun h => q10) fun h => q16)) (Tropic.fork q8 4
                                                                         (Tropic.fork q8 3 (fun h => Tropic.Step.cost q8 q16) fun h => q17) (Tropic.fork q8 5 (fun h => Tropic.Step.cost q8 q17) fun h => q6))) (Tropic.fork q8 10
                                     (Tropic.fork q8 8 (Tropic.fork q8 7 (fun h => hintCast q5 / hnatCast q3.n) fun h => HPrime.log p) (Tropic.fork q8 9 (fun h => q18) fun h => Tropic.Step.cost q8 q18)) (Tropic.fork q8 12 (Tropic.fork q8 11
                                     (fun h => q19) fun h => Tropic.Step.cost q8 q19) (Tropic.fork q8 13 (fun h => q15) fun h => Tropic.Step.cost q8 q15))) }) 8 (HPrime.log p) 11 rfl rfl
                                   have q45 := Tropic.spot_intro q8 ({ base := 11, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q11) (Tropic.fork q8 1 (fun h => q10) fun h => q16)) (Tropic.fork q8 4
                                                                         (Tropic.fork q8 3 (fun h => Tropic.Step.cost q8 q16) fun h => q17) (Tropic.fork q8 5 (fun h => Tropic.Step.cost q8 q17) fun h => q6))) (Tropic.fork q8 10
                                     (Tropic.fork q8 8 (Tropic.fork q8 7 (fun h => hintCast q5 / hnatCast q3.n) fun h => HPrime.log p) (Tropic.fork q8 9 (fun h => q18) fun h => Tropic.Step.cost q8 q18)) (Tropic.fork q8 12 (Tropic.fork q8 11
                                     (fun h => q19) fun h => Tropic.Step.cost q8 q19) (Tropic.fork q8 13 (fun h => q15) fun h => Tropic.Step.cost q8 q15))) }) 6 q6 11 rfl rfl
                                   have q58 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q18 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                   have q59 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ q25)) _ (@Tropic.Mag.plus q8 _ _ _ (@Tropic.Mag.marked q8 _ _ q18 _ (@Tropic.spot_intro q8 _ 10 _ 11 rfl rfl)
                                     (@Tropic.Mag.rightMark q8 _ _ q18 (Tropic.Mag.leftMark _ _ _ _ q20))) _ (@Tropic.Mag.weak q8 _ _ q33 q18 _ (@Tropic.spot_intro q8 _ 9 q18 11 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 10 _ 11 rfl rfl)
                                     (@Tropic.Step.cost_lb q8 q18) (@Tropic.Step.cmp_z q8 q9 q18 q11 q58) q36))
                                   have q60 := Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ (@Tropic.spot_intro q8 _ 9 q18 11 rfl rfl) q58 q14 _ q59 (@Tropic.checked q8 _ _ 11 rfl rfl)
                                   have q62 := @Iff.mp _ (¬Tropic.Cmp q8 q18 q19 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                   have q63 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q19 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                   have q64 := Tropic.spot_intro q8 ({ base := 11, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q11) (Tropic.fork q8 1 (fun h => q10) fun h => q16)) (Tropic.fork q8 4
                                                                         (Tropic.fork q8 3 (fun h => Tropic.Step.cost q8 q16) fun h => q17) (Tropic.fork q8 5 (fun h => Tropic.Step.cost q8 q17) fun h => q6))) (Tropic.fork q8 10
                                     (Tropic.fork q8 8 (Tropic.fork q8 7 (fun h => hintCast q5 / hnatCast q3.n) fun h => HPrime.log p) (Tropic.fork q8 9 (fun h => q18) fun h => Tropic.Step.cost q8 q18)) (Tropic.fork q8 12 (Tropic.fork q8 11
                                     (fun h => q19) fun h => Tropic.Step.cost q8 q19) (Tropic.fork q8 13 (fun h => q15) fun h => Tropic.Step.cost q8 q15))) }) 11 q19 11 rfl rfl
                                   have q65 := Tropic.spot_intro q8 ({ base := 11, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q11) (Tropic.fork q8 1 (fun h => q10) fun h => q16)) (Tropic.fork q8 4
                                                                         (Tropic.fork q8 3 (fun h => Tropic.Step.cost q8 q16) fun h => q17) (Tropic.fork q8 5 (fun h => Tropic.Step.cost q8 q17) fun h => q6))) (Tropic.fork q8 10
                                     (Tropic.fork q8 8 (Tropic.fork q8 7 (fun h => hintCast q5 / hnatCast q3.n) fun h => HPrime.log p) (Tropic.fork q8 9 (fun h => q18) fun h => Tropic.Step.cost q8 q18)) (Tropic.fork q8 12 (Tropic.fork q8 11
                                     (fun h => q19) fun h => Tropic.Step.cost q8 q19) (Tropic.fork q8 13 (fun h => q15) fun h => Tropic.Step.cost q8 q15))) }) 12 (Tropic.Step.cost q8 q19) 11 rfl rfl
                                   have q66 := Tropic.Mag.weak _ _ _ q33 _ _ q64 _ _ q65 (Tropic.Step.cost_lb q8 q19) (Tropic.Step.cmp_z _ _ _ _ q63) q36
                                   have q67 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 _ _ q19 _ (@Tropic.spot_intro q8 _ 12 _ 11 rfl rfl) (@Tropic.Mag.rightMark q8 _ _ q19 q20)) _ q66
                                   have q68 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ q25)) _ q67
                                   have q69 := Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ (@Tropic.spot_intro q8 _ 11 q19 11 rfl rfl) q62 q14 _ q68 (@Tropic.checked q8 _ _ 11 rfl rfl)
                                   have q70 := @Iff.mp _ (¬Tropic.Cmp q8 q19 q15 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                   have q71 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ q25)) _ (@Tropic.Mag.plus q8 _ _ _ (@Tropic.Mag.marked q8 _ _ q15 _ (@Tropic.spot_intro q8 _ 14 _ 11 rfl rfl)
                                     (@Tropic.Mag.leftMark q8 _ q15 q13 (Tropic.Mag.leftMark _ _ _ _ q22))) _ (@Tropic.Mag.weak q8 _ _ q33 q15 _ (@Tropic.spot_intro q8 _ 13 q15 11 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 14 _ 11 rfl rfl)
                                     (@Tropic.Step.cost_lb q8 q15) (@Tropic.Step.cmp_z q8 q19 q15 q11 q70) q36))
                                   have q72 := Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ (@Tropic.spot_intro q8 _ 13 q15 11 rfl rfl) q70 q14 _ q71 (@Tropic.checked q8 _ _ 11 rfl rfl)
                                   have q74 := fun (q1 : ¬Scale.Mod q4 q6) => have q46 := (Tropic.Mag.ofMul _ _ _ _ q43 _ _ q44 _ _ q45 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q6) (Tropic.Step.cmp_z q8 q17 q6 q11 q1) :);
                                     have q47 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q15 q13) q16) q17) q9) q18) q19) _ q46 :);
                                     have q50 := (fun (q48 : Tropic.Good q8 false false (hintCast q5 / hnatCast q3.n)) => Tropic.Step.cmp_z q8 q17 q6 q11 q1 (@Tropic.Step.prod_left q8 _ _ q6 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q6) q48) :);
                                     have q51 := (Tropic.Mag.weak _ _ _ _ _ _ q43 _ _ q25 he q50 (@Tropic.Mag.leftMark q8 _ q15 q13 (Tropic.Mag.leftMark _ _ _ _ q22)) :); have q54 := (fun (q52 : Tropic.Good q8 false false (HPrime.log p)) =>
                                     Tropic.Step.cmp_z q8 q17 q6 q11 q1 (@Tropic.Step.prod_right q8 _ _ q6 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q6) q52) :); have q55 := (Tropic.Mag.weak _ _ _ _ _ _ q44 _ _ q25 (@Tropic.Op.impApp _ _
                                     (@Settings.on_p q3 p) hp) q54 (@Tropic.Mag.rightMark q8 _ _ q9 q21) :); have q56 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q42 _ q47) _ (Tropic.Mag.plus _ _ _ _ q51 _ q55) :);
                                     have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ (@Tropic.spot_intro q8 _ 6 q6 11 rfl rfl) q1 q14 _ q56 (@Tropic.checked q8 _ _ 11 rfl rfl) :); have q61 := (Tropic.Mag.joinOut _ _ _ _
                                     (Tropic.Mag.joinOut _ _ _ _ q41 q57) q60 :); have q73 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q61 q69) q72 :); (Tropic.Mag.finish _ _ q73 :)
                                   exact Classical.byContradiction q74))


theorem cost_bounds {m} (hm : z.Valid m) :
    let c := z.cost s p m + z.G.res (z.fare p m.shift * s.nu)
    0 ≤ c ∧ c ≤ z.G.res (s.t * s.nu * (z.coal p + p.log)) := by
  have l := z.cost_mono hs hp (z.valid_canon.twist hm) hm
    (z.sub_shape (by simp; exact m.shape_min) (by simp) s p)
  rw [z.cost_twist hs hp z.valid_canon hm, z.cost_canon hs hp] at l
  have u := z.cost_mono hs hp hm (z.valid_ratio.twist hm)
    (z.sub_shape (by simp; exact m.shape_max) (by simp) s p)
  rw [z.cost_twist hs hp z.valid_ratio hm, le_sub_iff_add_le] at u
  refine ⟨sub_le_iff_le_add.mp l, u.trans ((z.cost_ratio_le hs hp).trans ?_)⟩
  refine (add_le_add (z.cost_sep_le hs hp) le_rfl).trans ?_
  rw [ ← Scale.res_add (by (set_option backward.isDefEq.respectTransparency false in
                            let q2 := z.toParams
                            let q3 := q2.toSettings
                            let q4 := q3.G
                            let q5 := Params.coal q2 p
                            let q6 := Slot.t s * Slot.nu s * q5
                            have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                            let q9 := Scale.v q3.u
                            let q10 := q3.bar
                            let q11 := Tropic.Step.one q8
                            have q12 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q10 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                            let q13 := Scale.v q3.r
                            have q14 := Tropic.Step.cmp_link q8 q13 q10 q11 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q12)
                            let q15 := Scale.v q4
                            let q16 := Params.slotCap q2
                            let q17 := Params.floorWide q2
                            let q18 := Scale.v (Params.d q2)
                            let q19 := Scale.v q3.h
                            let q20 := Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q15 q16) q17) q18) q13) q19) q9
                            let q21 := HB.ell (Slot.I s)
                            let q22 := Slot.t s * Slot.ell s
                            let q23 := (Slot.a s)⁻¹
                            let q24 := Slot.mu s / Slot.a s
                            let q25 := Tropic.Op.sub q8 (Slot.nu s) q24
                            have q26 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                            let q27 := HB.b (Slot.I s)
                            let q28 := HB.a (Slot.I s)
                            let q29 : (Tropic.Basis q8) := { base := 43, env := Tropic.fork q8 21 (Tropic.fork q8 10 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q11) fun h => q6) (Tropic.fork q8 2 (fun h => Slot.t s)
                                                               (Tropic.fork q8 3 (fun h => Slot.nu s) fun h => Slot.t s * Slot.nu s))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q5) (Tropic.fork q8 6 (fun h => q21) fun h => q22))
                                                               (Tropic.fork q8 8 (fun h => q23) (Tropic.fork q8 9 (fun h => q24) fun h => Tropic.Step.cost q8 q16)))) (Tropic.fork q8 15 (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => q16)
                                                               fun h => NF.rd q2.k) (Tropic.fork q8 13 (fun h => Scale.v (Scale.of 2 Scale.instBot._proof_1)) (Tropic.fork q8 14 (fun h => q25) fun h => q17))) (Tropic.fork q8 18
                                                               (Tropic.fork q8 16 (fun h => Tropic.Step.cost q8 q17) (Tropic.fork q8 17 (fun h => q18) fun h => Tropic.Step.cost q8 q18)) (Tropic.fork q8 19 (fun h => q10) (Tropic.fork q8 20
                                                               (fun h => q19) fun h => Tropic.Step.cost q8 q19))))) (Tropic.fork q8 32 (Tropic.fork q8 26 (Tropic.fork q8 23 (Tropic.fork q8 22 (fun h => q15) fun h => Tropic.Step.cost q8 q15)
                              (Tropic.fork q8 24 (fun h => NF.diff q2.k p) (Tropic.fork q8 25 (fun h => HPrime.log p) fun h => NF.diff q2.k p + HPrime.log p))) (Tropic.fork q8 29 (Tropic.fork q8 27 (fun h =>
                              2 * (NF.diff q2.k p + HPrime.log p)) (Tropic.fork q8 28 (fun h => Tropic.Op.sub q8 q5 (2 * (NF.diff q2.k p + HPrime.log p))) fun h => Tropic.Op.sub q8 (NF.diff q2.k p) (NF.rd q2.k))) (Tropic.fork q8 30
                              (fun h => Tropic.Step.cost q8 q13) (Tropic.fork q8 31 (fun h => q13) fun h => 2)))) (Tropic.fork q8 38 (Tropic.fork q8 35 (Tropic.fork q8 33 (fun h => Tropic.Op.sub q8 q11 q21) (Tropic.fork q8 34 (fun h =>
                              Tropic.Op.sub q8 2 q13) fun h => Tropic.Op.sub q8 (Slot.t s) q16)) (Tropic.fork q8 36 (fun h => Tropic.Op.sub q8 q23 q16) (Tropic.fork q8 37 (fun h => Tropic.Op.sub q8 (Slot.mu s / Slot.b s) (Slot.nu s))
                              fun h => Slot.mu s / Slot.b s))) (Tropic.fork q8 41 (Tropic.fork q8 39 (fun h => Tropic.Op.sub q8 q27 q28) (Tropic.fork q8 40 (fun h => q28) fun h => q27)) (Tropic.fork q8 42 (fun h => Tropic.Op.sub q8
                              (Scale.v ⊥) 2) (Tropic.fork q8 43 (fun h => Scale.v ⊥) fun h => Tropic.Op.sub q8 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))))))) }
                            have q30 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q29 0 q11 43 rfl rfl)
                            have q31 := Tropic.Mag.ofUnit _ _ q20 _ (Tropic.Mag.negUnit _ _ _ q30)
                            have q32 := Tropic.spot_intro q8 q29 3 (Slot.nu s) 43 rfl rfl
                            have q33 := Tropic.spot_intro q8 q29 4 (Slot.t s * Slot.nu s) 43 rfl rfl
                            let q40 := Tropic.Step.zero q8
                            have q42 := fun (q39 : Tropic.Good q8 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q8 true true (Slot.t s)) (Tropic.Op.ltNot q8 q40 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q8
                              (Slot.t s) true q39)
                            have q45 := fun (q43 : Tropic.Good q8 false false q21) => @Iff.mp (0 < q21) (¬Tropic.Good q8 true true q21) (Tropic.Op.ltNot q8 q40 q21) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q8 q21 true q43)
                            have q46 := Tropic.Step.prod_nz q8 (Slot.t s) q21 q22 rfl q42 q45
                            have q47 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q29 2 (Slot.t s) 43 rfl rfl) _ _ (Tropic.spot_intro q8 q29 6 q21 43 rfl rfl) _ _ (Tropic.spot_intro q8 q29 7 q22 43 rfl rfl) rfl q46
                            have q50 := fun (q48 : Tropic.Good q8 false false q23) => @Iff.mp (0 < q28) (¬Tropic.Good q8 true true q28) (Tropic.Op.ltNot q8 q40 q28) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                              (@Tropic.Step.inv_good q8 q28 q23 rfl _ _) (@Tropic.Step.of_zero q8 q23 _ q48))
                            have q51 := Tropic.Step.prod_nz q8 q22 q23 q24 (Tropic.Op.divRow q8 q22 q28) q46 q50
                            have q52 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q29 7 q22 43 rfl rfl) _ _ (Tropic.spot_intro q8 q29 8 q23 43 rfl rfl) _ _ (Tropic.spot_intro q8 q29 9 q24 43 rfl rfl) (Tropic.Op.divRow q8 q22 q28) q51
                            have q53 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q47) _ (Tropic.Mag.ofUnit _ _ q20 _ q52)
                            have q54 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q8 q20 _ q19 (@Tropic.Mag.leftMark q8 q20 _ q9 (@Tropic.Mag.rootMark q8 q20)))
                            have q55 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q54)
                            have q56 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q29 10 _ 43 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q55)
                            have q57 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q16 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                            let q58 := Tropic.Step.two q8
                            have q59 := Tropic.Mag.weak _ _ _ q58 _ _ (Tropic.spot_intro q8 q29 11 q16 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q29 10 _ 43 rfl rfl) (Tropic.Step.cost_lb q8 q16) (Tropic.Step.cmp_z _ _ _ _ q57)
                              (Tropic.Mag.twoMark q8 q20)
                            have q60 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q56 3) _ (Tropic.Mag.times _ _ _ _ q59 3)
                            have q63 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q8 q29 _ _ (@Tropic.spot_intro q8 q29 27 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q29 26 _ 43 rfl rfl) 1 2 (@Tropic.Op.scaleMul q8 _ _ _ 1 2 rfl
                              (@Tropic.Op.castRow q8 2)))
                            have q64 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q8 q29 _ (@Tropic.Lin.radd q8 q29 _ _ (@Tropic.spot_intro q8 q29 24 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q29 25 _ 43 rfl rfl) _ _
                              (@Tropic.spot_intro q8 q29 26 _ 43 rfl rfl) rfl) 2) _ q63
                            have q65 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q29 _ _ (@Tropic.spot_intro q8 q29 28 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q29 27 _ 43 rfl rfl) q5 _ (Tropic.spot_intro q8 q29 5 q5 43 rfl rfl)
                              (@Tropic.Op.subRow q8 q5 _)) _ (@Tropic.Lin.rzTimes q8 q29 _ (@Tropic.Lin.radd q8 q29 _ _ (@Tropic.spot_intro q8 q29 29 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q29 12 _ 43 rfl rfl) _ _
                              (@Tropic.spot_intro q8 q29 24 _ 43 rfl rfl) (@Tropic.Op.subRow q8 _ _)) 2)
                            have q66 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q64 _ q65)
                            have q67 := Tropic.spot_intro q8 q29 25 (HPrime.log p) 43 rfl rfl
                            have q74 := Tropic.spot_intro q8 q29 13 (Scale.v (Scale.of 2 Scale.instBot._proof_1)) 43 rfl rfl
                            have q76 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q29 32 2 43 rfl rfl) _ _ (Tropic.spot_intro q8 q29 0 q11 43 rfl rfl) _ _ (Tropic.Op.castRow q8 2)
                            have q77 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q8 q29 _ (@Tropic.Lin.radd q8 q29 _ _ (@Tropic.spot_intro q8 q29 33 _ 43 rfl rfl) q21 _ (Tropic.spot_intro q8 q29 6 q21 43 rfl rfl) q11 _
                              (Tropic.spot_intro q8 q29 0 q11 43 rfl rfl) (@Tropic.Op.subRow q8 q11 q21))) 2
                            have q78 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q29 _ (@Tropic.Lin.radd q8 q29 _ _ (@Tropic.spot_intro q8 q29 42 _ 43 rfl rfl) _ _ (Tropic.spot_intro q8 q29 32 2 43 rfl rfl) _ _
                              (@Tropic.spot_intro q8 q29 43 _ 43 rfl rfl) (@Tropic.Op.subRow q8 _ _))) _ (@Tropic.Lin.radd q8 q29 _ _ (@Tropic.spot_intro q8 q29 44 _ 43 rfl rfl) _ _ q74 _ _ (@Tropic.spot_intro q8 q29 43 _ 43 rfl rfl)
                              (@Tropic.Op.subRow q8 _ _))
                            have q79 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q76 _ q77) _ q78
                            have q82 := fun (q80 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 q11 q21)) => @Iff.mp (q21 < 1) _ (Tropic.Op.ltNot q8 q21 q11) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q11 q21)
                              (@Tropic.Step.sign_cover q8 _ q80))
                            have q83 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (@Tropic.spot_intro q8 q29 33 _ 43 rfl rfl) (Classical.byContradiction q82)
                            have q84 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 33)) q83 2
                            have q85 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q21 _ q79) _ q84
                            have q86 := Tropic.spot_intro q8 q29 42 (Tropic.Op.sub q8 (Scale.v ⊥) 2) 43 rfl rfl
                            have q87 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q8 _ _) Scale.v_bot)
                            have q88 := Tropic.spot_intro q8 q29 44 (Tropic.Op.sub q8 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))) 43 rfl rfl
                            have q89 := Tropic.Op.eqSub q8 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))
                            have q90 := @Iff.mp _ (Tropic.Good q8 false false (Tropic.Op.sub q8 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1)))) q89 rfl
                            have q91 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ q88 (Tropic.Step.of_zero _ _ true q90)
                            have q95 := fun (q75 : ¬Tropic.Promo q8 true q21 (Scale.v (Scale.of 2 Scale.instBot._proof_1))) => have q92 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13)))
                              (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q74 q75) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 44))) q91 :); have q93 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 42))
                              (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q86 q87) _ q92 :); (Tropic.Lin.finish q8 q29 true q21 true (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.spot_intro q8 q29 6 q21 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 32)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                       (Tropic.Pack.spot (Nat.pow 43 0)) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 33))
                                                                                       (Tropic.Pack.spot (Nat.pow 43 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 42)) (Tropic.Pack.spot (Nat.pow 43 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 43)))))
                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 44)) (Tropic.Pack.spot (Nat.pow 43 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 43 43)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 33)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 42)) (Tropic.Pack.plus
                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 44)))))) (Tropic.Lin.plus _ _ _ _ _ q85 _ q93) 1
                                                                                       (@Tropic.checked q8 q29 _ 43 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q8 q40 q21) (HB.ell_pos (Slot.I s))) :)
                            have q96 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q95)
                            have q97 := Tropic.Mag.weak _ _ _ q58 _ _ q74 _ _ (Tropic.spot_intro q8 q29 0 q11 43 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1)) (Tropic.Step.cmp_link _ q58 _ _ q96 q45)
                              (Tropic.Mag.twoMark q8 q20)
                            have q100 := Tropic.Lin.ofZero _ _ false (Slot.nu s) _ (@Tropic.Lin.rzNeg q8 q29 _ (@Tropic.Lin.radd q8 q29 q25 _ (Tropic.spot_intro q8 q29 14 q25 43 rfl rfl) q24 _
                              (Tropic.spot_intro q8 q29 9 q24 43 rfl rfl) _ _ q32 (@Tropic.Op.subRow q8 _ q24)))
                            have q105 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q8 q20 _ q19 (@Tropic.Mag.leftMark q8 q20 _ q9 (@Tropic.Mag.rootMark q8 q20)))
                            have q106 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q29 30 _ 43 rfl rfl) q105
                            have q108 := Tropic.Lin.rzPlus _ _ _ q76 _ (@Tropic.Lin.rzPlus q8 q29 _ q77 _ (@Tropic.Lin.radd q8 q29 _ _ (@Tropic.spot_intro q8 q29 34 _ 43 rfl rfl) q13 _ (Tropic.spot_intro q8 q29 31 q13 43 rfl rfl) _ _
                              (Tropic.spot_intro q8 q29 32 2 43 rfl rfl) (@Tropic.Op.subRow q8 _ q13)))
                            have q111 := Tropic.spot_intro q8 q29 34 (Tropic.Op.sub q8 2 q13) 43 rfl rfl
                            have q112 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 2 q13)) (Tropic.Op.leSub q8 2 q13) (@Scale.two_le _)
                            have q113 := Tropic.Lin.plus _ _ _ _ _ q84 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 34))) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q111 q112)
                            have q115 := fun (q107 : ¬Tropic.Promo q8 true q21 q13) => have q109 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q29 31 q13 43 rfl rfl) q107 :); have q110 := (Tropic.Lin.plus _ _ _ _ _
                              (Tropic.Lin.ofZero _ _ true q21 _ q108) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 31))) q109 :);
                              (Tropic.Lin.finish q8 q29 true q21 true (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.spot_intro q8 q29 6 q21 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                 (Tropic.Pack.spot (Nat.pow 43 32)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.spot (Nat.pow 43 33)) (Tropic.Pack.spot (Nat.pow 43 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 34))
                                 (Tropic.Pack.spot (Nat.pow 43 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 32)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 31)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                 (Nat.pow 43 33)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 34))))) (Tropic.Lin.plus _ _ _ _ _ q110 _ q113) 1 (@Tropic.checked q8 q29 _ 43 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q8 q40 q21)
                              (HB.ell_pos (Slot.I s))) :)
                            have q116 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q115)
                            have q117 := Tropic.Mag.weak _ _ _ q58 _ _ (Tropic.spot_intro q8 q29 31 q13 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q29 30 _ 43 rfl rfl) (Tropic.Step.cost_lb q8 q13) (Tropic.Step.cmp_link _ q58 _ _ q116 q45)
                              (Tropic.Mag.twoMark q8 q20)
                            have q120 := Tropic.Mag.weak _ _ _ q58 _ _ (Tropic.spot_intro q8 q29 6 q21 43 rfl rfl) _ _ (Tropic.spot_intro q8 q29 31 q13 43 rfl rfl) q116 q45 (Tropic.Mag.twoMark q8 q20)
                            have q128 := Tropic.spot_intro q8 q29 35 (Tropic.Op.sub q8 (Slot.t s) q16) 43 rfl rfl
                            have q129 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 (Slot.t s) q16)) (Tropic.Op.leSub q8 (Slot.t s) q16) (@And.right _ _ (@And.right _ _ hs))
                            have q130 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q128 q129
                            have q134 := fun (q126 : ¬Tropic.Promo q8 true (Slot.t s) q16) => have q127 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q29 11 q16 43 rfl rfl) q126 :); have q131 := (Tropic.Lin.plus _ _ _ _
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 11))) q127 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 35))) q130 :); have q132 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q29 _ _ _
                              (@Tropic.Lin.radd q8 q29 _ _ (@Tropic.spot_intro q8 q29 35 _ 43 rfl rfl) q16 _ (Tropic.spot_intro q8 q29 11 q16 43 rfl rfl) _ _ (Tropic.spot_intro q8 q29 2 (Slot.t s) 43 rfl rfl)
                              (@Tropic.Op.subRow q8 _ q16))) _ q131 :); (Tropic.Lin.finish q8 q29 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 43 2)) (Tropic.spot_intro q8 q29 2 (Slot.t s) 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 35)) (Tropic.Pack.spot (Nat.pow 43 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2)))) (Tropic.Pack.plus
                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 35))))) q132 0 (@Tropic.checked q8 q29 _ 43 rfl rfl)
                                                                           (@Iff.mp _ _ (Tropic.Op.ltNot q8 q40 (Slot.t s)) (Slot.t_pos s)) :)
                            have q135 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q134)
                            have q136 := Tropic.Mag.weak _ _ _ q58 _ _ (Tropic.spot_intro q8 q29 2 (Slot.t s) 43 rfl rfl) _ _ (Tropic.spot_intro q8 q29 11 q16 43 rfl rfl) q135 q42 (Tropic.Mag.twoMark q8 q20)
                            have q139 := Tropic.spot_intro q8 q29 36 (Tropic.Op.sub q8 q23 q16) 43 rfl rfl
                            have q140 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q23 q16)) (Tropic.Op.leSub q8 q23 q16) (@And.left _ _ (@And.right _ _ hs))
                            have q145 := fun (q143 : Tropic.Good q8 true true q23) => @Iff.mp (0 < q28) (¬Tropic.Good q8 true true q28) (Tropic.Op.ltNot q8 q40 q28) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                              (@Tropic.Step.inv_good q8 q28 q23 rfl _ _) q143)
                            have q147 := fun (q137 : ¬Tropic.Cmp q8 q58 q23 q16) => have q138 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q29 11 q16 43 rfl rfl) q137 :); have q141 := (Tropic.Lin.plus _ _ _ _
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 11))) q138 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 36))) (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q139 q140) :); have q142 := (Tropic.Lin.plus _ _ _ _ _
                              (@Tropic.Lin.ofZero q8 q29 _ q23 _ (@Tropic.Lin.radd q8 q29 _ _ (@Tropic.spot_intro q8 q29 36 _ 43 rfl rfl) q16 _ (Tropic.spot_intro q8 q29 11 q16 43 rfl rfl) q23 _ (Tropic.spot_intro q8 q29 8 q23 43 rfl rfl)
                              (@Tropic.Op.subRow q8 q23 q16))) _ q141 :); (Tropic.Lin.finish q8 q29 true q23 true (Tropic.Pack.spot (Nat.pow 43 8)) (Tropic.spot_intro q8 q29 8 q23 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 36)) (Tropic.Pack.spot (Nat.pow 43 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 8)))) (Tropic.Pack.plus
                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 36))))) q142 0 (@Tropic.checked q8 q29 _ 43 rfl rfl) q145 :)
                            have q148 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q29 8 q23 43 rfl rfl) _ _ (Tropic.spot_intro q8 q29 11 q16 43 rfl rfl) (Classical.byContradiction q147) q50 (Tropic.Mag.twoMark q8 q20)
                            have q149 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q136 2) _ q148
                            have q153 := @Iff.mp _ (¬Tropic.Cmp q8 q16 q17 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                            have q154 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q29 16 _ 43 rfl rfl) (@Tropic.Mag.rightMark q8 q20 _ q17 (Tropic.Mag.leftMark _ _ _ _ q54))
                            have q155 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q17 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                            have q156 := Tropic.Mag.weak _ _ _ q58 _ _ (Tropic.spot_intro q8 q29 15 q17 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q29 16 _ 43 rfl rfl) (Tropic.Step.cost_lb q8 q17) (Tropic.Step.cmp_z _ _ _ _ q155)
                              (Tropic.Mag.twoMark q8 q20)
                            have q157 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q30) _ (Tropic.Mag.plus _ _ _ _ q154 _ q156)
                            have q158 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q29 0 q11 43 rfl rfl) _ _ (Tropic.spot_intro q8 q29 15 q17 43 rfl rfl) q153 q14 _ q157 (@Tropic.checked q8 q29 _ 43 rfl rfl)
                            have q159 := @Iff.mp _ (¬Tropic.Cmp q8 q17 q18 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                            have q160 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q30) _ (@Tropic.Mag.plus q8 q29 q20 _ (@Tropic.Mag.marked q8 q29 q20 q18 _ (@Tropic.spot_intro q8 q29 18 _ 43 rfl rfl)
                              (@Tropic.Mag.rightMark q8 q20 _ q18 q54)) _ (@Tropic.Mag.weak q8 q29 q20 q58 q18 _ (Tropic.spot_intro q8 q29 17 q18 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q29 18 _ 43 rfl rfl) (@Tropic.Step.cost_lb q8 q18)
                              (@Tropic.Step.cmp_z q8 q17 q18 q11 q159) (Tropic.Mag.twoMark q8 q20)))
                            have q161 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q29 0 q11 43 rfl rfl) _ _ (Tropic.spot_intro q8 q29 17 q18 43 rfl rfl) q159 q14 _ q160 (@Tropic.checked q8 q29 _ 43 rfl rfl)
                            have q163 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q29 19 q10 43 rfl rfl) _ _ (Tropic.spot_intro q8 q29 0 q11 43 rfl rfl) (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q12) q105
                            have q164 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q29 0 q11 43 rfl rfl) _ _ (Tropic.spot_intro q8 q29 19 q10 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                              (@Params.gaps_d q2))) q14 _ q163 (@Tropic.checked q8 q29 _ 43 rfl rfl)
                            have q165 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                            have q166 := @Iff.mp _ (¬Tropic.Cmp q8 q13 q19 q11) (@Iff.refl _) (And.left (And.right q165))
                            have q167 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q29 21 _ 43 rfl rfl) (@Tropic.Mag.rightMark q8 q20 _ q19 (@Tropic.Mag.leftMark q8 q20 _ q9 (@Tropic.Mag.rootMark q8 q20)))
                            have q168 := Tropic.Mag.plus _ _ _ _ q167 _ (@Tropic.Mag.weak q8 q29 q20 q58 q19 _ (Tropic.spot_intro q8 q29 20 q19 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q29 21 _ 43 rfl rfl) (@Tropic.Step.cost_lb q8 q19)
                              (@Tropic.Step.cmp_z q8 q13 q19 q11 q166) (Tropic.Mag.twoMark q8 q20))
                            have q169 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q30) _ q168
                            have q170 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q29 0 q11 43 rfl rfl) _ _ (Tropic.spot_intro q8 q29 20 q19 43 rfl rfl) q166 q14 _ q169 (@Tropic.checked q8 q29 _ 43 rfl rfl)
                            have q172 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q29 23 _ 43 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q55)
                            have q173 := @Iff.mp _ (¬Tropic.Cmp q8 q19 q15 q11) (@Iff.refl _) (@And.right _ _ (And.right q165))
                            have q174 := Tropic.Mag.weak _ _ _ q58 _ _ (Tropic.spot_intro q8 q29 22 q15 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q29 23 _ 43 rfl rfl) (Tropic.Step.cost_lb q8 q15) (Tropic.Step.cmp_z _ _ _ _ q173)
                              (Tropic.Mag.twoMark q8 q20)
                            have q175 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q30) _ (Tropic.Mag.plus _ _ _ _ q172 _ q174)
                            have q176 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q29 0 q11 43 rfl rfl) _ _ (Tropic.spot_intro q8 q29 22 q15 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q165))) q14 _ q175
                              (@Tropic.checked q8 q29 _ 43 rfl rfl)
                            have q177 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q29 0 q11 43 rfl rfl) _ _ (Tropic.spot_intro q8 q29 17 q18 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))) q14 _ q160
                              (@Tropic.checked q8 q29 _ 43 rfl rfl)
                            have q188 := Tropic.Lin.ofZero _ _ true q25 _ (@Tropic.Lin.rzPlus q8 q29 _ (@Tropic.Lin.radd q8 q29 _ _ (@Tropic.spot_intro q8 q29 37 _ 43 rfl rfl) _ _ q32 _ _ (@Tropic.spot_intro q8 q29 38 _ 43 rfl rfl)
                              (@Tropic.Op.subRow q8 _ _)) _ (@Tropic.Lin.radd q8 q29 q25 _ (Tropic.spot_intro q8 q29 14 q25 43 rfl rfl) q24 _ (Tropic.spot_intro q8 q29 9 q24 43 rfl rfl) _ _ q32 (@Tropic.Op.subRow q8 _ q24)))
                            have q189 := Tropic.spot_intro q8 q29 38 (Slot.mu s / Slot.b s) 43 rfl rfl
                            have q193 := fun (q191 : ¬Tropic.Good q8 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q8 true true (Slot.t s)) (Tropic.Op.ltNot q8 q40 (Slot.t s)) (Slot.t_pos s)
                              (Tropic.Step.sign_cover _ _ q191)
                            have q196 := fun (q194 : ¬Tropic.Good q8 true false q21) => @Iff.mp (0 < q21) (¬Tropic.Good q8 true true q21) (Tropic.Op.ltNot q8 q40 q21) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ q194)
                            have q197 := Tropic.Step.prod_sign q8 (Slot.t s) q21 q22 rfl false false (Classical.byContradiction q193) (Classical.byContradiction q196)
                            let q198 := Tropic.Op.inv q8 q27
                            have q200 := Tropic.Lin.ofZero _ _ true q27 _ (@Tropic.Lin.rzNeg q8 q29 _ (@Tropic.Lin.radd q8 q29 _ _ (@Tropic.spot_intro q8 q29 39 _ 43 rfl rfl) q28 _ (@Tropic.spot_intro q8 q29 40 q28 43 rfl rfl) q27 _
                              (Tropic.spot_intro q8 q29 41 q27 43 rfl rfl) (@Tropic.Op.subRow q8 q27 q28)))
                            have q203 := fun (q201 : ¬Tropic.Good q8 true false q23) => @Iff.mp (0 < q28) (¬Tropic.Good q8 true true q28) (Tropic.Op.ltNot q8 q40 q28) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                              (@Tropic.Step.inv_good q8 q28 q23 rfl _ _) (@Tropic.Step.sign_cover q8 q23 q201))
                            have q204 := Iff.mp (Tropic.Step.inv_good q8 q28 q23 rfl true false) (Classical.byContradiction q203)
                            have q205 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro q8 q29 40 q28 43 rfl rfl) q204
                            have q208 := fun (q206 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 q27 q28)) => Iff.mp (Tropic.Op.ltNot q8 q28 q27) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q27 q28)
                              (@Tropic.Step.sign_cover q8 _ q206))
                            have q209 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (@Tropic.spot_intro q8 q29 39 _ 43 rfl rfl) (Classical.byContradiction q208)
                            have q210 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 40)) q205 (Tropic.Pack.spot (Nat.pow 43 39)) q209
                            have q212 := fun (q199 : ¬Tropic.Good q8 true false q27) => Tropic.Lin.finish q8 q29 true q27 false (Tropic.Pack.spot (Nat.pow 43 41)) (Tropic.spot_intro q8 q29 41 q27 43 rfl rfl) (Tropic.Pack.plus
                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 39)) (Tropic.Pack.spot (Nat.pow 43 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 41))))) (Tropic.Pack.plus
                              (Tropic.Pack.spot (Nat.pow 43 40)) (Tropic.Pack.spot (Nat.pow 43 39)))) (Tropic.Lin.plus _ _ _ _ _ q200 _ q210) 0 (@Tropic.checked q8 q29 _ 43 rfl rfl) q199
                            have q213 := Iff.mpr (Tropic.Step.inv_good q8 q27 q198 rfl true false) (Classical.byContradiction q212)
                            have q214 := Tropic.Step.prod_sign q8 q22 q198 (Slot.mu s / Slot.b s) (Tropic.Op.divRow q8 q22 q27) false false q197 q213
                            have q215 := fun (q190 : Tropic.Promo q8 false q25 (Slot.mu s / Slot.b s)) => Tropic.Step.promo_sign _ _ _ _ q190 q214
                            have q216 := Tropic.Lin.plus _ _ _ _ _ q188 (Tropic.Pack.spot (Nat.pow 43 38)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q189 q215)
                            have q217 := Tropic.spot_intro q8 q29 37 (Tropic.Op.sub q8 (Slot.mu s / Slot.b s) (Slot.nu s)) 43 rfl rfl
                            have q218 := Tropic.Op.leSub q8 (Slot.mu s / Slot.b s) (Slot.nu s)
                            have q219 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 (Slot.mu s / Slot.b s) (Slot.nu s))) q218 (And.left (Slot.nu_bounds s))
                            have q238 := Tropic.spot_intro q8 q29 28 (Tropic.Op.sub q8 q5 (2 * (NF.diff q2.k p + HPrime.log p))) 43 rfl rfl
                            have q239 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q5 (2 * (NF.diff q2.k p + HPrime.log p)))) (@Tropic.Op.leSub q8 q5 _) (@And.right _ _ (@Params.coal_bounds q2 p))
                            have q242 := Tropic.spot_intro q8 q29 29 (Tropic.Op.sub q8 (NF.diff q2.k p) (NF.rd q2.k)) 43 rfl rfl
                            have q243 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 (NF.diff q2.k p) (NF.rd q2.k))) (@Tropic.Op.leSub q8 _ _) (Params.diff_le q2 p)
                            have q244 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 29))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q242 q243) 2
                            have q279 := Tropic.checked q8 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 37)) (Tropic.Pack.spot (Nat.pow 43 3)))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 38)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.spot (Nat.pow 43 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                              (Nat.pow 43 3))))) (Tropic.Pack.spot (Nat.pow 43 38))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9))))) (Tropic.Pack.swap
                              (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 14)) 1))) 43 rfl rfl
                            have q286 := Tropic.checked q8 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 2)) (Tropic.Pack.spot (Nat.pow 43 3))) (Tropic.Pack.swap
                              (Tropic.Pack.spot (Nat.pow 43 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 4)) (Tropic.Pack.spot (Nat.pow 43 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1))))))
                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 2)) (Tropic.Pack.spot (Nat.pow 43 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 7))))
                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot (Nat.pow 43 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9))))) (Tropic.Pack.plus (Tropic.Pack.times
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))) 3) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 11)))) 3)))) (Tropic.Pack.plus
                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5)))) (Tropic.Pack.plus
                              (Tropic.Pack.spot (Nat.pow 43 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.swap
                              (Tropic.Pack.spot (Nat.pow 43 3)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2)))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus
                              (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 9)) (Tropic.Pack.swap (Tropic.Pack.spot
                              (Nat.pow 43 14))))))))) 43 rfl rfl
                            have q291 := fun (q1 : ¬Scale.Mod q4 q6) => have q36 := (fun (q34 : Tropic.Good q8 false false (Slot.t s * Slot.nu s)) => have q35 := (Tropic.Step.prod_left q8 (Slot.t s * Slot.nu s) q5 q6 rfl q34 :);
                              (Tropic.Step.cmp_z q8 q15 q6 q11 q1 q35 :) :); have q37 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q29 2 (Slot.t s) 43 rfl rfl) _ _ q32 _ _ q33 rfl q36 :); have q38 := (Tropic.Mag.plus _ _ _ _
                              (Tropic.Mag.ofUnit _ _ q20 _ q37) _ (@Tropic.Mag.ofUnit q8 q29 q20 _ (@Tropic.Mag.ofMul q8 q29 _ _ q33 q5 _ (@Tropic.spot_intro q8 q29 5 q5 43 rfl rfl) q6 _ (@Tropic.spot_intro q8 q29 1 q6 43 rfl rfl) rfl
                              (@Tropic.Step.cmp_z q8 q15 q6 q11 q1))) :); have q61 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q31 _ q38) _ (Tropic.Mag.plus _ _ _ _ q53 _ q60) :); have q71 := (fun
                              (q69 : Tropic.Good q8 false false q5) => have q70 := (Tropic.Step.prod_right q8 (Slot.t s * Slot.nu s) q5 q6 rfl q69 :); (Tropic.Step.cmp_z q8 q15 q6 q11 q1 q70 :) :); have q102 := (Tropic.Mag.plus _ _ _ _
                              (@Tropic.Mag.ofUnit q8 q29 q20 _ (@Tropic.Mag.ofMul q8 q29 _ _ q33 q5 _ (Tropic.spot_intro q8 q29 5 q5 43 rfl rfl) q6 _ (Tropic.spot_intro q8 q29 1 q6 43 rfl rfl) rfl (@Tropic.Step.cmp_z q8 q15 q6 q11 q1))) _
                              (Tropic.Mag.ofUnit _ _ q20 _ q47) :); have q103 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q37) _ q102 :); have q124 := (fun (q121 : Tropic.Good q8 false false (Slot.nu s)) =>
                              have q122 := (Tropic.Step.prod_right q8 (Slot.t s) (Slot.nu s) (Slot.t s * Slot.nu s) rfl q121 :); have q123 := (Tropic.Step.prod_left q8 (Slot.t s * Slot.nu s) q5 q6 rfl q122 :);
                              (Tropic.Step.cmp_z q8 q15 q6 q11 q1 q123 :) :); have q236 := (fun (q68 : Tropic.Promo q8 true q5 (HPrime.log p)) => have q72 := (Tropic.Step.cmp_link _ q58 _ _ (Tropic.Step.promo_cmp _ _ _ _ q68) q71 :);
                              have q73 := (Tropic.Mag.weak _ _ _ _ _ _ q67 _ _ (Tropic.spot_intro q8 q29 0 q11 43 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp) q72 (@Tropic.Mag.rightMark q8 q20 _ q9
                              (@Tropic.Mag.rootMark q8 q20)) :); have q98 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q73 _ q97) _ (@Tropic.Mag.plus q8 q29 q20 _ (@Tropic.Mag.weak q8 q29 q20 q58 q5 _
                              (Tropic.spot_intro q8 q29 5 q5 43 rfl rfl) _ _ q67 (Tropic.Step.promo_cmp _ _ _ _ q68) q71 (Tropic.Mag.twoMark q8 q20)) _ (@Tropic.Mag.weak q8 q29 q20 q58 q21 _
                              (Tropic.spot_intro q8 q29 6 q21 43 rfl rfl) _ _ q74 q96 q45 (Tropic.Mag.twoMark q8 q20))) :); have q104 := (Tropic.Mag.plus _ _ _ _ q103 _ (@Tropic.Mag.plus q8 q29 q20 _ (@Tropic.Mag.plus q8 q29 q20 _
                              (Tropic.Mag.ofUnit _ _ q20 _ q52) _ (Tropic.Mag.times _ _ _ _ q56 3)) _ (@Tropic.Mag.plus q8 q29 q20 _ (Tropic.Mag.times _ _ _ _ q59 3) _ q73)) :); have q118 := (Tropic.Mag.weak _ _ _ q58 _ _
                              (Tropic.spot_intro q8 q29 5 q5 43 rfl rfl) _ _ q67 (Tropic.Step.promo_cmp _ _ _ _ q68) q71 (Tropic.Mag.twoMark q8 q20) :); have q119 := (Tropic.Mag.plus _ _ _ _ q106 _ (Tropic.Mag.plus _ _ _ _ q117 _ q118) :);
                              have q179 := (fun (q101 : Tropic.Cmp q8 q58 (Slot.nu s) q24) => have q125 := (Tropic.Mag.weak _ _ _ _ _ _ q32 _ _ (Tropic.spot_intro q8 q29 9 q24 43 rfl rfl) q101 q124 (Tropic.Mag.twoMark q8 q20) :);
                              have q150 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q120 _ q125) _ q149 :); have q151 := (Tropic.Mag.plus _ _ _ _ q104 _ (Tropic.Mag.plus _ _ _ _ q119 _ q150) :);
                              have q152 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q29 0 q11 43 rfl rfl) _ _ (Tropic.spot_intro q8 q29 1 q6 43 rfl rfl) q1 q14 _ q151 (@Tropic.checked q8 q29 _ 43 rfl rfl) :);
                              have q162 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q152 q158) q161 :); have q171 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q162 q164) q170 :);
                              have q178 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q171 q176) q177 :); (Tropic.Mag.finish _ _ q178 :) :); have q180 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                              (Tropic.spot_intro q8 q29 9 q24 43 rfl rfl) q179 :); have q184 := (fun (q99 : ¬Tropic.Cmp q8 q58 (Slot.nu s) q25) => have q181 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                              (Tropic.spot_intro q8 q29 14 q25 43 rfl rfl) q99 :); have q182 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 9)) q180 (Tropic.Pack.spot (Nat.pow 43 14)) q181 :); (Tropic.Lin.finish q8 q29 false
                              (Slot.nu s) false (Tropic.Pack.spot (Nat.pow 43 3)) q32 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.spot (Nat.pow 43 9)))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 9)) (Tropic.Pack.spot (Nat.pow 43 14)))) (Tropic.Lin.plus _ _ _ _ _ q100 _ q182) 0
                              (@Tropic.checked q8 q29 _ 43 rfl rfl) q124 :) :); have q185 := (Tropic.Mag.weak _ _ _ _ _ _ q32 _ _ (Tropic.spot_intro q8 q29 14 q25 43 rfl rfl) (Classical.byContradiction q184) q124
                              (Tropic.Mag.twoMark q8 q20) :); have q186 := (Tropic.Mag.plus _ _ _ _ q185 _ (Tropic.Mag.times _ _ _ _ q136 2) :); have q225 := (fun (q222 : Tropic.Good q8 true false q25) =>
                              have q223 := (Tropic.Step.sign_zero _ _ q222 (@Iff.mp _ _ (@Tropic.Op.leSub q8 _ q24) (@And.right _ _ (Slot.nu_bounds s))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q184) q124 q223 :) :);
                              have q227 := (fun (q187 : ¬Tropic.Cmp q8 q58 q25 q24) => have q220 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q29 9 q24 43 rfl rfl) q187 :); have q221 := (Tropic.Lin.plus _ _ _ _
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 37))) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q217 q219) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9))) q220 :); (Tropic.Lin.finish q8 q29 true q25 false
                              (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.spot_intro q8 q29 14 q25 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 37))
                              (Tropic.Pack.spot (Nat.pow 43 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 38)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.spot (Nat.pow 43 9)))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))))) (Tropic.Pack.spot (Nat.pow 43 38))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 37))) (Tropic.Pack.swap (Tropic.Pack.spot
                              (Nat.pow 43 9))))) (Tropic.Lin.plus _ _ _ _ _ q216 _ q221) 0 (@Tropic.checked q8 q29 _ 43 rfl rfl) q225 :) :); have q228 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q184) q124 :);
                              have q229 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q29 14 q25 43 rfl rfl) _ _ (Tropic.spot_intro q8 q29 9 q24 43 rfl rfl) (Classical.byContradiction q227) q228 (Tropic.Mag.twoMark q8 q20) :);
                              have q230 := (Tropic.Mag.plus _ _ _ _ q186 _ (Tropic.Mag.plus _ _ _ _ q148 _ q229) :); have q231 := (Tropic.Mag.plus _ _ _ _ q61 _ (Tropic.Mag.plus _ _ _ _ q98 _ q230) :);
                              have q232 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q29 0 q11 43 rfl rfl) _ _ (Tropic.spot_intro q8 q29 1 q6 43 rfl rfl) q1 q14 _ q231 (@Tropic.checked q8 q29 _ 43 rfl rfl) :);
                              have q233 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q232 q158) q161 :); have q234 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q233 q164) q170 :);
                              have q235 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q234 q176) q177 :); (Tropic.Mag.finish _ _ q235 :) :); have q237 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                              (Nat.pow 43 25))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q67 q236) 2 :); have q250 := (fun (q247 : Tropic.Good q8 true true q5) => have q248 := (Tropic.Step.sign_zero q8 q5 (@And.left _ _
                              (@Params.coal_bounds q2 p)) q247 :); have q249 := (Tropic.Step.prod_right q8 (Slot.t s * Slot.nu s) q5 q6 rfl q248 :); (Tropic.Step.cmp_z q8 q15 q6 q11 q1 q249 :) :); have q252 := (fun
                              (q62 : ¬Tropic.Cmp q8 q58 q5 (NF.rd q2.k)) => have q240 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q8 q29 12 _ 43 rfl rfl) q62 :); have q241 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                              (Tropic.Pack.spot (Nat.pow 43 12))) q240 2 :); have q245 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 28))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q238 q239) _
                              (Tropic.Lin.plus _ _ _ _ _ q241 _ q244) :); have q246 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q66 _ q237) _ q245 :); (Tropic.Lin.finish q8 q29 true q5 true (Tropic.Pack.spot (Nat.pow 43 5))
                              (Tropic.spot_intro q8 q29 5 q5 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 24))
                              (Tropic.Pack.spot (Nat.pow 43 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 26)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 27)) 1) (Tropic.Pack.swap
                              (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 26)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 28)) (Tropic.Pack.spot (Nat.pow 43 27))) (Tropic.Pack.swap
                              (Tropic.Pack.spot (Nat.pow 43 5)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 29)) (Tropic.Pack.spot (Nat.pow 43 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                              (Nat.pow 43 24)))) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 25))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 28))) (Tropic.Pack.plus (Tropic.Pack.times
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 29))) 2)))) q246 0 (@Tropic.checked q8 q29 _ 43 rfl rfl) q250 :) :);
                              have q253 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q252) q71 :); have q254 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q8 q29 12 _ 43 rfl rfl) _ _
                              (Tropic.spot_intro q8 q29 0 q11 43 rfl rfl) (Params.mod_rd q2) q253 (@Tropic.Mag.rightMark q8 q20 _ q9 (@Tropic.Mag.rootMark q8 q20)) :); have q255 := (Tropic.Mag.plus _ _ _ _
                              (Tropic.Mag.plus _ _ _ _ q254 _ q97) _ (@Tropic.Mag.plus q8 q29 q20 _ (@Tropic.Mag.weak q8 q29 q20 q58 q5 _ (Tropic.spot_intro q8 q29 5 q5 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q29 12 _ 43 rfl rfl)
                              (Classical.byContradiction q252) q71 (Tropic.Mag.twoMark q8 q20)) _ (@Tropic.Mag.weak q8 q29 q20 q58 q21 _ (Tropic.spot_intro q8 q29 6 q21 43 rfl rfl) _ _ q74 q96 q45 (Tropic.Mag.twoMark q8 q20))) :);
                              have q258 := (Tropic.Mag.plus _ _ _ _ q254 _ (@Tropic.Mag.plus q8 q29 q20 _ q97 _ (@Tropic.Mag.weak q8 q29 q20 q58 q5 _ (Tropic.spot_intro q8 q29 5 q5 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q29 12 _ 43 rfl rfl)
                              (Classical.byContradiction q252) q71 (Tropic.Mag.twoMark q8 q20))) :); have q264 := (fun (q257 : Tropic.Cmp q8 q58 (Slot.nu s) q24) => have q259 := (Tropic.Mag.plus _ _ _ _ q258 _ (@Tropic.Mag.plus q8 q29 q20 _
                              (@Tropic.Mag.plus q8 q29 q20 _ (@Tropic.Mag.weak q8 q29 q20 q58 q21 _ (Tropic.spot_intro q8 q29 6 q21 43 rfl rfl) _ _ q74 q96 q45 (Tropic.Mag.twoMark q8 q20)) _ (@Tropic.Mag.weak q8 q29 q20 q58 _ _ q32 q24 _
                              (Tropic.spot_intro q8 q29 9 q24 43 rfl rfl) q257 q124 (Tropic.Mag.twoMark q8 q20))) _ q149) :); have q260 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q29 0 q11 43 rfl rfl) _ _
                              (Tropic.spot_intro q8 q29 1 q6 43 rfl rfl) q1 q14 _ (Tropic.Mag.plus _ _ _ _ q61 _ q259) (@Tropic.checked q8 q29 _ 43 rfl rfl) :); have q261 := (Tropic.Mag.joinOut _ _ _ _
                              (Tropic.Mag.joinOut _ _ _ _ q260 q158) q161 :); have q262 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q261 q164) q170 :); have q263 := (Tropic.Mag.joinOut _ _ _ _
                              (Tropic.Mag.joinOut _ _ _ _ q262 q176) q177 :); (Tropic.Mag.finish _ _ q263 :) :); have q265 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q29 9 q24 43 rfl rfl) q264 :); have q269 := (fun
                              (q256 : ¬Tropic.Cmp q8 q58 (Slot.nu s) q25) => have q266 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q29 14 q25 43 rfl rfl) q256 :); have q267 := (Tropic.Lin.plus _ _ _ _
                              (Tropic.Pack.spot (Nat.pow 43 9)) q265 (Tropic.Pack.spot (Nat.pow 43 14)) q266 :); (Tropic.Lin.finish q8 q29 false (Slot.nu s) false (Tropic.Pack.spot (Nat.pow 43 3)) q32 (Tropic.Pack.plus (Tropic.Pack.swap
                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.spot (Nat.pow 43 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))))) (Tropic.Pack.plus (Tropic.Pack.spot
                              (Nat.pow 43 9)) (Tropic.Pack.spot (Nat.pow 43 14)))) (Tropic.Lin.plus _ _ _ _ _ q100 _ q267) 0 (@Tropic.checked q8 q29 _ 43 rfl rfl) q124 :) :); have q270 := (Tropic.Mag.weak _ _ _ _ _ _ q32 _ _
                              (Tropic.spot_intro q8 q29 14 q25 43 rfl rfl) (Classical.byContradiction q269) q124 (Tropic.Mag.twoMark q8 q20) :); have q271 := (Tropic.Mag.plus _ _ _ _ q270 _ (Tropic.Mag.times _ _ _ _ q136 2) :);
                              have q276 := (fun (q273 : Tropic.Good q8 true false q25) => have q274 := (Tropic.Step.sign_zero _ _ q273 (@Iff.mp _ _ (@Tropic.Op.leSub q8 _ q24) (@And.right _ _ (Slot.nu_bounds s))) :);
                              (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q269) q124 q274 :) :); have q281 := (fun (q272 : ¬Tropic.Cmp q8 q58 q25 q24) => have q277 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                              (Tropic.spot_intro q8 q29 9 q24 43 rfl rfl) q272 :); have q278 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 37))) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q217 q219) (Tropic.Pack.swap
                              (Tropic.Pack.spot (Nat.pow 43 9))) q277 :); (Tropic.Lin.finish q8 q29 true q25 false (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.spot_intro q8 q29 14 q25 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 37)) (Tropic.Pack.spot (Nat.pow 43 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 38)))) (Tropic.Pack.plus
                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.spot (Nat.pow 43 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))))) (Tropic.Pack.spot (Nat.pow 43 38))) (Tropic.Pack.plus
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9))))) (Tropic.Lin.plus _ _ _ _ _ q216 _ q278) 0 q279 q276 :) :); have q282 := (Tropic.Step.cmp_link _ _ _ _
                              (Classical.byContradiction q269) q124 :); have q283 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q29 14 q25 43 rfl rfl) _ _ (Tropic.spot_intro q8 q29 9 q24 43 rfl rfl)
                              (Classical.byContradiction q281) q282 (Tropic.Mag.twoMark q8 q20) :); have q284 := (Tropic.Mag.plus _ _ _ _ q271 _ (Tropic.Mag.plus _ _ _ _ q148 _ q283) :); have q285 := (Tropic.Mag.plus _ _ _ _ q61 _
                              (Tropic.Mag.plus _ _ _ _ q255 _ q284) :); have q287 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q29 0 q11 43 rfl rfl) _ _ (Tropic.spot_intro q8 q29 1 q6 43 rfl rfl) q1 q14 _ q285 q286 :);
                              have q288 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q287 q158) q161 :); have q289 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q288 q164) q170 :);
                              have q290 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q289 q176) (@Tropic.Mag.forceOut q8 q29 q20 q9 q11 _ (Tropic.spot_intro q8 q29 0 q11 43 rfl rfl) q16 _
                              (Tropic.spot_intro q8 q29 11 q16 43 rfl rfl) q57 q14 _ (@Tropic.Mag.plus q8 q29 q20 _ (Tropic.Mag.ofUnit _ _ q20 _ q30) _ (@Tropic.Mag.plus q8 q29 q20 _ q56 _ q59)) (@Tropic.checked q8 q29 _ 43 rfl rfl)) :);
                              (Tropic.Mag.finish _ _ q290 :)
                            exact Classical.byContradiction q291)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                        let q2 := z.toParams
                                                                        let q3 := q2.toSettings
                                                                        let q4 := q3.G
                                                                        let q5 := Slot.t s * HPrime.log p
                                                                        let q6 := q5 * Slot.nu s
                                                                        have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                        let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                                        let q9 := Scale.v q3.u
                                                                        let q10 := q3.bar
                                                                        let q11 := Tropic.Step.one q8
                                                                        have q12 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q10 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                        let q13 := Scale.v q3.r
                                                                        have q14 := Tropic.Step.cmp_link q8 q13 q10 q11 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q12)
                                                                        let q15 := Scale.v q4
                                                                        let q16 := Params.slotCap q2
                                                                        let q17 := Params.floorWide q2
                                                                        let q18 := Scale.v (Params.d q2)
                                                                        let q19 := Scale.v q3.h
                                                                        let q20 := Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q15 q16) q17) q18) q13) q19) q9
                                                                        let q21 := HB.ell (Slot.I s)
                                                                        let q22 := Slot.t s * Slot.ell s
                                                                        let q23 := (Slot.a s)⁻¹
                                                                        let q24 := Slot.mu s / Slot.a s
                                                                        let q25 := Tropic.Op.sub q8 (Slot.nu s) q24
                                                                        let q26 := HB.b (Slot.I s)
                                                                        let q27 := HB.a (Slot.I s)
                                                                        let q28 : (Tropic.Basis q8) := { base := 39, env := Tropic.fork q8 14 (Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q11) (Tropic.fork q8 1 (fun h =>
                                                                                                           q6) fun h => Slot.t s)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => HPrime.log p) fun h => q5) (Tropic.fork q8 5 (fun h =>
                                                                                                           Slot.nu s) fun h => q21))) (Tropic.fork q8 10 (Tropic.fork q8 8 (Tropic.fork q8 7 (fun h => q22) fun h => q23) (Tropic.fork q8 9
                                                                                                           (fun h => q24) fun h => Tropic.Step.cost q8 q16)) (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => q16) fun h => q25)
                                                                                                           (Tropic.fork q8 13 (fun h => q17) fun h => Tropic.Step.cost q8 q17)))) (Tropic.fork q8 21 (Tropic.fork q8 17 (Tropic.fork q8 15
                                                                          (fun h => q18) (Tropic.fork q8 16 (fun h => Tropic.Step.cost q8 q18) fun h => q10)) (Tropic.fork q8 19 (Tropic.fork q8 18 (fun h => q19) fun h =>
                                                                          Tropic.Step.cost q8 q19) (Tropic.fork q8 20 (fun h => q15) fun h => Tropic.Step.cost q8 q15))) (Tropic.fork q8 25 (Tropic.fork q8 23 (Tropic.fork q8 22 (fun h =>
                                                                          Tropic.Op.sub q8 (Slot.t s) q16) fun h => Tropic.Op.sub q8 q23 q16) (Tropic.fork q8 24 (fun h => Tropic.Op.sub q8 q11 q21) fun h => Tropic.Op.sub q8
                                                                          (Slot.mu s / Slot.b s) (Slot.nu s))) (Tropic.fork q8 27 (Tropic.fork q8 26 (fun h => Slot.mu s / Slot.b s) fun h => Tropic.Op.sub q8 q26 q27) (Tropic.fork q8 28
                                                                          (fun h => q27) fun h => q26)))) }
                                                                        have q29 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q28 0 q11 39 rfl rfl)
                                                                        have q30 := Tropic.Mag.ofUnit _ _ q20 _ (Tropic.Mag.negUnit _ _ _ q29)
                                                                        have q31 := Tropic.spot_intro q8 q28 3 (HPrime.log p) 39 rfl rfl
                                                                        let q38 := Tropic.Step.zero q8
                                                                        have q40 := fun (q37 : Tropic.Good q8 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q8 true true (Slot.t s)) (Tropic.Op.ltNot q8 q38 (Slot.t s))
                                                                          (Slot.t_pos s) (Tropic.Step.of_zero q8 (Slot.t s) true q37)
                                                                        have q43 := fun (q41 : Tropic.Good q8 false false q21) => @Iff.mp (0 < q21) (¬Tropic.Good q8 true true q21) (Tropic.Op.ltNot q8 q38 q21) (HB.ell_pos (Slot.I s))
                                                                          (Tropic.Step.of_zero q8 q21 true q41)
                                                                        have q44 := Tropic.Step.prod_nz q8 (Slot.t s) q21 q22 rfl q40 q43
                                                                        have q45 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q28 2 (Slot.t s) 39 rfl rfl) _ _ (Tropic.spot_intro q8 q28 6 q21 39 rfl rfl) _ _
                                                                          (Tropic.spot_intro q8 q28 7 q22 39 rfl rfl) rfl q44
                                                                        have q48 := fun (q46 : Tropic.Good q8 false false q23) => @Iff.mp (0 < q27) (¬Tropic.Good q8 true true q27) (Tropic.Op.ltNot q8 q38 q27) (HB.a_pos (Slot.I s))
                                                                          (@Iff.mp _ _ (@Tropic.Step.inv_good q8 q27 q23 rfl _ _) (@Tropic.Step.of_zero q8 q23 _ q46))
                                                                        have q49 := Tropic.Step.prod_nz q8 q22 q23 q24 (Tropic.Op.divRow q8 q22 q27) q44 q48
                                                                        have q50 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q28 7 q22 39 rfl rfl) _ _ (Tropic.spot_intro q8 q28 8 q23 39 rfl rfl) _ _
                                                                          (Tropic.spot_intro q8 q28 9 q24 39 rfl rfl) (Tropic.Op.divRow q8 q22 q27) q49
                                                                        have q51 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q8 q20 _ q19 (@Tropic.Mag.leftMark q8 q20 _ q9 (@Tropic.Mag.rootMark q8 q20)))
                                                                        have q52 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q51)
                                                                        have q53 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q28 10 _ 39 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q52)
                                                                        have q54 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q50) _ (Tropic.Mag.times _ _ _ _ q53 3)
                                                                        have q55 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q45) _ q54
                                                                        have q57 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q16 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                        let q58 := Tropic.Step.two q8
                                                                        have q59 := Tropic.Mag.weak _ _ _ q58 _ _ (Tropic.spot_intro q8 q28 11 q16 39 rfl rfl) _ _ (@Tropic.spot_intro q8 q28 10 _ 39 rfl rfl) (Tropic.Step.cost_lb q8 q16)
                                                                          (Tropic.Step.cmp_z _ _ _ _ q57) (Tropic.Mag.twoMark q8 q20)
                                                                        have q65 := Tropic.spot_intro q8 q28 5 (Slot.nu s) 39 rfl rfl
                                                                        have q67 := Tropic.Lin.ofZero _ _ false (Slot.nu s) _ (@Tropic.Lin.rzNeg q8 q28 _ (@Tropic.Lin.radd q8 q28 q25 _ (Tropic.spot_intro q8 q28 12 q25 39 rfl rfl) q24 _
                                                                          (Tropic.spot_intro q8 q28 9 q24 39 rfl rfl) _ _ q65 (@Tropic.Op.subRow q8 _ q24)))
                                                                        have q76 := Tropic.spot_intro q8 q28 22 (Tropic.Op.sub q8 (Slot.t s) q16) 39 rfl rfl
                                                                        have q77 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 (Slot.t s) q16)) (Tropic.Op.leSub q8 (Slot.t s) q16) (@And.right _ _ (@And.right _ _ hs))
                                                                        have q81 := fun (q74 : ¬Tropic.Promo q8 true (Slot.t s) q16) => have q75 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q28 11 q16 39 rfl rfl) q74 :);
                                                                          have q78 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11))) q75 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 22)))
                                                                          (Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q76 q77) :); have q79 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q28 _ _ _ (@Tropic.Lin.radd q8 q28 _ _
                                                                          (@Tropic.spot_intro q8 q28 22 _ 39 rfl rfl) q16 _ (Tropic.spot_intro q8 q28 11 q16 39 rfl rfl) _ _ (Tropic.spot_intro q8 q28 2 (Slot.t s) 39 rfl rfl)
                                                                          (@Tropic.Op.subRow q8 _ q16))) _ q78 :); (Tropic.Lin.finish q8 q28 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.spot_intro q8 q28 2
                                                                                                                      (Slot.t s) 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 22))
                                                                                                                      (Tropic.Pack.spot (Nat.pow 39 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2)))) (Tropic.Pack.plus
                                                                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 22))))) q79 0
                                                                                                                      (@Tropic.checked q8 q28 _ 39 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q8 q38 (Slot.t s)) (Slot.t_pos s)) :)
                                                                        have q82 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q81)
                                                                        have q83 := Tropic.Mag.weak _ _ _ q58 _ _ (Tropic.spot_intro q8 q28 2 (Slot.t s) 39 rfl rfl) _ _ (Tropic.spot_intro q8 q28 11 q16 39 rfl rfl) q82 q40
                                                                          (Tropic.Mag.twoMark q8 q20)
                                                                        have q86 := Tropic.spot_intro q8 q28 23 (Tropic.Op.sub q8 q23 q16) 39 rfl rfl
                                                                        have q87 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q23 q16)) (Tropic.Op.leSub q8 q23 q16) (@And.left _ _ (@And.right _ _ hs))
                                                                        have q92 := fun (q90 : Tropic.Good q8 true true q23) => @Iff.mp (0 < q27) (¬Tropic.Good q8 true true q27) (Tropic.Op.ltNot q8 q38 q27) (HB.a_pos (Slot.I s))
                                                                          (@Iff.mp _ _ (@Tropic.Step.inv_good q8 q27 q23 rfl _ _) q90)
                                                                        have q94 := fun (q84 : ¬Tropic.Cmp q8 q58 q23 q16) => have q85 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q28 11 q16 39 rfl rfl) q84 :);
                                                                          have q88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11))) q85 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 23)))
                                                                          (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q86 q87) :); have q89 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q28 _ q23 _ (@Tropic.Lin.radd q8 q28 _ _
                                                                          (@Tropic.spot_intro q8 q28 23 _ 39 rfl rfl) q16 _ (Tropic.spot_intro q8 q28 11 q16 39 rfl rfl) q23 _ (Tropic.spot_intro q8 q28 8 q23 39 rfl rfl)
                                                                          (@Tropic.Op.subRow q8 q23 q16))) _ q88 :); (Tropic.Lin.finish q8 q28 true q23 true (Tropic.Pack.spot (Nat.pow 39 8)) (Tropic.spot_intro q8 q28 8 q23 39 rfl rfl)
                                                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 23)) (Tropic.Pack.spot
                                                                                                                        (Nat.pow 39 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                        (Tropic.Pack.spot (Nat.pow 39 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 23))))) q89 0
                                                                                                                        (@Tropic.checked q8 q28 _ 39 rfl rfl) q92 :)
                                                                        have q95 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q28 8 q23 39 rfl rfl) _ _ (Tropic.spot_intro q8 q28 11 q16 39 rfl rfl) (Classical.byContradiction q94) q48
                                                                          (Tropic.Mag.twoMark q8 q20)
                                                                        have q97 := Tropic.Lin.ofZero _ _ true q21 _ (@Tropic.Lin.rzNeg q8 q28 _ (@Tropic.Lin.radd q8 q28 _ _ (@Tropic.spot_intro q8 q28 24 _ 39 rfl rfl) q21 _
                                                                          (Tropic.spot_intro q8 q28 6 q21 39 rfl rfl) q11 _ (Tropic.spot_intro q8 q28 0 q11 39 rfl rfl) (@Tropic.Op.subRow q8 q11 q21)))
                                                                        have q101 := fun (q99 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 q11 q21)) => @Iff.mp (q21 < 1) _ (Tropic.Op.ltNot q8 q21 q11) (Slot.ell_lt s) (@Iff.mpr _ _
                                                                          (@Tropic.Op.leSub q8 q11 q21) (@Tropic.Step.sign_cover q8 _ q99))
                                                                        have q102 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (@Tropic.spot_intro q8 q28 24 _ 39 rfl rfl) (Classical.byContradiction q101)
                                                                        have q105 := fun (q96 : ¬Tropic.Cmp q8 q58 q21 q11) => have q98 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q28 0 q11 39 rfl rfl) q96 :);
                                                                          have q103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0))) q98 (Tropic.Pack.spot (Nat.pow 39 24)) q102 :);
                                                                          (Tropic.Lin.finish q8 q28 true q21 true (Tropic.Pack.spot (Nat.pow 39 6)) (Tropic.spot_intro q8 q28 6 q21 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 24)) (Tropic.Pack.spot (Nat.pow 39 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0)))))
                                                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0))) (Tropic.Pack.spot (Nat.pow 39 24)))) (Tropic.Lin.plus _ _ _ _ _ q97 _ q103) 0
                                                                             (@Tropic.checked q8 q28 _ 39 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q8 q38 q21) (HB.ell_pos (Slot.I s))) :)
                                                                        have q106 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q28 6 q21 39 rfl rfl) _ _ (Tropic.spot_intro q8 q28 0 q11 39 rfl rfl)
                                                                          (Classical.byContradiction q105) q43 (Tropic.Mag.twoMark q8 q20)
                                                                        have q107 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q83 2) _ (Tropic.Mag.plus _ _ _ _ q95 _ q106)
                                                                        have q110 := @Iff.mp _ (¬Tropic.Cmp q8 q16 q17 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                        have q111 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q28 14 _ 39 rfl rfl) (@Tropic.Mag.rightMark q8 q20 _ q17 (Tropic.Mag.leftMark _ _ _ _ q51))
                                                                        have q112 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q17 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                        have q113 := Tropic.Mag.weak _ _ _ q58 _ _ (Tropic.spot_intro q8 q28 13 q17 39 rfl rfl) _ _ (@Tropic.spot_intro q8 q28 14 _ 39 rfl rfl) (Tropic.Step.cost_lb q8 q17)
                                                                          (Tropic.Step.cmp_z _ _ _ _ q112) (Tropic.Mag.twoMark q8 q20)
                                                                        have q114 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q29) _ (Tropic.Mag.plus _ _ _ _ q111 _ q113)
                                                                        have q115 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q28 0 q11 39 rfl rfl) _ _ (Tropic.spot_intro q8 q28 13 q17 39 rfl rfl) q110 q14 _ q114
                                                                          (@Tropic.checked q8 q28 _ 39 rfl rfl)
                                                                        have q116 := @Iff.mp _ (¬Tropic.Cmp q8 q17 q18 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                        have q117 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q29) _ (@Tropic.Mag.plus q8 q28 q20 _ (@Tropic.Mag.marked q8 q28 q20 q18 _
                                                                          (@Tropic.spot_intro q8 q28 16 _ 39 rfl rfl) (@Tropic.Mag.rightMark q8 q20 _ q18 q51)) _ (@Tropic.Mag.weak q8 q28 q20 q58 q18 _
                                                                          (Tropic.spot_intro q8 q28 15 q18 39 rfl rfl) _ _ (@Tropic.spot_intro q8 q28 16 _ 39 rfl rfl) (@Tropic.Step.cost_lb q8 q18) (@Tropic.Step.cmp_z q8 q17 q18 q11 q116)
                                                                          (Tropic.Mag.twoMark q8 q20)))
                                                                        have q118 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q28 0 q11 39 rfl rfl) _ _ (Tropic.spot_intro q8 q28 15 q18 39 rfl rfl) q116 q14 _ q117
                                                                          (@Tropic.checked q8 q28 _ 39 rfl rfl)
                                                                        have q120 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q8 q20 _ q19 (@Tropic.Mag.leftMark q8 q20 _ q9 (@Tropic.Mag.rootMark q8 q20)))
                                                                        have q121 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q28 17 q10 39 rfl rfl) _ _ (Tropic.spot_intro q8 q28 0 q11 39 rfl rfl) (@And.right _ _
                                                                          (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q12) q120
                                                                        have q122 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q28 0 q11 39 rfl rfl) _ _ (Tropic.spot_intro q8 q28 17 q10 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                          (@And.right _ _ (@Params.gaps_d q2))) q14 _ q121 (@Tropic.checked q8 q28 _ 39 rfl rfl)
                                                                        have q123 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                        have q124 := @Iff.mp _ (¬Tropic.Cmp q8 q13 q19 q11) (@Iff.refl _) (And.left (And.right q123))
                                                                        have q125 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q28 19 _ 39 rfl rfl) (@Tropic.Mag.rightMark q8 q20 _ q19 (@Tropic.Mag.leftMark q8 q20 _ q9
                                                                          (@Tropic.Mag.rootMark q8 q20)))
                                                                        have q126 := Tropic.Mag.plus _ _ _ _ q125 _ (@Tropic.Mag.weak q8 q28 q20 q58 q19 _ (Tropic.spot_intro q8 q28 18 q19 39 rfl rfl) _ _
                                                                          (@Tropic.spot_intro q8 q28 19 _ 39 rfl rfl) (@Tropic.Step.cost_lb q8 q19) (@Tropic.Step.cmp_z q8 q13 q19 q11 q124) (Tropic.Mag.twoMark q8 q20))
                                                                        have q127 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q29) _ q126
                                                                        have q128 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q28 0 q11 39 rfl rfl) _ _ (Tropic.spot_intro q8 q28 18 q19 39 rfl rfl) q124 q14 _ q127
                                                                          (@Tropic.checked q8 q28 _ 39 rfl rfl)
                                                                        have q130 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q28 21 _ 39 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q52)
                                                                        have q131 := @Iff.mp _ (¬Tropic.Cmp q8 q19 q15 q11) (@Iff.refl _) (@And.right _ _ (And.right q123))
                                                                        have q132 := Tropic.Mag.weak _ _ _ q58 _ _ (Tropic.spot_intro q8 q28 20 q15 39 rfl rfl) _ _ (@Tropic.spot_intro q8 q28 21 _ 39 rfl rfl) (Tropic.Step.cost_lb q8 q15)
                                                                          (Tropic.Step.cmp_z _ _ _ _ q131) (Tropic.Mag.twoMark q8 q20)
                                                                        have q133 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q29) _ (Tropic.Mag.plus _ _ _ _ q130 _ q132)
                                                                        have q134 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q28 0 q11 39 rfl rfl) _ _ (Tropic.spot_intro q8 q28 20 q15 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                          (@And.right _ _ (And.right q123))) q14 _ q133 (@Tropic.checked q8 q28 _ 39 rfl rfl)
                                                                        have q135 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q28 0 q11 39 rfl rfl) _ _ (Tropic.spot_intro q8 q28 15 q18 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                          (@And.left _ _ (@Params.gaps_d q2))) q14 _ q117 (@Tropic.checked q8 q28 _ 39 rfl rfl)
                                                                        have q146 := Tropic.Lin.ofZero _ _ true q25 _ (@Tropic.Lin.rzPlus q8 q28 _ (@Tropic.Lin.radd q8 q28 _ _ (@Tropic.spot_intro q8 q28 25 _ 39 rfl rfl) _ _ q65 _ _
                                                                          (@Tropic.spot_intro q8 q28 26 _ 39 rfl rfl) (@Tropic.Op.subRow q8 _ _)) _ (@Tropic.Lin.radd q8 q28 q25 _ (Tropic.spot_intro q8 q28 12 q25 39 rfl rfl) q24 _
                                                                          (Tropic.spot_intro q8 q28 9 q24 39 rfl rfl) _ _ q65 (@Tropic.Op.subRow q8 _ q24)))
                                                                        have q147 := Tropic.spot_intro q8 q28 26 (Slot.mu s / Slot.b s) 39 rfl rfl
                                                                        have q151 := fun (q149 : ¬Tropic.Good q8 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q8 true true (Slot.t s)) (Tropic.Op.ltNot q8 q38 (Slot.t s))
                                                                          (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q149)
                                                                        have q154 := fun (q152 : ¬Tropic.Good q8 true false q21) => @Iff.mp (0 < q21) (¬Tropic.Good q8 true true q21) (Tropic.Op.ltNot q8 q38 q21) (HB.ell_pos (Slot.I s))
                                                                          (Tropic.Step.sign_cover _ _ q152)
                                                                        have q155 := Tropic.Step.prod_sign q8 (Slot.t s) q21 q22 rfl false false (Classical.byContradiction q151) (Classical.byContradiction q154)
                                                                        let q156 := Tropic.Op.inv q8 q26
                                                                        have q158 := Tropic.Lin.ofZero _ _ true q26 _ (@Tropic.Lin.rzNeg q8 q28 _ (@Tropic.Lin.radd q8 q28 _ _ (@Tropic.spot_intro q8 q28 27 _ 39 rfl rfl) q27 _
                                                                          (@Tropic.spot_intro q8 q28 28 q27 39 rfl rfl) q26 _ (Tropic.spot_intro q8 q28 29 q26 39 rfl rfl) (@Tropic.Op.subRow q8 q26 q27)))
                                                                        have q161 := fun (q159 : ¬Tropic.Good q8 true false q23) => @Iff.mp (0 < q27) (¬Tropic.Good q8 true true q27) (Tropic.Op.ltNot q8 q38 q27) (HB.a_pos (Slot.I s))
                                                                          (@Iff.mp _ _ (@Tropic.Step.inv_good q8 q27 q23 rfl _ _) (@Tropic.Step.sign_cover q8 q23 q159))
                                                                        have q162 := Iff.mp (Tropic.Step.inv_good q8 q27 q23 rfl true false) (Classical.byContradiction q161)
                                                                        have q163 := Tropic.Lin.ofGood _ _ _ q26 _ _ _ (Tropic.spot_intro q8 q28 28 q27 39 rfl rfl) q162
                                                                        have q166 := fun (q164 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 q26 q27)) => Iff.mp (Tropic.Op.ltNot q8 q27 q26) (HB.lt (Slot.I s)) (@Iff.mpr _ _
                                                                          (@Tropic.Op.leSub q8 q26 q27) (@Tropic.Step.sign_cover q8 _ q164))
                                                                        have q167 := Tropic.Lin.ofGood _ _ _ q26 _ _ _ (@Tropic.spot_intro q8 q28 27 _ 39 rfl rfl) (Classical.byContradiction q166)
                                                                        have q168 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 28)) q163 (Tropic.Pack.spot (Nat.pow 39 27)) q167
                                                                        have q170 := fun (q157 : ¬Tropic.Good q8 true false q26) => Tropic.Lin.finish q8 q28 true q26 false (Tropic.Pack.spot (Nat.pow 39 29))
                                                                          (Tropic.spot_intro q8 q28 29 q26 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 27))
                                                                          (Tropic.Pack.spot (Nat.pow 39 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 29))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 28)) (Tropic.Pack.spot
                                                                          (Nat.pow 39 27)))) (Tropic.Lin.plus _ _ _ _ _ q158 _ q168) 0 (@Tropic.checked q8 q28 _ 39 rfl rfl) q157
                                                                        have q171 := Iff.mpr (Tropic.Step.inv_good q8 q26 q156 rfl true false) (Classical.byContradiction q170)
                                                                        have q172 := Tropic.Step.prod_sign q8 q22 q156 (Slot.mu s / Slot.b s) (Tropic.Op.divRow q8 q22 q26) false false q155 q171
                                                                        have q173 := fun (q148 : Tropic.Promo q8 false q25 (Slot.mu s / Slot.b s)) => Tropic.Step.promo_sign _ _ _ _ q148 q172
                                                                        have q174 := Tropic.Lin.plus _ _ _ _ _ q146 (Tropic.Pack.spot (Nat.pow 39 26)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q147 q173)
                                                                        have q175 := Tropic.spot_intro q8 q28 25 (Tropic.Op.sub q8 (Slot.mu s / Slot.b s) (Slot.nu s)) 39 rfl rfl
                                                                        have q176 := Tropic.Op.leSub q8 (Slot.mu s / Slot.b s) (Slot.nu s)
                                                                        have q177 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 (Slot.mu s / Slot.b s) (Slot.nu s))) q176 (And.left (Slot.nu_bounds s))
                                                                        have q190 := Tropic.checked q8 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0))))
                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                          (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.Pack.spot (Nat.pow 39 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                          (Tropic.Pack.spot (Nat.pow 39 4)) (Tropic.Pack.spot (Nat.pow 39 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.Pack.spot (Nat.pow 39 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7)))) (Tropic.Pack.plus
                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7)) (Tropic.Pack.spot (Nat.pow 39 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9))))
                                                                          (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 10))) 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                                                          (Tropic.Pack.spot (Nat.pow 39 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11)))) 3) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 0))
                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 5))))))
                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2)))) 2)
                                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                          (Nat.pow 39 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 9)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                          (Nat.pow 39 12))))))))) 39 rfl rfl
                                                                        have q195 := fun (q1 : ¬Scale.Mod q4 q6) => have q34 := (fun (q32 : Tropic.Good q8 false false q5) => have q33 := (Tropic.Step.prod_left q8 q5
                                                                          (Slot.nu s) q6 rfl q32 :); (Tropic.Step.cmp_z q8 q15 q6 q11 q1 q33 :) :); have q35 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q28 2
                                                                          (Slot.t s) 39 rfl rfl) _ _ q31 _ _ (Tropic.spot_intro q8 q28 4 q5 39 rfl rfl) rfl q34 :); have q36 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q35) _
                                                                          (@Tropic.Mag.ofUnit q8 q28 q20 _ (@Tropic.Mag.ofMul q8 q28 q5 _ (Tropic.spot_intro q8 q28 4 q5 39 rfl rfl) _ _ (@Tropic.spot_intro q8 q28 5 _ 39 rfl rfl) q6 _
                                                                          (@Tropic.spot_intro q8 q28 1 q6 39 rfl rfl) rfl (@Tropic.Step.cmp_z q8 q15 q6 q11 q1))) :); have q56 := (Tropic.Mag.plus _ _ _ _
                                                                          (Tropic.Mag.plus _ _ _ _ q30 _ q36) _ q55 :); have q63 := (fun (q60 : Tropic.Good q8 false false (HPrime.log p)) => have q61 := (Tropic.Step.prod_right q8 (Slot.t s)
                                                                          (HPrime.log p) q5 rfl q60 :); have q62 := (Tropic.Step.prod_left q8 q5 (Slot.nu s) q6 rfl q61 :); (Tropic.Step.cmp_z q8 q15 q6 q11 q1 q62 :) :);
                                                                          have q64 := (Tropic.Mag.weak _ _ _ _ _ _ q31 _ _ (Tropic.spot_intro q8 q28 0 q11 39 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp) q63
                                                                          (@Tropic.Mag.rightMark q8 q20 _ q9 (@Tropic.Mag.rootMark q8 q20)) :); have q71 := (fun (q69 : Tropic.Good q8 false false (Slot.nu s)) =>
                                                                          have q70 := (Tropic.Step.prod_right q8 q5 (Slot.nu s) q6 rfl q69 :); (Tropic.Step.cmp_z q8 q15 q6 q11 q1 q70 :) :); have q137 := (fun (q68 : Tropic.Cmp q8 q58
                                                                          (Slot.nu s) q24) => have q72 := (Tropic.Mag.weak _ _ _ _ _ _ q65 _ _ (Tropic.spot_intro q8 q28 9 q24 39 rfl rfl) q68 q71 (Tropic.Mag.twoMark q8 q20) :);
                                                                          have q73 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q59 3) _ (Tropic.Mag.plus _ _ _ _ q64 _ q72) :); have q108 := (Tropic.Mag.plus _ _ _ _ q56 _
                                                                          (Tropic.Mag.plus _ _ _ _ q73 _ q107) :); have q109 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q28 0 q11 39 rfl rfl) _ _
                                                                          (Tropic.spot_intro q8 q28 1 q6 39 rfl rfl) q1 q14 _ q108 (@Tropic.checked q8 q28 _ 39 rfl rfl) :); have q119 := (Tropic.Mag.joinOut _ _ _ _
                                                                          (Tropic.Mag.joinOut _ _ _ _ q109 q115) q118 :); have q129 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q119 q122) q128 :);
                                                                          have q136 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q129 q134) q135 :); (Tropic.Mag.finish _ _ q136 :) :);
                                                                          have q138 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q28 9 q24 39 rfl rfl) q137 :); have q142 := (fun (q66 : ¬Tropic.Cmp q8 q58
                                                                          (Slot.nu s) q25) => have q139 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q28 12 q25 39 rfl rfl) q66 :); have q140 := (Tropic.Lin.plus _ _ _ _
                                                                          (Tropic.Pack.spot (Nat.pow 39 9)) q138 (Tropic.Pack.spot (Nat.pow 39 12)) q139 :); (Tropic.Lin.finish q8 q28 false (Slot.nu s) false (Tropic.Pack.spot
                                                                          (Nat.pow 39 5)) q65 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 12)) (Tropic.Pack.spot (Nat.pow 39 9)))
                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 5))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 9)) (Tropic.Pack.spot (Nat.pow 39 12))))
                                                                          (Tropic.Lin.plus _ _ _ _ _ q67 _ q140) 0 (@Tropic.checked q8 q28 _ 39 rfl rfl) q71 :) :); have q143 := (Tropic.Mag.weak _ _ _ _ _ _ q65 _ _
                                                                          (Tropic.spot_intro q8 q28 12 q25 39 rfl rfl) (Classical.byContradiction q142) q71 (Tropic.Mag.twoMark q8 q20) :); have q144 := (Tropic.Mag.plus _ _ _ _
                                                                          (Tropic.Mag.times _ _ _ _ q59 3) _ (Tropic.Mag.plus _ _ _ _ q64 _ q143) :); have q183 := (fun (q180 : Tropic.Good q8 true false q25) =>
                                                                          have q181 := (Tropic.Step.sign_zero _ _ q180 (@Iff.mp _ _ (@Tropic.Op.leSub q8 _ q24) (@And.right _ _ (Slot.nu_bounds s))) :); (Tropic.Step.cmp_link _ _ _ _
                                                                          (Classical.byContradiction q142) q71 q181 :) :); have q185 := (fun (q145 : ¬Tropic.Cmp q8 q58 q25 q24) => have q178 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                          (Tropic.spot_intro q8 q28 9 q24 39 rfl rfl) q145 :); have q179 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 25)))
                                                                          (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q175 q177) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9))) q178 :); (Tropic.Lin.finish q8 q28 true q25 false (Tropic.Pack.spot
                                                                          (Nat.pow 39 12)) (Tropic.spot_intro q8 q28 12 q25 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                          (Tropic.Pack.spot (Nat.pow 39 25)) (Tropic.Pack.spot (Nat.pow 39 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 26)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                          (Tropic.Pack.spot (Nat.pow 39 12)) (Tropic.Pack.spot (Nat.pow 39 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 5))))) (Tropic.Pack.spot (Nat.pow 39 26)))
                                                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9)))))
                                                                          (Tropic.Lin.plus _ _ _ _ _ q174 _ q179) 0 (@Tropic.checked q8 q28 _ 39 rfl rfl) q183 :) :); have q186 := (Tropic.Step.cmp_link _ _ _ _
                                                                          (Classical.byContradiction q142) q71 :); have q187 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q28 12 q25 39 rfl rfl) _ _
                                                                          (Tropic.spot_intro q8 q28 9 q24 39 rfl rfl) (Classical.byContradiction q185) q186 (Tropic.Mag.twoMark q8 q20) :); have q188 := (Tropic.Mag.plus _ _ _ _
                                                                          (@Tropic.Mag.plus q8 q28 q20 _ (Tropic.Mag.times _ _ _ _ q83 2) _ q95) _ (Tropic.Mag.plus _ _ _ _ q106 _ q187) :); have q189 := (Tropic.Mag.plus _ _ _ _ q56 _
                                                                          (Tropic.Mag.plus _ _ _ _ q144 _ q188) :); have q191 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q28 0 q11 39 rfl rfl) _ _
                                                                          (Tropic.spot_intro q8 q28 1 q6 39 rfl rfl) q1 q14 _ q189 q190 :); have q192 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q191 q115) q118 :);
                                                                          have q193 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q192 q122) q128 :); have q194 := (Tropic.Mag.joinOut _ _ _ _
                                                                          (Tropic.Mag.joinOut _ _ _ _ q193 q134) q135 :); (Tropic.Mag.finish _ _ q194 :)
                                                                        exact Classical.byContradiction q195))]
  exact le_of_eq (congrArg z.G.res (by ring))

theorem mod_cost {m} (hm : z.Valid m) : z.d.Mod (z.cost s p m).val := by
  obtain ⟨l,u⟩ := z.cost_bounds hs hp hm
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toParams
   let q3 := Params.d q2
   let q4 := q2.toSettings
   let q5 := q4.G
   let q6 := Scale.R.val (Plates.cost z.toPlates s p m)
   have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
   let q10 := Tropic.Step.two q9
   let q11 := Slot.mu s / Slot.a s
   let q13 := Scale.v q5
   let q14 := Params.fare q2 p (Mode.shift m) * Slot.nu s
   let q15 := Tropic.Step.one q9
   let q17 := Scale.R.val (Scale.res q5 q14)
   let q18 := q14 - q17
   let q20 := Tropic.Op.sub q9 (Slot.nu s) q11
   let q21 : (Hy ℝ) := hintCast (Mode.shift m)
   let q22 : (Hy ℝ) := hnatCast q4.n
   let q23 := q21 / q22
   let q24 := Params.slotCap q2
   let q25 := HPrime.log p
   let q26 := q21 * q25
   let q27 := q26 / q22
   let q28 := HB.ell (Slot.I s)
   let q29 := Slot.t s * Slot.ell s
   let q30 := (Slot.a s)⁻¹
   let q31 := Params.floorWide q2
   let q32 := Scale.v q3
   let q33 := q6 + q17
   let q34 := Params.coal q2 p
   let q35 := q34 + q25
   let q36 := Slot.t s * Slot.nu s * q35
   have q37 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q38 := Tropic.Op.inv q9 2
   let q39 := q2.k
   let q40 := NF.diff q39 p
   let q41 := Tropic.Op.sub q9 q34 (2 * (q40 + q25))
   let q42 := NF.rd q39
   let q43 := Tropic.Op.sub q9 q40 q42
   let q44 := HB.b (Slot.I s)
   let q45 := HB.a (Slot.I s)
   let q46 := q36 - Scale.R.val (Scale.res q5 q36)
   let q47 : (Tropic.Basis q9) := { base := 45, env := Tropic.fork q9 23 (Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q11) (Tropic.fork q9 1 (fun h => Slot.nu s) fun h => q20)) (Tropic.fork q9 3
                                      (fun h => q15) (Tropic.fork q9 4 (fun h => q14) fun h => q21))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Op.inv q9 q22) (Tropic.fork q9 7 (fun h => q23) fun h => Tropic.Step.cost q9 q24))
                                      (Tropic.fork q9 9 (fun h => q24) (Tropic.fork q9 10 (fun h => q25) fun h => q26)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h => q27) (Tropic.fork q9 13 (fun h => Slot.t s)
                                      fun h => q28)) (Tropic.fork q9 15 (fun h => q29) (Tropic.fork q9 16 (fun h => q30) fun h => q6))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q31) (Tropic.fork q9 19 (fun h =>
                                      Tropic.Step.cost q9 q31) fun h => q32)) (Tropic.fork q9 21 (fun h => Tropic.Step.cost q9 q32) (Tropic.fork q9 22 (fun h => q18) fun h => q17))))) (Tropic.fork q9 35 (Tropic.fork q9 29 (Tropic.fork q9 26
     (Tropic.fork q9 24 (fun h => q33) (Tropic.fork q9 25 (fun h => Slot.t s * Slot.nu s) fun h => q35)) (Tropic.fork q9 27 (fun h => q36) (Tropic.fork q9 28 (fun h => 1 / 2) fun h => q38))) (Tropic.fork q9 32 (Tropic.fork q9 30 (fun h =>
     Tropic.Op.sub q9 (1 / 2) q25) (Tropic.fork q9 31 (fun h => Tropic.Op.sub q9 (Slot.t s) q24) fun h => Tropic.Op.sub q9 q30 q24)) (Tropic.fork q9 33 (fun h => Tropic.Op.sub q9 q15 q28) (Tropic.fork q9 34 (fun h => q41) fun h => q40))))
     (Tropic.fork q9 41 (Tropic.fork q9 38 (Tropic.fork q9 36 (fun h => q40 + q25) (Tropic.fork q9 37 (fun h => 2 * (q40 + q25)) fun h => q34)) (Tropic.fork q9 39 (fun h => q43) (Tropic.fork q9 40 (fun h => q42) fun h => Tropic.Op.sub q9
     (Slot.mu s / Slot.b s) (Slot.nu s)))) (Tropic.fork q9 44 (Tropic.fork q9 42 (fun h => Slot.mu s / Slot.b s) (Tropic.fork q9 43 (fun h => Tropic.Op.sub q9 q44 q45) fun h => q45)) (Tropic.fork q9 46 (Tropic.fork q9 45 (fun h => q44)
     fun h => Tropic.Op.sub q9 q33 (Scale.R.val (Scale.res q5 q36))) (Tropic.fork q9 47 (fun h => Scale.R.val (Scale.res q5 q36)) fun h => q46))))) }
   have q48 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q47 17 q6 45 rfl rfl) _ _ (Tropic.spot_intro q9 q47 23 q17 45 rfl rfl) _ _ (Tropic.spot_intro q9 q47 24 q33 45 rfl rfl) (@Eq.refl (Hy ℝ) q33)
   have q49 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q47 22 q18 45 rfl rfl) _ _ (Tropic.spot_intro q9 q47 23 q17 45 rfl rfl) _ _ (Tropic.spot_intro q9 q47 4 q14 45 rfl rfl) (Tropic.Op.subRow q9 q14 q17)
   have q50 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q48) _ q49
   have q55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q47 _ _ (@Tropic.spot_intro q9 q47 46 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q9 q47 47 _ 45 rfl rfl) q33 _ (Tropic.spot_intro q9 q47 24 q33 45 rfl rfl)
     (@Tropic.Op.subRow q9 q33 _)) _ (@Tropic.Lin.rzNeg q9 q47 _ (@Tropic.Lin.radd q9 q47 q46 _ (Tropic.spot_intro q9 q47 48 q46 45 rfl rfl) _ _ (@Tropic.spot_intro q9 q47 47 _ 45 rfl rfl) q36 _ (Tropic.spot_intro q9 q47 27 q36 45 rfl rfl)
     (@Tropic.Op.subRow q9 q36 _)))
   have q56 := Tropic.spot_intro q9 q47 46 (Tropic.Op.sub q9 q33 (Scale.R.val (Scale.res q5 q36))) 45 rfl rfl
   have q57 := @Iff.mp (Scale.R.val (Plates.cost z.toPlates s p m + Scale.res q5 q14) ≤ Scale.R.val (Scale.res q5 q36)) (Tropic.Good q9 true true (Tropic.Op.sub q9 q33 (Scale.R.val (Scale.res q5 q36)))) (@Tropic.Op.leSub q9 q33 _)
     (@Iff.mp _ _ (@RTrop.le q5 _ _) u)
   have q58 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q33 _ q55) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 46))) (Tropic.Lin.ofGood _ _ _ q33 _ _ _ q56 q57)
   have q60 := Tropic.spot_intro q9 q47 1 (Slot.nu s) 45 rfl rfl
   have q62 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v q4.h) q13 q15) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q4))
   have q63 := Tropic.Step.cmp_link q9 (Scale.v q4.sharp) q13 q15 (@And.right _ _ (@Settings.on_sharp q4)) (Tropic.Step.cmp_z _ _ _ _ q62)
   let q64 := Scale.v q4.u
   let q65 := Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q32 q24) q31) q64
   have q66 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q9 q65)
   have q67 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q66)
   have q68 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q47 8 _ 45 rfl rfl) q67
   have q69 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q47 _ _ (@Tropic.Mag.negUnit q9 q47 _ (@Tropic.Mag.ofOne q9 q47 _ (Tropic.spot_intro q9 q47 3 q15 45 rfl rfl)))) _ (Tropic.Mag.times _ _ _ _ q68 3)
   have q70 := @Iff.mp _ (¬Tropic.Cmp q9 q64 q24 q15) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
   have q71 := Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q9 q47 9 q24 45 rfl rfl) _ _ (@Tropic.spot_intro q9 q47 8 _ 45 rfl rfl) (Tropic.Step.cost_lb q9 q24) (Tropic.Step.cmp_z _ _ _ _ q70) (Tropic.Mag.twoMark q9 q65)
   have q72 := Tropic.spot_intro q9 q47 13 (Slot.t s) 45 rfl rfl
   have q73 := Tropic.spot_intro q9 q47 25 (Slot.t s * Slot.nu s) 45 rfl rfl
   let q82 := Tropic.Step.zero q9
   have q84 := fun (q81 : Tropic.Good q9 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q9 true true (Slot.t s)) (Tropic.Op.ltNot q9 q82 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q9 (Slot.t s) true q81)
   have q87 := fun (q85 : Tropic.Good q9 false false q28) => @Iff.mp (0 < q28) (¬Tropic.Good q9 true true q28) (Tropic.Op.ltNot q9 q82 q28) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q9 q28 true q85)
   have q88 := Tropic.Step.prod_nz q9 (Slot.t s) q28 q29 rfl q84 q87
   have q89 := Tropic.Mag.ofMul _ _ _ _ q72 _ _ (Tropic.spot_intro q9 q47 14 q28 45 rfl rfl) _ _ (Tropic.spot_intro q9 q47 15 q29 45 rfl rfl) rfl q88
   have q93 := fun (q91 : Tropic.Good q9 false false q30) => @Iff.mp (0 < q45) (¬Tropic.Good q9 true true q45) (Tropic.Op.ltNot q9 q82 q45) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q9 q45 q30 rfl _ _)
     (@Tropic.Step.of_zero q9 q30 _ q91))
   have q94 := Tropic.Step.prod_nz q9 q29 q30 q11 (Tropic.Op.divRow q9 q29 q45) q88 q93
   have q95 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q47 15 q29 45 rfl rfl) _ _ (Tropic.spot_intro q9 q47 16 q30 45 rfl rfl) _ _ (Tropic.spot_intro q9 q47 0 q11 45 rfl rfl) (Tropic.Op.divRow q9 q29 q45) q94
   have q97 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q9 q47 _ _ (@Tropic.spot_intro q9 q47 37 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q9 q47 36 _ 45 rfl rfl) 1 2 (@Tropic.Op.scaleMul q9 _ _ _ 1 2 rfl (@Tropic.Op.castRow q9 2)))
   have q98 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q9 q47 _ (@Tropic.Lin.radd q9 q47 q40 _ (@Tropic.spot_intro q9 q47 35 q40 45 rfl rfl) q25 _ (@Tropic.spot_intro q9 q47 10 q25 45 rfl rfl) _ _
     (@Tropic.spot_intro q9 q47 36 _ 45 rfl rfl) rfl) 2) _ q97
   have q99 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q47 q41 _ (@Tropic.spot_intro q9 q47 34 q41 45 rfl rfl) _ _ (@Tropic.spot_intro q9 q47 37 _ 45 rfl rfl) q34 _ (@Tropic.spot_intro q9 q47 38 q34 45 rfl rfl)
     (@Tropic.Op.subRow q9 q34 _)) _ (@Tropic.Lin.rzTimes q9 q47 _ (@Tropic.Lin.radd q9 q47 q43 _ (Tropic.spot_intro q9 q47 39 q43 45 rfl rfl) q42 _ (Tropic.spot_intro q9 q47 40 q42 45 rfl rfl) q40 _
     (@Tropic.spot_intro q9 q47 35 q40 45 rfl rfl) (@Tropic.Op.subRow q9 q40 q42)) 2)
   have q100 := Tropic.Lin.ofZero _ _ true q43 _ (Tropic.Lin.rzPlus _ _ _ q98 _ q99)
   have q103 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q9 q15 2) (Tropic.Op.oneRow q9)
   have q104 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q47 28 (1 / 2) 45 rfl rfl) _ _ (Tropic.spot_intro q9 q47 29 q38 45 rfl rfl) _ _ q103
   have q105 := Tropic.Lin.rzPlus _ _ _ q104 _ (@Tropic.Lin.radd q9 q47 _ _ (@Tropic.spot_intro q9 q47 30 _ 45 rfl rfl) q25 _ (Tropic.spot_intro q9 q47 10 q25 45 rfl rfl) _ _ (Tropic.spot_intro q9 q47 28 (1 / 2) 45 rfl rfl)
     (@Tropic.Op.subRow q9 _ q25))
   have q107 := Tropic.spot_intro q9 q47 30 (Tropic.Op.sub q9 (1 / 2) q25) 45 rfl rfl
   have q108 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (1 / 2) q25)) (Tropic.Op.leSub q9 (1 / 2) q25) (And.left (HPrime.log_bounds p))
   have q111 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q9 2)
   have q113 := fun (q102 : ¬Tropic.Promo q9 true q38 q25) => have q106 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q47 10 q25 45 rfl rfl) q102 :); have q109 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 10))) q106 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 30))) (Tropic.Lin.ofGood _ _ _ q38 _ _ _ q107 q108) :); have q110 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q38 _ q105) _ q109 :);
     (Tropic.Lin.finish q9 q47 true q38 true (Tropic.Pack.spot (Nat.pow 45 29)) (Tropic.spot_intro q9 q47 29 q38 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 28)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 29)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 30)) (Tropic.Pack.spot (Nat.pow 45 10))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 45 28))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 30))))) q110 0 (@Tropic.checked q9 q47 _ 45 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q111) :)
   have q114 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q113)
   have q117 := fun (q115 : Tropic.Good q9 false false q38) => Tropic.Op.scalePos _ _ _ _ q111 (Tropic.Step.of_zero _ _ true q115)
   have q118 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q47 10 q25 45 rfl rfl) _ _ (Tropic.spot_intro q9 q47 3 q15 45 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q4 p) hp) (Tropic.Step.cmp_link _ q10 _ _ q114 q117)
     (@Tropic.Mag.rightMark q9 q65 _ q64 (Tropic.Mag.rootMark q9 q65))
   have q119 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q71 3) _ q118
   have q131 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q9 q47 _ (@Tropic.Lin.radd q9 q47 q40 _ (@Tropic.spot_intro q9 q47 35 q40 45 rfl rfl) q25 _ (Tropic.spot_intro q9 q47 10 q25 45 rfl rfl) _ _
     (@Tropic.spot_intro q9 q47 36 _ 45 rfl rfl) rfl)) 2
   have q132 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q47 _ (@Tropic.Lin.radd q9 q47 q34 _ (@Tropic.spot_intro q9 q47 38 q34 45 rfl rfl) q25 _ (Tropic.spot_intro q9 q47 10 q25 45 rfl rfl) q35 _
     (Tropic.spot_intro q9 q47 26 q35 45 rfl rfl) rfl)) _ q131
   have q133 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q9 q47 _ (@Tropic.Lin.radd q9 q47 q43 _ (Tropic.spot_intro q9 q47 39 q43 45 rfl rfl) q42 _ (Tropic.spot_intro q9 q47 40 q42 45 rfl rfl) q40 _
     (@Tropic.spot_intro q9 q47 35 q40 45 rfl rfl) (@Tropic.Op.subRow q9 q40 q42))) 2
   have q134 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q47 _ (@Tropic.Lin.radd q9 q47 q41 _ (@Tropic.spot_intro q9 q47 34 q41 45 rfl rfl) _ _ (@Tropic.spot_intro q9 q47 37 _ 45 rfl rfl) q34 _
     (@Tropic.spot_intro q9 q47 38 q34 45 rfl rfl) (@Tropic.Op.subRow q9 q34 _))) _ q133
   have q135 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q9 q47 _ _ (@Tropic.spot_intro q9 q47 37 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q9 q47 36 _ 45 rfl rfl) 1 2 (@Tropic.Op.scaleMul q9 _ _ _ 1 2 rfl (Tropic.Op.castRow q9 2))) _ q134
   have q136 := Tropic.Lin.ofZero _ _ false q35 _ (Tropic.Lin.rzPlus _ _ _ q132 _ q135)
   have q138 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q47 3 q15 45 rfl rfl)
   have q139 := Tropic.Mag.ofUnit _ _ q65 _ (Tropic.Mag.negUnit _ _ _ q138)
   have q140 := Tropic.Mag.plus _ _ _ _ q139 _ (@Tropic.Mag.plus q9 q47 q65 _ (Tropic.Mag.times _ _ _ _ q68 3) _ (Tropic.Mag.times _ _ _ _ q71 3))
   have q150 := Tropic.spot_intro q9 q47 31 (Tropic.Op.sub q9 (Slot.t s) q24) 45 rfl rfl
   have q151 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (Slot.t s) q24)) (Tropic.Op.leSub q9 (Slot.t s) q24) (@And.right _ _ (@And.right _ _ hs))
   have q152 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q150 q151
   have q156 := fun (q148 : ¬Tropic.Promo q9 true (Slot.t s) q24) => have q149 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q47 9 q24 45 rfl rfl) q148 :); have q153 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 9))) q149 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 31))) q152 :); have q154 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q47 _ _ _ (@Tropic.Lin.radd q9 q47 _ _
     (@Tropic.spot_intro q9 q47 31 _ 45 rfl rfl) q24 _ (Tropic.spot_intro q9 q47 9 q24 45 rfl rfl) _ _ q72 (@Tropic.Op.subRow q9 _ q24))) _ q153 :);
     (Tropic.Lin.finish q9 q47 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 45 13)) q72 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 31)) (Tropic.Pack.spot (Nat.pow 45 9))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 45 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 31))))) q154 0 (@Tropic.checked q9 q47 _ 45 rfl rfl) (@Iff.mp _ _
     (Tropic.Op.ltNot q9 q82 (Slot.t s)) (Slot.t_pos s)) :)
   have q157 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q156)
   have q158 := Tropic.Mag.weak _ _ _ q10 _ _ q72 _ _ (Tropic.spot_intro q9 q47 9 q24 45 rfl rfl) q157 q84 (Tropic.Mag.twoMark q9 q65)
   have q161 := Tropic.spot_intro q9 q47 32 (Tropic.Op.sub q9 q30 q24) 45 rfl rfl
   have q162 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 q30 q24)) (Tropic.Op.leSub q9 q30 q24) (@And.left _ _ (@And.right _ _ hs))
   have q167 := fun (q165 : Tropic.Good q9 true true q30) => @Iff.mp (0 < q45) (¬Tropic.Good q9 true true q45) (Tropic.Op.ltNot q9 q82 q45) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q9 q45 q30 rfl _ _) q165)
   have q169 := fun (q159 : ¬Tropic.Cmp q9 q10 q30 q24) => have q160 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q47 9 q24 45 rfl rfl) q159 :); have q163 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 9))) q160 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 32))) (Tropic.Lin.ofGood _ _ _ q30 _ _ _ q161 q162) :); have q164 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q47 _ q30 _ (@Tropic.Lin.radd q9 q47 _ _
     (@Tropic.spot_intro q9 q47 32 _ 45 rfl rfl) q24 _ (Tropic.spot_intro q9 q47 9 q24 45 rfl rfl) q30 _ (Tropic.spot_intro q9 q47 16 q30 45 rfl rfl) (@Tropic.Op.subRow q9 q30 q24))) _ q163 :);
     (Tropic.Lin.finish q9 q47 true q30 true (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.spot_intro q9 q47 16 q30 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 32)) (Tropic.Pack.spot
        (Nat.pow 45 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 32))))) q164 0
        (@Tropic.checked q9 q47 _ 45 rfl rfl) q167 :)
   have q170 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q47 16 q30 45 rfl rfl) _ _ (Tropic.spot_intro q9 q47 9 q24 45 rfl rfl) (Classical.byContradiction q169) q93 (Tropic.Mag.twoMark q9 q65)
   have q171 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q158 2) _ q170
   have q173 := Tropic.Lin.ofZero _ _ true q28 _ (@Tropic.Lin.rzNeg q9 q47 _ (@Tropic.Lin.radd q9 q47 _ _ (@Tropic.spot_intro q9 q47 33 _ 45 rfl rfl) q28 _ (Tropic.spot_intro q9 q47 14 q28 45 rfl rfl) q15 _
     (Tropic.spot_intro q9 q47 3 q15 45 rfl rfl) (@Tropic.Op.subRow q9 q15 q28)))
   have q177 := fun (q175 : ¬Tropic.Good q9 true false (Tropic.Op.sub q9 q15 q28)) => @Iff.mp (q28 < 1) _ (Tropic.Op.ltNot q9 q28 q15) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q9 q15 q28) (@Tropic.Step.sign_cover q9 _ q175))
   have q178 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ (@Tropic.spot_intro q9 q47 33 _ 45 rfl rfl) (Classical.byContradiction q177)
   have q181 := fun (q172 : ¬Tropic.Cmp q9 q10 q28 q15) => have q174 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q47 3 q15 45 rfl rfl) q172 :); have q179 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 3))) q174 (Tropic.Pack.spot (Nat.pow 45 33)) q178 :); (Tropic.Lin.finish q9 q47 true q28 true (Tropic.Pack.spot (Nat.pow 45 14)) (Tropic.spot_intro q9 q47 14 q28 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 33)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3)))))
                                                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.spot (Nat.pow 45 33)))) (Tropic.Lin.plus _ _ _ _ _ q173 _ q179) 0
                                                                          (@Tropic.checked q9 q47 _ 45 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q9 q82 q28) (HB.ell_pos (Slot.I s))) :)
   have q182 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q47 14 q28 45 rfl rfl) _ _ (Tropic.spot_intro q9 q47 3 q15 45 rfl rfl) (Classical.byContradiction q181) q87 (Tropic.Mag.twoMark q9 q65)
   have q187 := @Iff.mp _ (¬Tropic.Cmp q9 q24 q31 q15) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
   have q188 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q47 19 _ 45 rfl rfl) (@Tropic.Mag.rightMark q9 q65 _ q31 q66)
   have q189 := @Iff.mp _ (¬Tropic.Cmp q9 q64 q31 q15) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
   have q190 := Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q9 q47 18 q31 45 rfl rfl) _ _ (@Tropic.spot_intro q9 q47 19 _ 45 rfl rfl) (Tropic.Step.cost_lb q9 q31) (Tropic.Step.cmp_z _ _ _ _ q189) (Tropic.Mag.twoMark q9 q65)
   have q191 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q65 _ q138) _ (Tropic.Mag.plus _ _ _ _ q188 _ q190)
   have q192 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q47 3 q15 45 rfl rfl) _ _ (Tropic.spot_intro q9 q47 18 q31 45 rfl rfl) q187 q63 _ q191 (@Tropic.checked q9 q47 _ 45 rfl rfl)
   have q193 := @Iff.mp _ (¬Tropic.Cmp q9 q31 q32 q15) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
   have q194 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q65 _ q138) _ (@Tropic.Mag.plus q9 q47 q65 _ (@Tropic.Mag.marked q9 q47 q65 q32 _ (@Tropic.spot_intro q9 q47 21 _ 45 rfl rfl) (@Tropic.Mag.leftMark q9 q65 q32 q24
     (Tropic.Mag.leftMark _ _ _ _ q66))) _ (@Tropic.Mag.weak q9 q47 q65 q10 q32 _ (Tropic.spot_intro q9 q47 20 q32 45 rfl rfl) _ _ (@Tropic.spot_intro q9 q47 21 _ 45 rfl rfl) (@Tropic.Step.cost_lb q9 q32)
     (@Tropic.Step.cmp_z q9 q31 q32 q15 q193) (Tropic.Mag.twoMark q9 q65)))
   have q195 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q47 3 q15 45 rfl rfl) _ _ (Tropic.spot_intro q9 q47 20 q32 45 rfl rfl) q193 q63 _ q194 (@Tropic.checked q9 q47 _ 45 rfl rfl)
   have q197 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q47 3 q15 45 rfl rfl) _ _ (Tropic.spot_intro q9 q47 20 q32 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))) q63 _ q194
     (@Tropic.checked q9 q47 _ 45 rfl rfl)
   have q214 := Tropic.Lin.ofGood _ _ true q41 false _ _ (Tropic.spot_intro q9 q47 38 q34 45 rfl rfl) (@And.left _ _ (@Params.coal_bounds q2 p))
   have q217 := @Iff.mp _ (Tropic.Good q9 true true q43) (Tropic.Op.leSub q9 q40 q42) (Params.diff_le q2 p)
   have q218 := Tropic.Lin.ofGood _ _ _ q41 _ _ _ (Tropic.spot_intro q9 q47 39 q43 45 rfl rfl) q217
   have q219 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 39))) q218 2
   have q262 := Tropic.Lin.ofGood _ _ true q43 false _ _ (Tropic.spot_intro q9 q47 38 q34 45 rfl rfl) (@And.left _ _ (@Params.coal_bounds q2 p))
   have q263 := @Iff.mp _ (Tropic.Good q9 true true q41) (@Tropic.Op.leSub q9 q34 _) (@And.right _ _ (@Params.coal_bounds q2 p))
   have q264 := Tropic.Lin.ofGood _ _ _ q43 _ _ _ (Tropic.spot_intro q9 q47 34 q41 45 rfl rfl) q263
   have q286 := Tropic.Lin.ofZero _ _ false (Slot.nu s) _ (@Tropic.Lin.rzNeg q9 q47 _ (@Tropic.Lin.radd q9 q47 q20 _ (Tropic.spot_intro q9 q47 2 q20 45 rfl rfl) q11 _ (Tropic.spot_intro q9 q47 0 q11 45 rfl rfl) _ _ q60
     (@Tropic.Op.subRow q9 _ q11)))
   have q294 := Tropic.Lin.ofZero _ _ true q20 _ (@Tropic.Lin.rzPlus q9 q47 _ (@Tropic.Lin.radd q9 q47 _ _ (@Tropic.spot_intro q9 q47 41 _ 45 rfl rfl) _ _ q60 _ _ (@Tropic.spot_intro q9 q47 42 _ 45 rfl rfl) (@Tropic.Op.subRow q9 _ _)) _
     (@Tropic.Lin.radd q9 q47 q20 _ (Tropic.spot_intro q9 q47 2 q20 45 rfl rfl) q11 _ (Tropic.spot_intro q9 q47 0 q11 45 rfl rfl) _ _ q60 (@Tropic.Op.subRow q9 _ q11)))
   have q295 := Tropic.spot_intro q9 q47 42 (Slot.mu s / Slot.b s) 45 rfl rfl
   have q299 := fun (q297 : ¬Tropic.Good q9 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q9 true true (Slot.t s)) (Tropic.Op.ltNot q9 q82 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q297)
   have q302 := fun (q300 : ¬Tropic.Good q9 true false q28) => @Iff.mp (0 < q28) (¬Tropic.Good q9 true true q28) (Tropic.Op.ltNot q9 q82 q28) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ q300)
   have q303 := Tropic.Step.prod_sign q9 (Slot.t s) q28 q29 rfl false false (Classical.byContradiction q299) (Classical.byContradiction q302)
   let q304 := Tropic.Op.inv q9 q44
   have q306 := Tropic.Lin.ofZero _ _ true q44 _ (@Tropic.Lin.rzNeg q9 q47 _ (@Tropic.Lin.radd q9 q47 _ _ (@Tropic.spot_intro q9 q47 43 _ 45 rfl rfl) q45 _ (@Tropic.spot_intro q9 q47 44 q45 45 rfl rfl) q44 _
     (Tropic.spot_intro q9 q47 45 q44 45 rfl rfl) (@Tropic.Op.subRow q9 q44 q45)))
   have q309 := fun (q307 : ¬Tropic.Good q9 true false q30) => @Iff.mp (0 < q45) (¬Tropic.Good q9 true true q45) (Tropic.Op.ltNot q9 q82 q45) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q9 q45 q30 rfl _ _)
     (@Tropic.Step.sign_cover q9 q30 q307))
   have q310 := Iff.mp (Tropic.Step.inv_good q9 q45 q30 rfl true false) (Classical.byContradiction q309)
   have q311 := Tropic.Lin.ofGood _ _ _ q44 _ _ _ (Tropic.spot_intro q9 q47 44 q45 45 rfl rfl) q310
   have q312 := Tropic.spot_intro q9 q47 43 (Tropic.Op.sub q9 q44 q45) 45 rfl rfl
   have q315 := fun (q313 : ¬Tropic.Good q9 true false (Tropic.Op.sub q9 q44 q45)) => Iff.mp (Tropic.Op.ltNot q9 q45 q44) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q9 q44 q45) (@Tropic.Step.sign_cover q9 _ q313))
   have q316 := Tropic.Lin.ofGood _ _ _ q44 _ _ _ q312 (Classical.byContradiction q315)
   have q317 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 44)) q311 (Tropic.Pack.spot (Nat.pow 45 43)) q316
   have q319 := fun (q305 : ¬Tropic.Good q9 true false q44) => Tropic.Lin.finish q9 q47 true q44 false (Tropic.Pack.spot (Nat.pow 45 45)) (Tropic.spot_intro q9 q47 45 q44 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 43)) (Tropic.Pack.spot (Nat.pow 45 44))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 45))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 44)) (Tropic.Pack.spot (Nat.pow 45 43))))
     (Tropic.Lin.plus _ _ _ _ _ q306 _ q317) 0 (@Tropic.checked q9 q47 _ 45 rfl rfl) q305
   have q320 := Iff.mpr (Tropic.Step.inv_good q9 q44 q304 rfl true false) (Classical.byContradiction q319)
   have q321 := Tropic.Step.prod_sign q9 q29 q304 (Slot.mu s / Slot.b s) (Tropic.Op.divRow q9 q29 q44) false false q303 q320
   have q322 := fun (q296 : Tropic.Promo q9 false q20 (Slot.mu s / Slot.b s)) => Tropic.Step.promo_sign _ _ _ _ q296 q321
   have q323 := Tropic.Lin.plus _ _ _ _ _ q294 (Tropic.Pack.spot (Nat.pow 45 42)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q295 q322)
   have q324 := Tropic.spot_intro q9 q47 41 (Tropic.Op.sub q9 (Slot.mu s / Slot.b s) (Slot.nu s)) 45 rfl rfl
   have q325 := Tropic.Op.leSub q9 (Slot.mu s / Slot.b s) (Slot.nu s)
   have q326 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (Slot.mu s / Slot.b s) (Slot.nu s))) q325 (And.left (Slot.nu_bounds s))
   have q343 := @Iff.mp _ (Tropic.Good q9 true false q33) (@RTrop.le q5 _ _) l
   have q355 := @Scale.R.mod q5 (Plates.cost z.toPlates s p m + Scale.res q5 q14)
   have q471 := Tropic.checked q9 q47 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 2)) (Tropic.Pack.spot (Nat.pow 45 0))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0)) (Tropic.Pack.spot (Nat.pow 45 2)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 1)) 1))) 45 rfl rfl
   have q482 := Tropic.checked q9 q47 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 41)) (Tropic.Pack.spot (Nat.pow 45 1))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 42)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 2)) (Tropic.Pack.spot (Nat.pow 45 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 1))))) (Tropic.Pack.spot (Nat.pow 45 42)))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 2)) 1))) 45 rfl rfl
   have q501 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v q4.sharp) q22 (hnatCast q4.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q4))
   have q503 := fun (q500 : Tropic.Good q9 false false (Tropic.Op.inv q9 q22)) => have q502 := (Iff.mp (@Tropic.Step.inv_good q9 q22 _ rfl _ _) q500 :); (Tropic.Step.cmp_z _ _ _ _ q501 q502 :)
   let q569 := Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q13 q32) q24) q31) q64
   have q571 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q9 q569 _ q31 (@Tropic.Mag.leftMark q9 q569 _ q64 (@Tropic.Mag.rootMark q9 q569)))
   have q574 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q9 q569 _ q31 (@Tropic.Mag.leftMark q9 q569 _ q64 (@Tropic.Mag.rootMark q9 q569)))
   have q575 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q47 8 _ 45 rfl rfl) q574
   have q576 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q575 2) _ (@Tropic.Mag.times q9 q47 q569 _ (@Tropic.Mag.weak q9 q47 q569 q10 q24 _ (Tropic.spot_intro q9 q47 9 q24 45 rfl rfl) _ _ (@Tropic.spot_intro q9 q47 8 _ 45 rfl rfl)
     (Tropic.Step.cost_lb q9 q24) (Tropic.Step.cmp_z _ _ _ _ q70) (@Tropic.Mag.twoMark q9 q569)) 2)
   have q577 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q47 10 q25 45 rfl rfl) _ _ (Tropic.spot_intro q9 q47 3 q15 45 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q4 p) hp) (Tropic.Step.cmp_link _ q10 _ _ q114 q117)
     (@Tropic.Mag.rightMark q9 q569 _ q64 (@Tropic.Mag.rootMark q9 q569))
   have q594 := Tropic.Mag.weak _ _ _ q10 _ _ q72 _ _ (Tropic.spot_intro q9 q47 9 q24 45 rfl rfl) q157 q84 (Tropic.Mag.twoMark q9 q569)
   have q599 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q47 19 _ 45 rfl rfl) (@Tropic.Mag.rightMark q9 q569 _ q31 (@Tropic.Mag.leftMark q9 q569 _ q64 (@Tropic.Mag.rootMark q9 q569)))
   have q600 := Tropic.Mag.plus _ _ _ _ q599 _ (@Tropic.Mag.weak q9 q47 q569 q10 q31 _ (Tropic.spot_intro q9 q47 18 q31 45 rfl rfl) _ _ (@Tropic.spot_intro q9 q47 19 _ 45 rfl rfl) (Tropic.Step.cost_lb q9 q31)
     (Tropic.Step.cmp_z _ _ _ _ q189) (Tropic.Mag.twoMark q9 q569))
   have q601 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q569 _ q138) _ q600
   have q602 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q47 3 q15 45 rfl rfl) _ _ (Tropic.spot_intro q9 q47 18 q31 45 rfl rfl) q187 q63 _ q601 (@Tropic.checked q9 q47 _ 45 rfl rfl)
   have q603 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q569 _ q138) _ (@Tropic.Mag.plus q9 q47 q569 _ (@Tropic.Mag.marked q9 q47 q569 q32 _ (@Tropic.spot_intro q9 q47 21 _ 45 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q571)) _
     (@Tropic.Mag.weak q9 q47 q569 q10 q32 _ (Tropic.spot_intro q9 q47 20 q32 45 rfl rfl) _ _ (@Tropic.spot_intro q9 q47 21 _ 45 rfl rfl) (@Tropic.Step.cost_lb q9 q32) (@Tropic.Step.cmp_z q9 q31 q32 q15 q193) (Tropic.Mag.twoMark q9 q569)))
   have q604 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q47 3 q15 45 rfl rfl) _ _ (Tropic.spot_intro q9 q47 20 q32 45 rfl rfl) q193 q63 _ q603 (@Tropic.checked q9 q47 _ 45 rfl rfl)
   have q606 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q47 3 q15 45 rfl rfl) _ _ (Tropic.spot_intro q9 q47 20 q32 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))) q63 _ q603
     (@Tropic.checked q9 q47 _ 45 rfl rfl)
   have q628 := fun (q1 : ¬Scale.Mod q3 q6) => have q349 := (Tropic.Mag.strong _ _ q13 _ _ _ (Tropic.spot_intro q9 q47 3 q15 45 rfl rfl) _ _ (Tropic.spot_intro q9 q47 17 q6 45 rfl rfl) q1 q63 :); have q491 := (fun
     (q51 : Tropic.Cmp q9 q10 q6 q33) => have q75 := (Tropic.Step.cmp_link _ _ _ _ q51 (Tropic.Step.cmp_z q9 q32 q6 q15 q1) :); have q123 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q47 17 q6 45 rfl rfl) _ _
     (Tropic.spot_intro q9 q47 24 q33 45 rfl rfl) q51 (Tropic.Step.cmp_z q9 q32 q6 q15 q1) (Tropic.Mag.twoMark q9 q65) :); have q338 := (fun (q59 : Tropic.Promo q9 true q33 q36) => have q78 := (fun (q74 : Tropic.Good q9 false false
     (Slot.t s * Slot.nu s)) => have q76 := (Tropic.Step.prod_left q9 (Slot.t s * Slot.nu s) q35 q36 rfl q74 :); (Tropic.Step.cmp_link _ q10 _ _ (Tropic.Step.promo_cmp _ _ _ _ q59) q75 q76 :) :);
     have q79 := (Tropic.Mag.ofMul _ _ _ _ q72 _ _ q60 _ _ q73 rfl q78 :); have q80 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q71 3) _ (Tropic.Mag.ofUnit _ _ q65 _ q79) :); have q90 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q9 q47 q65 _ (@Tropic.Mag.ofMul q9 q47 _ _ q73 q35 _ (@Tropic.spot_intro q9 q47 26 q35 45 rfl rfl) q36 _ (Tropic.spot_intro q9 q47 27 q36 45 rfl rfl) rfl (@Tropic.Step.cmp_link q9 q10 q33 q36
     (Tropic.Step.promo_cmp _ _ _ _ q59) q75))) _ (Tropic.Mag.ofUnit _ _ q65 _ q89) :); have q120 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q65 _ q79) _ (@Tropic.Mag.ofUnit q9 q47 q65 _ (@Tropic.Mag.ofMul q9 q47 _ _ q73 q35 _
     (@Tropic.spot_intro q9 q47 26 q35 45 rfl rfl) q36 _ (Tropic.spot_intro q9 q47 27 q36 45 rfl rfl) rfl (@Tropic.Step.cmp_link q9 q10 q33 q36 (Tropic.Step.promo_cmp _ _ _ _ q59) q75))) :); have q121 := (Tropic.Mag.plus _ _ _ _ q120 _
     (@Tropic.Mag.plus q9 q47 q65 _ (Tropic.Mag.ofUnit _ _ q65 _ q89) _ (Tropic.Mag.ofUnit _ _ q65 _ q95)) :); have q122 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q69 _ q119) _ q121 :); have q128 := (fun
     (q124 : Tropic.Good q9 false false (Slot.nu s)) => have q125 := (Tropic.Step.prod_right q9 (Slot.t s) (Slot.nu s) (Slot.t s * Slot.nu s) rfl q124 :); have q126 := (Tropic.Step.prod_left q9 (Slot.t s * Slot.nu s) q35 q36 rfl q125 :);
     (Tropic.Step.cmp_link _ q10 _ _ (Tropic.Step.promo_cmp _ _ _ _ q59) q75 q126 :) :); have q141 := (Tropic.Mag.plus _ _ _ _ q140 _ (@Tropic.Mag.plus q9 q47 q65 _ (@Tropic.Mag.plus q9 q47 q65 _ q118 _
     (Tropic.Mag.ofUnit _ _ q65 _ q79)) _ q90) :); have q145 := (fun (q142 : Tropic.Good q9 false false q35) => have q143 := (Tropic.Step.prod_right q9 (Slot.t s * Slot.nu s) q35 q36 rfl q142 :); (Tropic.Step.cmp_link _ q10 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q59) q75 q143 :) :); have q183 := (Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q9 q47 24 q33 45 rfl rfl) _ _ (Tropic.spot_intro q9 q47 27 q36 45 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q59) q75
     (Tropic.Mag.twoMark q9 q65) :); have q184 := (Tropic.Mag.plus _ _ _ _ q171 _ (Tropic.Mag.plus _ _ _ _ q182 _ q183) :); have q284 := (fun (q61 : Tropic.Cmp q9 q10 (Slot.nu s) q11) => have q129 := (Tropic.Mag.weak _ _ _ _ _ _ q60 _ _
     (Tropic.spot_intro q9 q47 0 q11 45 rfl rfl) q61 q128 (Tropic.Mag.twoMark q9 q65) :); have q199 := (fun (q137 : Tropic.Cmp q9 q10 q35 q25) => have q146 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q47 26 q35 45 rfl rfl) _ _
     (Tropic.spot_intro q9 q47 10 q25 45 rfl rfl) q137 q145 (Tropic.Mag.twoMark q9 q65) :); have q147 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q47 q65 _ (Tropic.Mag.ofUnit _ _ q65 _ q95) _ q123) _
     (Tropic.Mag.plus _ _ _ _ q129 _ q146) :); have q185 := (Tropic.Mag.plus _ _ _ _ q141 _ (Tropic.Mag.plus _ _ _ _ q147 _ q184) :); have q186 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q47 3 q15 45 rfl rfl) _ _
     (Tropic.spot_intro q9 q47 17 q6 45 rfl rfl) q1 q63 _ q185 (@Tropic.checked q9 q47 _ 45 rfl rfl) :); have q196 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q186 q192) q195 :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q196 q197) :) :); have q200 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q47 10 q25 45 rfl rfl) q199 :); have q201 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 45 10)) q200 3 :); have q234 := (fun (q202 : Tropic.Cmp q9 q10 q35 q41) => have q210 := (fun (q204 : Tropic.Cmp q9 q10 q41 q25) => have q205 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q47 q65 _ q170 _ q182) _
     (@Tropic.Mag.plus q9 q47 q65 _ (@Tropic.Mag.weak q9 q47 q65 q10 q41 _ (Tropic.spot_intro q9 q47 34 q41 45 rfl rfl) q25 _ (Tropic.spot_intro q9 q47 10 q25 45 rfl rfl) q204 (@Tropic.Step.cmp_link q9 q10 q35 q41 q202 q145)
     (Tropic.Mag.twoMark q9 q65)) _ q183) :); have q206 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q47 q65 _ (Tropic.Mag.plus _ _ _ _ q123 _ q129) _ (@Tropic.Mag.plus q9 q47 q65 _ (@Tropic.Mag.weak q9 q47 q65 q10 q35 _
     (Tropic.spot_intro q9 q47 26 q35 45 rfl rfl) q41 _ (Tropic.spot_intro q9 q47 34 q41 45 rfl rfl) q202 q145 (Tropic.Mag.twoMark q9 q65)) _ (Tropic.Mag.times _ _ _ _ q158 2))) _ q205 :); have q207 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q9 q47 3 q15 45 rfl rfl) _ _ (Tropic.spot_intro q9 q47 17 q6 45 rfl rfl) q1 q63 _ (Tropic.Mag.plus _ _ _ _ q122 _ q206) (@Tropic.checked q9 q47 _ 45 rfl rfl) :); have q208 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q207 q192) q195 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q208 q197) :) :); have q211 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q47 10 q25 45 rfl rfl) q210 :);
     have q212 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 10))) q211 2 :); have q213 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q47 _ q41 _ (Tropic.Lin.rzPlus _ _ _ q98 _ q99)) _ q212 :);
     have q223 := (fun (q221 : Tropic.Good q9 true false q41) => have q222 := (Tropic.Step.sign_zero _ _ q221 (@Iff.mp _ _ (@Tropic.Op.leSub q9 q34 _) (@And.right _ _ (@Params.coal_bounds q2 p))) :);
     (Tropic.Step.cmp_link _ _ _ _ q202 q145 q222 :) :); have q225 := (fun (q203 : ¬Tropic.Cmp q9 q10 q41 q42) => have q215 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q47 40 q42 45 rfl rfl) q203 :);
     have q216 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 40))) q215 2 :); have q220 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 38)) q214 _ (Tropic.Lin.plus _ _ _ _ _ q216 _ q219) :);
     (Tropic.Lin.finish q9 q47 true q41 false (Tropic.Pack.spot (Nat.pow 45 34)) (Tropic.spot_intro q9 q47 34 q41 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 35)) (Tropic.Pack.spot (Nat.pow 45 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 36)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 45 37)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 36)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 34)) (Tropic.Pack.spot (Nat.pow 45 37)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 38)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 39)) (Tropic.Pack.spot (Nat.pow 45 40))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 35)))) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 10))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 38)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 40))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 39))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q213 _ q220) 0 (@Tropic.checked q9 q47 _ 45 rfl rfl) q223 :) :); have q226 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q225) (Tropic.Step.cmp_link _ _ _ _ q202 q145) :); have q227 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q47 40 q42 45 rfl rfl) _ _ (Tropic.spot_intro q9 q47 3 q15 45 rfl rfl)
     (Params.mod_rd q2) q226 (@Tropic.Mag.rightMark q9 q65 _ q64 (Tropic.Mag.rootMark q9 q65)) :); have q228 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q65 _ q95) _ q227 :); have q229 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q69 _ q80) _ (Tropic.Mag.plus _ _ _ _ q90 _ q228) :); have q230 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q47 q65 _ (Tropic.Mag.plus _ _ _ _ q123 _ q129) _ (@Tropic.Mag.plus q9 q47 q65 _
     (@Tropic.Mag.weak q9 q47 q65 q10 q35 _ (Tropic.spot_intro q9 q47 26 q35 45 rfl rfl) q41 _ (Tropic.spot_intro q9 q47 34 q41 45 rfl rfl) q202 q145 (Tropic.Mag.twoMark q9 q65)) _ (Tropic.Mag.times _ _ _ _ q158 2))) _
     (@Tropic.Mag.plus q9 q47 q65 _ (@Tropic.Mag.plus q9 q47 q65 _ q170 _ q182) _ (@Tropic.Mag.plus q9 q47 q65 _ (@Tropic.Mag.weak q9 q47 q65 q10 q41 _ (Tropic.spot_intro q9 q47 34 q41 45 rfl rfl) q42 _
     (Tropic.spot_intro q9 q47 40 q42 45 rfl rfl) (Classical.byContradiction q225) (Tropic.Step.cmp_link _ _ _ _ q202 q145) (Tropic.Mag.twoMark q9 q65)) _ q183)) :); have q231 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q9 q47 3 q15 45 rfl rfl) _ _ (Tropic.spot_intro q9 q47 17 q6 45 rfl rfl) q1 q63 _ (Tropic.Mag.plus _ _ _ _ q229 _ q230) (@Tropic.checked q9 q47 _ 45 rfl rfl) :); have q232 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q231 q192) q195 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q232 q197) :) :); have q235 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q47 34 q41 45 rfl rfl) q234 :);
     have q242 := (fun (q236 : Tropic.Cmp q9 q10 q35 q42) => have q237 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q47 q65 _ (@Tropic.Mag.weak q9 q47 q65 q64 q42 _ (Tropic.spot_intro q9 q47 40 q42 45 rfl rfl) q15 _
     (Tropic.spot_intro q9 q47 3 q15 45 rfl rfl) (Params.mod_rd q2) (@Tropic.Step.cmp_link q9 q10 q35 q42 q236 q145) (@Tropic.Mag.rightMark q9 q65 _ q64 (Tropic.Mag.rootMark q9 q65))) _ q123) _ (@Tropic.Mag.plus q9 q47 q65 _ q129 _
     (@Tropic.Mag.weak q9 q47 q65 q10 q35 _ (Tropic.spot_intro q9 q47 26 q35 45 rfl rfl) q42 _ (Tropic.spot_intro q9 q47 40 q42 45 rfl rfl) q236 q145 (Tropic.Mag.twoMark q9 q65))) :); have q238 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q9 q47 q65 _ q140 _ q121) _ (Tropic.Mag.plus _ _ _ _ q237 _ q184) :); have q239 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q47 3 q15 45 rfl rfl) _ _
     (Tropic.spot_intro q9 q47 17 q6 45 rfl rfl) q1 q63 _ q238 (@Tropic.checked q9 q47 _ 45 rfl rfl) :); have q240 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q239 q192) q195 :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q240 q197) :) :); have q243 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q47 40 q42 45 rfl rfl) q242 :); have q244 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 45 40)) q243 2 :); have q250 := (fun (q130 : ¬Tropic.Cmp q9 q10 q35 q43) => have q245 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q47 39 q43 45 rfl rfl) q130 :); have q246 := (Tropic.Lin.times _ _ _ _
     (Tropic.Pack.spot (Nat.pow 45 39)) q245 2 :); have q247 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 34)) q235 _ (Tropic.Lin.plus _ _ _ _ _ q244 _ q246) :); have q248 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q136 _ q201) _ q247 :); (Tropic.Lin.finish q9 q47 false q35 false (Tropic.Pack.spot (Nat.pow 45 26)) (Tropic.spot_intro q9 q47 26 q35 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 38)) (Tropic.Pack.spot (Nat.pow 45 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 26))))) (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 35)) (Tropic.Pack.spot (Nat.pow 45 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 36))))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 45 37)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 36)) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 34))
     (Tropic.Pack.spot (Nat.pow 45 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 38))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 39)) (Tropic.Pack.spot (Nat.pow 45 40)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 35))))) 2)))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 10)) 3)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 34)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 45 40)) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 39)) 2)))) q248 0 (@Tropic.checked q9 q47 _ 45 rfl rfl) q145 :) :); have q251 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q47 26 q35 45 rfl rfl) _ _
     (Tropic.spot_intro q9 q47 39 q43 45 rfl rfl) (Classical.byContradiction q250) q145 (Tropic.Mag.twoMark q9 q65) :); have q252 := (Tropic.Mag.plus _ _ _ _ q251 _ (Tropic.Mag.times _ _ _ _ q158 2) :); have q253 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q123 _ q129) _ q252 :); have q259 := (fun (q101 : Tropic.Cmp q9 q10 q43 q25) => have q254 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q47 q65 _ q170 _ q182) _ (@Tropic.Mag.plus q9 q47 q65 _
     (@Tropic.Mag.weak q9 q47 q65 q10 q43 _ (Tropic.spot_intro q9 q47 39 q43 45 rfl rfl) q25 _ (Tropic.spot_intro q9 q47 10 q25 45 rfl rfl) q101 (@Tropic.Step.cmp_link q9 q10 q35 q43 (Classical.byContradiction q250) q145)
     (Tropic.Mag.twoMark q9 q65)) _ q183) :); have q255 := (Tropic.Mag.plus _ _ _ _ q122 _ (Tropic.Mag.plus _ _ _ _ q253 _ q254) :); have q256 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q47 3 q15 45 rfl rfl) _ _
     (Tropic.spot_intro q9 q47 17 q6 45 rfl rfl) q1 q63 _ q255 (@Tropic.checked q9 q47 _ 45 rfl rfl) :); have q257 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q256 q192) q195 :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q257 q197) :) :); have q260 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q47 10 q25 45 rfl rfl) q259 :); have q261 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 10))) q260 2 :); have q272 := (fun (q270 : Tropic.Good q9 true false q43) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q250) q145 (Tropic.Step.sign_zero _ _ q270 q217) :); have q274 := (fun
     (q96 : ¬Tropic.Cmp q9 q10 q43 q42) => have q265 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q47 40 q42 45 rfl rfl) q96 :); have q266 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 40))) q265 2 :); have q267 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 34))) q264 _ q266 :); have q268 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 38)) q262 _ q267 :);
     have q269 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q100 _ q261) _ q268 :); (Tropic.Lin.finish q9 q47 true q43 false (Tropic.Pack.spot (Nat.pow 45 39)) (Tropic.spot_intro q9 q47 39 q43 45 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 35)) (Tropic.Pack.spot (Nat.pow 45 10))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 36)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 37)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 36)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 34)) (Tropic.Pack.spot (Nat.pow 45 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 38)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 39))
     (Tropic.Pack.spot (Nat.pow 45 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 35)))) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 10))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 38))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 34))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 40))) 2)))) q269 1 (@Tropic.checked q9 q47 _ 45 rfl rfl) q272 :) :);
     have q275 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q250) q145 :); have q276 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q274) q275 :); have q277 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q9 q47 40 q42 45 rfl rfl) _ _ (Tropic.spot_intro q9 q47 3 q15 45 rfl rfl) (Params.mod_rd q2) q276 (@Tropic.Mag.rightMark q9 q65 _ q64 (Tropic.Mag.rootMark q9 q65)) :); have q278 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.ofUnit _ _ q65 _ q95) _ q277 :); have q279 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q69 _ q80) _ (Tropic.Mag.plus _ _ _ _ q90 _ q278) :); have q280 := (Tropic.Mag.plus _ _ _ _ q253 _
     (@Tropic.Mag.plus q9 q47 q65 _ (@Tropic.Mag.plus q9 q47 q65 _ q170 _ q182) _ (@Tropic.Mag.plus q9 q47 q65 _ (@Tropic.Mag.weak q9 q47 q65 q10 q43 _ (Tropic.spot_intro q9 q47 39 q43 45 rfl rfl) q42 _
     (Tropic.spot_intro q9 q47 40 q42 45 rfl rfl) (Classical.byContradiction q274) q275 (Tropic.Mag.twoMark q9 q65)) _ q183)) :); have q281 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q47 3 q15 45 rfl rfl) _ _
     (Tropic.spot_intro q9 q47 17 q6 45 rfl rfl) q1 q63 _ (Tropic.Mag.plus _ _ _ _ q279 _ q280) (@Tropic.checked q9 q47 _ 45 rfl rfl) :); have q282 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q281 q192) q195 :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q282 q197) :) :); have q287 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q47 0 q11 45 rfl rfl) q284 :); have q291 := (fun (q285 : ¬Tropic.Cmp q9 q10
     (Slot.nu s) q20) => have q288 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q47 2 q20 45 rfl rfl) q285 :); have q289 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 0)) q287 (Tropic.Pack.spot
     (Nat.pow 45 2)) q288 :); (Tropic.Lin.finish q9 q47 false (Slot.nu s) false (Tropic.Pack.spot (Nat.pow 45 1)) q60 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 2))
     (Tropic.Pack.spot (Nat.pow 45 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0)) (Tropic.Pack.spot (Nat.pow 45 2)))) (Tropic.Lin.plus _ _ _ _ _ q286 _ q289) 0
     (@Tropic.checked q9 q47 _ 45 rfl rfl) q128 :) :); have q292 := (Tropic.Mag.weak _ _ _ _ _ _ q60 _ _ (Tropic.spot_intro q9 q47 2 q20 45 rfl rfl) (Classical.byContradiction q291) q128 (Tropic.Mag.rootMark q9 q10) :); have q332 := (fun
     (q329 : Tropic.Good q9 true false q20) => have q330 := (Tropic.Step.sign_zero _ _ q329 (@Iff.mp _ _ (@Tropic.Op.leSub q9 _ q11) (@And.right _ _ (Slot.nu_bounds s))) :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q291) q128 q330 :) :); have q334 := (fun (q293 : ¬Tropic.Cmp q9 q10 q20 q11) => have q327 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q47 0 q11 45 rfl rfl) q293 :);
     have q328 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 41))) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q324 q326) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0))) q327 :);
     (Tropic.Lin.finish q9 q47 true q20 false (Tropic.Pack.spot (Nat.pow 45 2)) (Tropic.spot_intro q9 q47 2 q20 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 45 41)) (Tropic.Pack.spot (Nat.pow 45 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 42)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 2)) (Tropic.Pack.spot (Nat.pow 45 0))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 1))))) (Tropic.Pack.spot (Nat.pow 45 42))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0)))))
     (Tropic.Lin.plus _ _ _ _ _ q323 _ q328) 0 (@Tropic.checked q9 q47 _ 45 rfl rfl) q332 :) :); have q335 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q291) q128 :); have q336 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q9 q47 2 q20 45 rfl rfl) _ _ (Tropic.spot_intro q9 q47 0 q11 45 rfl rfl) (Classical.byContradiction q334) q335 (Tropic.Mag.rootMark q9 q10) :); have q337 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q9 q47 0 q11 45 rfl rfl) _ _ q60 q284 q94 _ (Tropic.Mag.plus _ _ _ _ q292 _ q336) (@Tropic.checked q9 q47 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ q337 :) :); have q339 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q9 q47 27 q36 45 rfl rfl) q338 :); have q345 := (fun (q342 : Tropic.Good q9 true true q33) => Tropic.Step.cmp_link _ _ _ _ q51 (Tropic.Step.cmp_z q9 q32 q6 q15 q1) (Tropic.Step.sign_zero _ _ q343 q342) :);
     have q347 := (fun (q54 : ¬Tropic.Promo q9 false q33 q46) => have q340 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q47 48 q46 45 rfl rfl) q54 :); have q341 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 27))) q339 (Tropic.Pack.spot (Nat.pow 45 48)) q340 :); (Tropic.Lin.finish q9 q47 true q33 true (Tropic.Pack.spot (Nat.pow 45 24)) (Tropic.spot_intro q9 q47 24 q33 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 46)) (Tropic.Pack.spot (Nat.pow 45 47))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 48)) (Tropic.Pack.spot (Nat.pow 45 47))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 27)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 46)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 27))) (Tropic.Pack.spot (Nat.pow 45 48)))) (Tropic.Lin.plus _ _ _ _ _ q58 _ q341) 0 (@Tropic.checked q9 q47 _ 45 rfl rfl) q345 :) :); have q348 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q347) :); have q350 := (Tropic.Mag.plus _ _ _ _ q349 _ (@Tropic.Mag.plus q9 q47 q13 _ (@Tropic.Mag.weak q9 q47 q13 q10 q6 _ (Tropic.spot_intro q9 q47 17 q6 45 rfl rfl) q33 _
     (Tropic.spot_intro q9 q47 24 q33 45 rfl rfl) q51 (Tropic.Step.cmp_z q9 q32 q6 q15 q1) (@Tropic.Mag.twoMark q9 q13)) _ (@Tropic.Mag.weak q9 q47 q13 q10 q33 _ (Tropic.spot_intro q9 q47 24 q33 45 rfl rfl) q46 _
     (Tropic.spot_intro q9 q47 48 q46 45 rfl rfl) q348 q75 (@Tropic.Mag.twoMark q9 q13))) :); have q352 := (fun (q53 : ¬Tropic.Cmp q9 q13 q15 q46) => have q351 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q9 q47 48 q46 45 rfl rfl) _ _ (Tropic.spot_intro q9 q47 3 q15 45 rfl rfl) q53 (Tropic.Step.cmp_link _ q10 _ _ q348 q75) _ q350 (@Tropic.checked q9 q47 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ q351 :) :);
     have q354 := (fun (q52 : Tropic.Cmp q9 q13 q36 q15) => @Iff.mp _ (¬Tropic.Cmp q9 q13 q15 q46) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q5 q36) q52) (Classical.byContradiction q352) :);
     have q356 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q47 24 q33 45 rfl rfl) _ _ (Tropic.spot_intro q9 q47 3 q15 45 rfl rfl) q355 q75 (Tropic.Mag.rootMark q9 q13) :); have q488 := (fun (q357 : Tropic.Cmp q9 q10 q33 q36) =>
     have q361 := (fun (q359 : Tropic.Good q9 false false (Slot.t s * Slot.nu s)) => have q360 := (Tropic.Step.prod_left q9 (Slot.t s * Slot.nu s) q35 q36 rfl q359 :); (Tropic.Step.cmp_link _ _ _ _ q357 q75 q360 :) :);
     have q362 := (Tropic.Mag.ofMul _ _ _ _ q72 _ _ q60 _ _ q73 rfl q361 :); have q363 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q71 3) _ (Tropic.Mag.ofUnit _ _ q65 _ q362) :); have q364 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q9 q47 q65 _ (@Tropic.Mag.ofMul q9 q47 _ _ q73 q35 _ (Tropic.spot_intro q9 q47 26 q35 45 rfl rfl) q36 _ (Tropic.spot_intro q9 q47 27 q36 45 rfl rfl) rfl (@Tropic.Step.cmp_link q9 q10 q33 q36 q357 q75))) _
     (Tropic.Mag.ofUnit _ _ q65 _ q89) :); have q367 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q65 _ q362) _ (@Tropic.Mag.ofUnit q9 q47 q65 _ (@Tropic.Mag.ofMul q9 q47 _ _ q73 q35 _
     (Tropic.spot_intro q9 q47 26 q35 45 rfl rfl) q36 _ (Tropic.spot_intro q9 q47 27 q36 45 rfl rfl) rfl (@Tropic.Step.cmp_link q9 q10 q33 q36 q357 q75))) :); have q368 := (Tropic.Mag.plus _ _ _ _ q367 _ (@Tropic.Mag.plus q9 q47 q65 _
     (Tropic.Mag.ofUnit _ _ q65 _ q89) _ (Tropic.Mag.ofUnit _ _ q65 _ q95)) :); have q369 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q69 _ q119) _ q368 :); have q373 := (fun (q370 : Tropic.Good q9 false false (Slot.nu s)) =>
     have q371 := (Tropic.Step.prod_right q9 (Slot.t s) (Slot.nu s) (Slot.t s * Slot.nu s) rfl q370 :); have q372 := (Tropic.Step.prod_left q9 (Slot.t s * Slot.nu s) q35 q36 rfl q371 :); (Tropic.Step.cmp_link _ _ _ _ q357 q75 q372 :) :);
     have q379 := (fun (q377 : Tropic.Good q9 false false q35) => have q378 := (Tropic.Step.prod_right q9 (Slot.t s * Slot.nu s) q35 q36 rfl q377 :); (Tropic.Step.cmp_link _ _ _ _ q357 q75 q378 :) :); have q466 := (fun
     (q358 : Tropic.Cmp q9 q10 (Slot.nu s) q11) => have q374 := (Tropic.Mag.weak _ _ _ _ _ _ q60 _ _ (Tropic.spot_intro q9 q47 0 q11 45 rfl rfl) q358 q373 (Tropic.Mag.twoMark q9 q65) :); have q387 := (fun
     (q376 : Tropic.Cmp q9 q10 q35 q25) => have q380 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q47 26 q35 45 rfl rfl) _ _ (Tropic.spot_intro q9 q47 10 q25 45 rfl rfl) q376 q379 (Tropic.Mag.twoMark q9 q65) :);
     have q381 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q47 q65 _ (Tropic.Mag.ofUnit _ _ q65 _ q95) _ q123) _ (Tropic.Mag.plus _ _ _ _ q374 _ q380) :); have q382 := (Tropic.Mag.plus _ _ _ _ q381 _
     (@Tropic.Mag.plus q9 q47 q65 _ q171 _ (@Tropic.Mag.plus q9 q47 q65 _ q182 _ (@Tropic.Mag.weak q9 q47 q65 q10 q33 _ (Tropic.spot_intro q9 q47 24 q33 45 rfl rfl) q36 _ (Tropic.spot_intro q9 q47 27 q36 45 rfl rfl) q357 q75
     (Tropic.Mag.twoMark q9 q65)))) :); have q383 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q47 q65 _ q140 _ (@Tropic.Mag.plus q9 q47 q65 _ (@Tropic.Mag.plus q9 q47 q65 _ q118 _ (Tropic.Mag.ofUnit _ _ q65 _ q362)) _ q364)) _ q382 :);
     have q384 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q47 3 q15 45 rfl rfl) _ _ (Tropic.spot_intro q9 q47 17 q6 45 rfl rfl) q1 q63 _ q383 (@Tropic.checked q9 q47 _ 45 rfl rfl) :); have q385 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q384 q192) q195 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q385 q197) :) :); have q388 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q47 10 q25 45 rfl rfl) q387 :);
     have q389 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 10)) q388 3 :); have q418 := (fun (q390 : Tropic.Cmp q9 q10 q35 q41) => have q398 := (fun (q392 : Tropic.Cmp q9 q10 q41 q25) => have q393 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q9 q47 q65 _ q170 _ q182) _ (@Tropic.Mag.plus q9 q47 q65 _ (@Tropic.Mag.weak q9 q47 q65 q10 q41 _ (Tropic.spot_intro q9 q47 34 q41 45 rfl rfl) q25 _ (Tropic.spot_intro q9 q47 10 q25 45 rfl rfl) q392
     (@Tropic.Step.cmp_link q9 q10 q35 q41 q390 q379) (Tropic.Mag.twoMark q9 q65)) _ (@Tropic.Mag.weak q9 q47 q65 q10 q33 _ (Tropic.spot_intro q9 q47 24 q33 45 rfl rfl) q36 _ (Tropic.spot_intro q9 q47 27 q36 45 rfl rfl) q357 q75
     (Tropic.Mag.twoMark q9 q65))) :); have q394 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q47 q65 _ (Tropic.Mag.plus _ _ _ _ q123 _ q374) _ (@Tropic.Mag.plus q9 q47 q65 _ (@Tropic.Mag.weak q9 q47 q65 q10 q35 _
     (Tropic.spot_intro q9 q47 26 q35 45 rfl rfl) q41 _ (Tropic.spot_intro q9 q47 34 q41 45 rfl rfl) q390 q379 (Tropic.Mag.twoMark q9 q65)) _ (Tropic.Mag.times _ _ _ _ q158 2))) _ q393 :); have q395 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q9 q47 3 q15 45 rfl rfl) _ _ (Tropic.spot_intro q9 q47 17 q6 45 rfl rfl) q1 q63 _ (Tropic.Mag.plus _ _ _ _ q369 _ q394) (@Tropic.checked q9 q47 _ 45 rfl rfl) :); have q396 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q395 q192) q195 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q396 q197) :) :); have q399 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q47 10 q25 45 rfl rfl) q398 :);
     have q400 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 10))) q399 2 :); have q401 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q47 _ q41 _ (Tropic.Lin.rzPlus _ _ _ q98 _ q99)) _ q400 :);
     have q407 := (fun (q405 : Tropic.Good q9 true false q41) => Tropic.Step.cmp_link _ _ _ _ q390 q379 (Tropic.Step.sign_zero _ _ q405 q263) :); have q409 := (fun (q391 : ¬Tropic.Cmp q9 q10 q41 q42) =>
     have q402 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q47 40 q42 45 rfl rfl) q391 :); have q403 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 40))) q402 2 :);
     have q404 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 38)) q214 _ (Tropic.Lin.plus _ _ _ _ _ q403 _ q219) :); (Tropic.Lin.finish q9 q47 true q41 false (Tropic.Pack.spot (Nat.pow 45 34))
     (Tropic.spot_intro q9 q47 34 q41 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 35)) (Tropic.Pack.spot
     (Nat.pow 45 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 36)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 37)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 45 36)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 34)) (Tropic.Pack.spot (Nat.pow 45 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 38)))) (Tropic.Pack.times
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 39)) (Tropic.Pack.spot (Nat.pow 45 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 35)))) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 10))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 38)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 40))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 39))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q401 _ q404) 0 (@Tropic.checked q9 q47 _ 45 rfl rfl) q407 :) :); have q410 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q409)
     (Tropic.Step.cmp_link _ _ _ _ q390 q379) :); have q411 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q47 40 q42 45 rfl rfl) _ _ (Tropic.spot_intro q9 q47 3 q15 45 rfl rfl) (Params.mod_rd q2) q410
     (@Tropic.Mag.rightMark q9 q65 _ q64 (Tropic.Mag.rootMark q9 q65)) :); have q412 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q65 _ q95) _ q411 :); have q413 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q69 _ q363) _
     (Tropic.Mag.plus _ _ _ _ q364 _ q412) :); have q414 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q47 q65 _ (Tropic.Mag.plus _ _ _ _ q123 _ q374) _ (@Tropic.Mag.plus q9 q47 q65 _ (@Tropic.Mag.weak q9 q47 q65 q10 q35 _
     (Tropic.spot_intro q9 q47 26 q35 45 rfl rfl) q41 _ (Tropic.spot_intro q9 q47 34 q41 45 rfl rfl) q390 q379 (Tropic.Mag.twoMark q9 q65)) _ (Tropic.Mag.times _ _ _ _ q158 2))) _ (@Tropic.Mag.plus q9 q47 q65 _
     (@Tropic.Mag.plus q9 q47 q65 _ q170 _ q182) _ (@Tropic.Mag.plus q9 q47 q65 _ (@Tropic.Mag.weak q9 q47 q65 q10 q41 _ (Tropic.spot_intro q9 q47 34 q41 45 rfl rfl) q42 _ (Tropic.spot_intro q9 q47 40 q42 45 rfl rfl)
     (Classical.byContradiction q409) (Tropic.Step.cmp_link _ _ _ _ q390 q379) (Tropic.Mag.twoMark q9 q65)) _ (@Tropic.Mag.weak q9 q47 q65 q10 q33 _ (Tropic.spot_intro q9 q47 24 q33 45 rfl rfl) q36 _
     (Tropic.spot_intro q9 q47 27 q36 45 rfl rfl) q357 q75 (Tropic.Mag.twoMark q9 q65)))) :); have q415 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q47 3 q15 45 rfl rfl) _ _ (Tropic.spot_intro q9 q47 17 q6 45 rfl rfl) q1 q63 _
     (Tropic.Mag.plus _ _ _ _ q413 _ q414) (@Tropic.checked q9 q47 _ 45 rfl rfl) :); have q416 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q415 q192) q195 :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q416 q197) :) :); have q419 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q47 34 q41 45 rfl rfl) q418 :); have q427 := (fun (q420 : Tropic.Cmp q9 q10 q35 q42) =>
     have q421 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q47 q65 _ (@Tropic.Mag.weak q9 q47 q65 q64 q42 _ (Tropic.spot_intro q9 q47 40 q42 45 rfl rfl) q15 _ (Tropic.spot_intro q9 q47 3 q15 45 rfl rfl) (Params.mod_rd q2)
     (@Tropic.Step.cmp_link q9 q10 q35 q42 q420 q379) (@Tropic.Mag.rightMark q9 q65 _ q64 (Tropic.Mag.rootMark q9 q65))) _ q123) _ (@Tropic.Mag.plus q9 q47 q65 _ q374 _ (@Tropic.Mag.weak q9 q47 q65 q10 q35 _
     (Tropic.spot_intro q9 q47 26 q35 45 rfl rfl) q42 _ (Tropic.spot_intro q9 q47 40 q42 45 rfl rfl) q420 q379 (Tropic.Mag.twoMark q9 q65))) :); have q422 := (Tropic.Mag.plus _ _ _ _ q421 _ (@Tropic.Mag.plus q9 q47 q65 _ q171 _
     (@Tropic.Mag.plus q9 q47 q65 _ q182 _ (@Tropic.Mag.weak q9 q47 q65 q10 q33 _ (Tropic.spot_intro q9 q47 24 q33 45 rfl rfl) q36 _ (Tropic.spot_intro q9 q47 27 q36 45 rfl rfl) q357 q75 (Tropic.Mag.twoMark q9 q65)))) :);
     have q423 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q47 q65 _ q140 _ q368) _ q422 :); have q424 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q47 3 q15 45 rfl rfl) _ _
     (Tropic.spot_intro q9 q47 17 q6 45 rfl rfl) q1 q63 _ q423 (@Tropic.checked q9 q47 _ 45 rfl rfl) :); have q425 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q424 q192) q195 :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q425 q197) :) :); have q428 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q47 40 q42 45 rfl rfl) q427 :); have q429 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 45 40)) q428 2 :); have q435 := (fun (q375 : ¬Tropic.Cmp q9 q10 q35 q43) => have q430 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q47 39 q43 45 rfl rfl) q375 :); have q431 := (Tropic.Lin.times _ _ _ _
     (Tropic.Pack.spot (Nat.pow 45 39)) q430 2 :); have q432 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 34)) q419 _ (Tropic.Lin.plus _ _ _ _ _ q429 _ q431) :); have q433 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q136 _ q389) _ q432 :); (Tropic.Lin.finish q9 q47 false q35 false (Tropic.Pack.spot (Nat.pow 45 26)) (Tropic.spot_intro q9 q47 26 q35 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 38)) (Tropic.Pack.spot (Nat.pow 45 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 26))))) (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 35)) (Tropic.Pack.spot (Nat.pow 45 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 36))))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 45 37)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 36)) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 34))
     (Tropic.Pack.spot (Nat.pow 45 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 38))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 39)) (Tropic.Pack.spot (Nat.pow 45 40)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 35))))) 2)))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 10)) 3)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 34)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 45 40)) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 39)) 2)))) q433 0 (@Tropic.checked q9 q47 _ 45 rfl rfl) q379 :) :); have q436 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q47 26 q35 45 rfl rfl) _ _
     (Tropic.spot_intro q9 q47 39 q43 45 rfl rfl) (Classical.byContradiction q435) q379 (Tropic.Mag.twoMark q9 q65) :); have q437 := (Tropic.Mag.plus _ _ _ _ q436 _ (Tropic.Mag.times _ _ _ _ q158 2) :); have q438 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q123 _ q374) _ q437 :); have q444 := (fun (q366 : Tropic.Cmp q9 q10 q43 q25) => have q439 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q47 q65 _ q170 _ q182) _ (@Tropic.Mag.plus q9 q47 q65 _
     (@Tropic.Mag.weak q9 q47 q65 q10 q43 _ (Tropic.spot_intro q9 q47 39 q43 45 rfl rfl) q25 _ (Tropic.spot_intro q9 q47 10 q25 45 rfl rfl) q366 (@Tropic.Step.cmp_link q9 q10 q35 q43 (Classical.byContradiction q435) q379)
     (Tropic.Mag.twoMark q9 q65)) _ (@Tropic.Mag.weak q9 q47 q65 q10 q33 _ (Tropic.spot_intro q9 q47 24 q33 45 rfl rfl) q36 _ (Tropic.spot_intro q9 q47 27 q36 45 rfl rfl) q357 q75 (Tropic.Mag.twoMark q9 q65))) :);
     have q440 := (Tropic.Mag.plus _ _ _ _ q369 _ (Tropic.Mag.plus _ _ _ _ q438 _ q439) :); have q441 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q47 3 q15 45 rfl rfl) _ _
     (Tropic.spot_intro q9 q47 17 q6 45 rfl rfl) q1 q63 _ q440 (@Tropic.checked q9 q47 _ 45 rfl rfl) :); have q442 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q441 q192) q195 :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q442 q197) :) :); have q445 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q47 10 q25 45 rfl rfl) q444 :); have q446 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 10))) q445 2 :); have q454 := (fun (q452 : Tropic.Good q9 true false q43) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q435) q379 (Tropic.Step.sign_zero _ _ q452 q217) :); have q456 := (fun
     (q365 : ¬Tropic.Cmp q9 q10 q43 q42) => have q447 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q47 40 q42 45 rfl rfl) q365 :); have q448 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 40))) q447 2 :); have q449 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 34))) q264 _ q448 :); have q450 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 38)) q262 _ q449 :);
     have q451 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q100 _ q446) _ q450 :); (Tropic.Lin.finish q9 q47 true q43 false (Tropic.Pack.spot (Nat.pow 45 39)) (Tropic.spot_intro q9 q47 39 q43 45 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 35)) (Tropic.Pack.spot (Nat.pow 45 10))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 36)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 37)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 36)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 34)) (Tropic.Pack.spot (Nat.pow 45 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 38)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 39))
     (Tropic.Pack.spot (Nat.pow 45 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 35)))) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 10))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 38))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 34))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 40))) 2)))) q451 1 (@Tropic.checked q9 q47 _ 45 rfl rfl) q454 :) :);
     have q457 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q435) q379 :); have q458 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q456) q457 :); have q459 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q9 q47 40 q42 45 rfl rfl) _ _ (Tropic.spot_intro q9 q47 3 q15 45 rfl rfl) (Params.mod_rd q2) q458 (@Tropic.Mag.rightMark q9 q65 _ q64 (Tropic.Mag.rootMark q9 q65)) :); have q460 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.ofUnit _ _ q65 _ q95) _ q459 :); have q461 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q69 _ q363) _ (Tropic.Mag.plus _ _ _ _ q364 _ q460) :); have q462 := (Tropic.Mag.plus _ _ _ _ q438 _
     (@Tropic.Mag.plus q9 q47 q65 _ (@Tropic.Mag.plus q9 q47 q65 _ q170 _ q182) _ (@Tropic.Mag.plus q9 q47 q65 _ (@Tropic.Mag.weak q9 q47 q65 q10 q43 _ (Tropic.spot_intro q9 q47 39 q43 45 rfl rfl) q42 _
     (Tropic.spot_intro q9 q47 40 q42 45 rfl rfl) (Classical.byContradiction q456) q457 (Tropic.Mag.twoMark q9 q65)) _ (@Tropic.Mag.weak q9 q47 q65 q10 q33 _ (Tropic.spot_intro q9 q47 24 q33 45 rfl rfl) q36 _
     (Tropic.spot_intro q9 q47 27 q36 45 rfl rfl) q357 q75 (Tropic.Mag.twoMark q9 q65)))) :); have q463 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q47 3 q15 45 rfl rfl) _ _ (Tropic.spot_intro q9 q47 17 q6 45 rfl rfl) q1 q63 _
     (Tropic.Mag.plus _ _ _ _ q461 _ q462) (@Tropic.checked q9 q47 _ 45 rfl rfl) :); have q464 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q463 q192) q195 :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q464 q197) :) :); have q468 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q47 0 q11 45 rfl rfl) q466 :); have q473 := (fun (q467 : ¬Tropic.Cmp q9 q10 (Slot.nu s) q20) =>
     have q469 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q47 2 q20 45 rfl rfl) q467 :); have q470 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 0)) q468 (Tropic.Pack.spot (Nat.pow 45 2)) q469 :);
     (Tropic.Lin.finish q9 q47 false (Slot.nu s) false (Tropic.Pack.spot (Nat.pow 45 1)) q60 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 2)) (Tropic.Pack.spot (Nat.pow 45 0)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0)) (Tropic.Pack.spot (Nat.pow 45 2)))) (Tropic.Lin.plus _ _ _ _ _ q286 _ q470) 0 q471 q373 :) :);
     have q474 := (Tropic.Mag.weak _ _ _ _ _ _ q60 _ _ (Tropic.spot_intro q9 q47 2 q20 45 rfl rfl) (Classical.byContradiction q473) q373 (Tropic.Mag.rootMark q9 q10) :); have q479 := (fun (q476 : Tropic.Good q9 true false q20) =>
     have q477 := (Tropic.Step.sign_zero _ _ q476 (@Iff.mp _ _ (@Tropic.Op.leSub q9 _ q11) (@And.right _ _ (Slot.nu_bounds s))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q473) q373 q477 :) :); have q484 := (fun
     (q475 : ¬Tropic.Cmp q9 q10 q20 q11) => have q480 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q47 0 q11 45 rfl rfl) q475 :); have q481 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 41))) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q324 q326) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0))) q480 :); (Tropic.Lin.finish q9 q47 true q20 false (Tropic.Pack.spot (Nat.pow 45 2))
     (Tropic.spot_intro q9 q47 2 q20 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 41)) (Tropic.Pack.spot (Nat.pow 45 1))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 42)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 2)) (Tropic.Pack.spot (Nat.pow 45 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 1))))) (Tropic.Pack.spot (Nat.pow 45 42)))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0))))) (Tropic.Lin.plus _ _ _ _ _ q323 _ q481) 0 q482 q479 :) :); have q485 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q473) q373 :); have q486 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q47 2 q20 45 rfl rfl) _ _ (Tropic.spot_intro q9 q47 0 q11 45 rfl rfl) (Classical.byContradiction q484) q485
     (Tropic.Mag.rootMark q9 q10) :); have q487 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q47 0 q11 45 rfl rfl) _ _ q60 q466 q94 _ (Tropic.Mag.plus _ _ _ _ q474 _ q486) (@Tropic.checked q9 q47 _ 45 rfl rfl) :);
     (Tropic.Mag.finish _ _ q487 :) :); have q489 := (Tropic.Mag.strong _ _ q13 _ _ _ (Tropic.spot_intro q9 q47 27 q36 45 rfl rfl) _ _ (Tropic.spot_intro q9 q47 24 q33 45 rfl rfl) q488 (Tropic.Step.cmp_z _ _ _ _ q354) :);
     have q490 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q47 3 q15 45 rfl rfl) _ _ (Tropic.spot_intro q9 q47 27 q36 45 rfl rfl) q354 q63 _ (Tropic.Mag.plus _ _ _ _ q356 _ q489) (@Tropic.checked q9 q47 _ 45 rfl rfl) :);
     (Tropic.Mag.finish _ _ q490 :) :); have q492 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q47 24 q33 45 rfl rfl) q491 :); have q493 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q6 _ q50)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24))) q492 :); have q553 := (fun (q494 : Tropic.Cmp q9 q10 q6 q14) => have q499 := (fun (q496 : Tropic.Good q9 false false q21) => have q497 := (Tropic.Step.prod_left q9 q27
     (Slot.nu s) q14 rfl (@Tropic.Step.prod_left q9 q26 _ q27 (@Tropic.Op.divRow q9 q26 q22) (@Tropic.Step.prod_left q9 q21 q25 q26 rfl q496)) :); (Tropic.Step.cmp_link _ _ _ _ q494 (Tropic.Step.cmp_z q9 q32 q6 q15 q1) q497 :) :);
     have q504 := (Tropic.Step.prod_nz q9 q21 (Tropic.Op.inv q9 q22) q23 (Tropic.Op.divRow q9 q21 q22) q499 q503 :); have q505 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q47 5 q21 45 rfl rfl) _ _
     (@Tropic.spot_intro q9 q47 6 _ 45 rfl rfl) _ _ (Tropic.spot_intro q9 q47 7 q23 45 rfl rfl) (Tropic.Op.divRow q9 q21 q22) q504 :); have q506 := (Tropic.Mag.ofUnit _ _ q65 _ (Tropic.Mag.negUnit _ _ _ q505) :);
     have q507 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q139 2) _ q506 :); have q508 := (Tropic.Mag.plus _ _ _ _ q507 _ (@Tropic.Mag.plus q9 q47 q65 _ (@Tropic.Mag.weak q9 q47 q65 q32 q23 _
     (Tropic.spot_intro q9 q47 7 q23 45 rfl rfl) q15 _ (Tropic.spot_intro q9 q47 3 q15 45 rfl rfl) hm q504 (@Tropic.Mag.leftMark q9 q65 q32 q24 (Tropic.Mag.leftMark _ _ _ _ q66))) _ (@Tropic.Mag.times q9 q47 q65 _ q68 2)) :);
     have q512 := (fun (q509 : Tropic.Good q9 false false q26) => have q510 := (Tropic.Step.prod_left q9 q27 (Slot.nu s) q14 rfl (@Tropic.Step.prod_left q9 q26 _ q27 (@Tropic.Op.divRow q9 q26 q22) q509) :);
     (Tropic.Step.cmp_link _ _ _ _ q494 (Tropic.Step.cmp_z q9 q32 q6 q15 q1) q510 :) :); have q513 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q47 5 q21 45 rfl rfl) _ _ (Tropic.spot_intro q9 q47 10 q25 45 rfl rfl) _ _
     (Tropic.spot_intro q9 q47 11 q26 45 rfl rfl) rfl q512 :); have q517 := (fun (q514 : Tropic.Good q9 false false q27) => have q515 := (Tropic.Step.prod_left q9 q27 (Slot.nu s) q14 rfl q514 :); (Tropic.Step.cmp_link _ _ _ _ q494
     (Tropic.Step.cmp_z q9 q32 q6 q15 q1) q515 :) :); have q518 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q47 11 q26 45 rfl rfl) _ _ (@Tropic.spot_intro q9 q47 6 _ 45 rfl rfl) _ _ (Tropic.spot_intro q9 q47 12 q27 45 rfl rfl)
     (Tropic.Op.divRow q9 q26 q22) q517 :); have q519 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q65 _ q513) _ (Tropic.Mag.ofUnit _ _ q65 _ q518) :); have q520 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q47 q65 _
     (@Tropic.Mag.times q9 q47 q65 _ q71 2) _ q118) _ q519 :); have q521 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q47 q65 _ (@Tropic.Mag.ofMul q9 q47 q27 _ (Tropic.spot_intro q9 q47 12 q27 45 rfl rfl) _ _ q60 q14 _
     (Tropic.spot_intro q9 q47 4 q14 45 rfl rfl) rfl (@Tropic.Step.cmp_link q9 q10 q6 q14 q494 (Tropic.Step.cmp_z q9 q32 q6 q15 q1)))) _ (Tropic.Mag.ofUnit _ _ q65 _ q89) :); have q522 := (Tropic.Mag.plus _ _ _ _ q521 _
     (@Tropic.Mag.plus q9 q47 q65 _ (Tropic.Mag.ofUnit _ _ q65 _ q95) _ (@Tropic.Mag.weak q9 q47 q65 q10 q6 _ (Tropic.spot_intro q9 q47 17 q6 45 rfl rfl) q14 _ (Tropic.spot_intro q9 q47 4 q14 45 rfl rfl) q494
     (Tropic.Step.cmp_z q9 q32 q6 q15 q1) (Tropic.Mag.twoMark q9 q65))) :); have q526 := (fun (q523 : Tropic.Good q9 false false (Slot.nu s)) => have q524 := (Tropic.Step.prod_right q9 q27 (Slot.nu s) q14 rfl q523 :);
     (Tropic.Step.cmp_link _ _ _ _ q494 (Tropic.Step.cmp_z q9 q32 q6 q15 q1) q524 :) :); have q533 := (fun (q495 : Tropic.Cmp q9 q10 (Slot.nu s) q11) => have q527 := (Tropic.Mag.weak _ _ _ _ _ _ q60 _ _
     (Tropic.spot_intro q9 q47 0 q11 45 rfl rfl) q495 q526 (Tropic.Mag.twoMark q9 q65) :); have q528 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q527 _ q158) _ (@Tropic.Mag.plus q9 q47 q65 _ q170 _ q182) :);
     have q529 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q508 _ q520) _ (Tropic.Mag.plus _ _ _ _ q522 _ q528) :); have q530 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q47 3 q15 45 rfl rfl) _ _
     (Tropic.spot_intro q9 q47 17 q6 45 rfl rfl) q1 q63 _ q529 (@Tropic.checked q9 q47 _ 45 rfl rfl) :); have q531 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q530 q192) q195 :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q531 q197) :) :); have q535 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q47 0 q11 45 rfl rfl) q533 :); have q539 := (fun (q534 : ¬Tropic.Cmp q9 q10 (Slot.nu s) q20) =>
     have q536 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q47 2 q20 45 rfl rfl) q534 :); have q537 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 0)) q535 (Tropic.Pack.spot (Nat.pow 45 2)) q536 :);
     (Tropic.Lin.finish q9 q47 false (Slot.nu s) false (Tropic.Pack.spot (Nat.pow 45 1)) q60 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 2)) (Tropic.Pack.spot (Nat.pow 45 0)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0)) (Tropic.Pack.spot (Nat.pow 45 2)))) (Tropic.Lin.plus _ _ _ _ _ q286 _ q537) 0 q471 q526 :) :);
     have q540 := (Tropic.Mag.weak _ _ _ _ _ _ q60 _ _ (Tropic.spot_intro q9 q47 2 q20 45 rfl rfl) (Classical.byContradiction q539) q526 (Tropic.Mag.rootMark q9 q10) :); have q545 := (fun (q542 : Tropic.Good q9 true false q20) =>
     have q543 := (Tropic.Step.sign_zero _ _ q542 (@Iff.mp _ _ (@Tropic.Op.leSub q9 _ q11) (@And.right _ _ (Slot.nu_bounds s))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q539) q526 q543 :) :); have q549 := (fun
     (q541 : ¬Tropic.Cmp q9 q10 q20 q11) => have q546 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q47 0 q11 45 rfl rfl) q541 :); have q547 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 41))) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q324 q326) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0))) q546 :); (Tropic.Lin.finish q9 q47 true q20 false (Tropic.Pack.spot (Nat.pow 45 2))
     (Tropic.spot_intro q9 q47 2 q20 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 41)) (Tropic.Pack.spot (Nat.pow 45 1))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 42)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 2)) (Tropic.Pack.spot (Nat.pow 45 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 1))))) (Tropic.Pack.spot (Nat.pow 45 42)))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0))))) (Tropic.Lin.plus _ _ _ _ _ q323 _ q547) 0 q482 q545 :) :); have q550 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q539) q526 :); have q551 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q47 2 q20 45 rfl rfl) _ _ (Tropic.spot_intro q9 q47 0 q11 45 rfl rfl) (Classical.byContradiction q549) q550
     (Tropic.Mag.rootMark q9 q10) :); have q552 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q47 0 q11 45 rfl rfl) _ _ q60 q533 q94 _ (Tropic.Mag.plus _ _ _ _ q540 _ q551) (@Tropic.checked q9 q47 _ 45 rfl rfl) :);
     (Tropic.Mag.finish _ _ q552 :) :); have q554 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q47 4 q14 45 rfl rfl) q553 :); have q558 := (fun (q19 : ¬Tropic.Cmp q9 q10 q6 q18) =>
     have q555 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q47 22 q18 45 rfl rfl) q19 :); have q556 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 4)) q554 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 22))) q555 :); (Tropic.Lin.finish q9 q47 false q6 true (Tropic.Pack.spot (Nat.pow 45 17)) (@Tropic.spot_intro q9 _ 17 q6 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 17)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 22)) (Tropic.Pack.spot
     (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 4))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22)))))
     (Tropic.Lin.plus _ _ _ _ _ q493 _ q556) 0 (@Tropic.checked q9 q47 _ 45 rfl rfl) (Tropic.Step.cmp_z q9 q32 q6 q15 q1) :) :); have q559 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q558)
     (Tropic.Step.cmp_z q9 q32 q6 q15 q1) :); have q561 := (fun (q16 : ¬Tropic.Cmp q9 q13 q15 q18) => have q560 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 22 q18 45 rfl rfl) _ _
     (@Tropic.spot_intro q9 _ 3 q15 45 rfl rfl) q16 q559 _ (@Tropic.Mag.plus q9 q47 q13 _ q349 _ (@Tropic.Mag.weak q9 q47 q13 q10 q6 _ (Tropic.spot_intro q9 q47 17 q6 45 rfl rfl) q18 _ (Tropic.spot_intro q9 q47 22 q18 45 rfl rfl)
     (Classical.byContradiction q558) (Tropic.Step.cmp_z q9 q32 q6 q15 q1) (@Tropic.Mag.twoMark q9 q13))) (@Tropic.checked q9 q47 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ q560 :) :); have q563 := (fun (q12 : Tropic.Cmp q9 q13 q14 q15) =>
     @Iff.mp _ (¬Tropic.Cmp q9 q13 q15 q18) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q5 q14) q12) (Classical.byContradiction q561) :); have q566 := (fun (q564 : Tropic.Good q9 false false q21) =>
     have q565 := (Tropic.Step.prod_left q9 q27 (Slot.nu s) q14 rfl (@Tropic.Step.prod_left q9 q26 _ q27 (Tropic.Op.divRow q9 q26 q22) (@Tropic.Step.prod_left q9 q21 q25 q26 rfl q564)) :); (Tropic.Step.cmp_z _ _ _ _ q563 q565 :) :);
     have q567 := (Tropic.Step.prod_nz q9 q21 (Tropic.Op.inv q9 q22) q23 (Tropic.Op.divRow q9 q21 q22) q566 q503 :); have q568 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q47 5 q21 45 rfl rfl) _ _
     (@Tropic.spot_intro q9 q47 6 _ 45 rfl rfl) _ _ (Tropic.spot_intro q9 q47 7 q23 45 rfl rfl) (Tropic.Op.divRow q9 q21 q22) q567 :); have q570 := (Tropic.Mag.ofUnit _ _ q569 _ (Tropic.Mag.negUnit _ _ _ q568) :);
     have q572 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q47 7 q23 45 rfl rfl) _ _ (Tropic.spot_intro q9 q47 3 q15 45 rfl rfl) hm q567 (Tropic.Mag.rightMark _ _ _ _ q571) :); have q573 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.times q9 q47 _ _ (@Tropic.Mag.ofUnit q9 q47 _ _ (Tropic.Mag.negUnit _ _ _ q138)) 2) _ (Tropic.Mag.plus _ _ _ _ q570 _ q572) :); have q580 := (fun (q578 : Tropic.Good q9 false false q26) =>
     have q579 := (Tropic.Step.prod_left q9 q27 (Slot.nu s) q14 rfl (@Tropic.Step.prod_left q9 q26 _ q27 (Tropic.Op.divRow q9 q26 q22) q578) :); (Tropic.Step.cmp_z _ _ _ _ q563 q579 :) :); have q581 := (Tropic.Mag.ofMul _ _ _ _
     (Tropic.spot_intro q9 q47 5 q21 45 rfl rfl) _ _ (Tropic.spot_intro q9 q47 10 q25 45 rfl rfl) _ _ (Tropic.spot_intro q9 q47 11 q26 45 rfl rfl) rfl q580 :); have q582 := (Tropic.Mag.plus _ _ _ _ q577 _
     (Tropic.Mag.ofUnit _ _ q569 _ q581) :); have q583 := (Tropic.Mag.plus _ _ _ _ q573 _ (Tropic.Mag.plus _ _ _ _ q576 _ q582) :); have q586 := (fun (q584 : Tropic.Good q9 false false q27) => have q585 := (Tropic.Step.prod_left q9 q27
     (Slot.nu s) q14 rfl q584 :); (Tropic.Step.cmp_z _ _ _ _ q563 q585 :) :); have q587 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q47 11 q26 45 rfl rfl) _ _ (@Tropic.spot_intro q9 q47 6 _ 45 rfl rfl) _ _
     (Tropic.spot_intro q9 q47 12 q27 45 rfl rfl) (Tropic.Op.divRow q9 q26 q22) q586 :); have q588 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q569 _ q587) _ (@Tropic.Mag.ofUnit q9 q47 q569 _ (@Tropic.Mag.ofMul q9 q47 q27 _
     (Tropic.spot_intro q9 q47 12 q27 45 rfl rfl) _ _ q60 q14 _ (Tropic.spot_intro q9 q47 4 q14 45 rfl rfl) rfl (@Tropic.Step.cmp_z q9 q13 q14 q15 q563))) :); have q589 := (Tropic.Mag.plus _ _ _ _ q588 _ (@Tropic.Mag.plus q9 q47 q569 _
     (@Tropic.Mag.ofUnit q9 q47 q569 _ q89) _ (@Tropic.Mag.ofUnit q9 q47 q569 _ q95)) :); have q592 := (fun (q590 : Tropic.Good q9 false false (Slot.nu s)) => have q591 := (Tropic.Step.prod_right q9 q27 (Slot.nu s) q14 rfl q590 :);
     (Tropic.Step.cmp_z _ _ _ _ q563 q591 :) :); have q608 := (fun (q7 : Tropic.Cmp q9 q10 (Slot.nu s) q11) => have q593 := (Tropic.Mag.weak _ _ _ _ _ _ q60 _ _ (Tropic.spot_intro q9 q47 0 q11 45 rfl rfl) q7 q592
     (Tropic.Mag.twoMark q9 q569) :); have q595 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q593 _ q594) _ (@Tropic.Mag.plus q9 q47 q569 _ (@Tropic.Mag.weak q9 q47 q569 q10 q30 _ (Tropic.spot_intro q9 q47 16 q30 45 rfl rfl) q24 _
     (Tropic.spot_intro q9 q47 9 q24 45 rfl rfl) (Classical.byContradiction q169) q93 (Tropic.Mag.twoMark q9 q569)) _ (@Tropic.Mag.weak q9 q47 q569 q10 q28 _ (Tropic.spot_intro q9 q47 14 q28 45 rfl rfl) q15 _
     (Tropic.spot_intro q9 q47 3 q15 45 rfl rfl) (Classical.byContradiction q181) q87 (Tropic.Mag.twoMark q9 q569))) :); have q596 := (Tropic.Mag.plus _ _ _ _ q583 _ (Tropic.Mag.plus _ _ _ _ q589 _ q595) :);
     have q597 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 3 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q9 _ 4 _ 45 rfl rfl) q563 q63 _ q596 (@Tropic.checked q9 q47 _ 45 rfl rfl) :); have q598 := (Tropic.Mag.joinOut _ _ _ _ q597
     (@Tropic.Mag.forceOut q9 q47 q569 q32 q15 _ (Tropic.spot_intro q9 q47 3 q15 45 rfl rfl) q6 _ (Tropic.spot_intro q9 q47 17 q6 45 rfl rfl) q1 q63 _ (@Tropic.Mag.weak q9 q47 q569 q13 q6 _ (Tropic.spot_intro q9 q47 17 q6 45 rfl rfl) q15 _
     (Tropic.spot_intro q9 q47 3 q15 45 rfl rfl) (@Scale.R.mod q5 _) (Tropic.Step.cmp_z q9 q32 q6 q15 q1) (@Tropic.Mag.leftMark q9 q569 q13 q32 q571)) (@Tropic.checked q9 q47 _ 45 rfl rfl)) :); have q605 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q598 q602) q604 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q605 q606) :) :); have q610 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q47 0 q11 45 rfl rfl) q608 :);
     have q614 := (fun (q609 : ¬Tropic.Cmp q9 q10 (Slot.nu s) q20) => have q611 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q47 2 q20 45 rfl rfl) q609 :); have q612 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 45 0)) q610 (Tropic.Pack.spot (Nat.pow 45 2)) q611 :); (Tropic.Lin.finish q9 q47 false (Slot.nu s) false (Tropic.Pack.spot (Nat.pow 45 1)) q60 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 2)) (Tropic.Pack.spot (Nat.pow 45 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0)) (Tropic.Pack.spot (Nat.pow 45 2))))
     (Tropic.Lin.plus _ _ _ _ _ q286 _ q612) 0 q471 q592 :) :); have q615 := (Tropic.Mag.weak _ _ _ _ _ _ q60 _ _ (Tropic.spot_intro q9 q47 2 q20 45 rfl rfl) (Classical.byContradiction q614) q592 (Tropic.Mag.rootMark q9 q10) :);
     have q620 := (fun (q617 : Tropic.Good q9 true false q20) => have q618 := (Tropic.Step.sign_zero _ _ q617 (@Iff.mp _ _ (@Tropic.Op.leSub q9 _ q11) (@And.right _ _ (Slot.nu_bounds s))) :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q614) q592 q618 :) :); have q624 := (fun (q616 : ¬Tropic.Cmp q9 q10 q20 q11) => have q621 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q47 0 q11 45 rfl rfl) q616 :);
     have q622 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 41))) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q324 q326) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0))) q621 :);
     (Tropic.Lin.finish q9 q47 true q20 false (Tropic.Pack.spot (Nat.pow 45 2)) (Tropic.spot_intro q9 q47 2 q20 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 45 41)) (Tropic.Pack.spot (Nat.pow 45 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 42)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 2)) (Tropic.Pack.spot (Nat.pow 45 0))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 1))))) (Tropic.Pack.spot (Nat.pow 45 42))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0)))))
     (Tropic.Lin.plus _ _ _ _ _ q323 _ q622) 0 q482 q620 :) :); have q625 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q614) q592 :); have q626 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q47 2 q20 45 rfl rfl) _ _
     (Tropic.spot_intro q9 q47 0 q11 45 rfl rfl) (Classical.byContradiction q624) q625 (Tropic.Mag.rootMark q9 q10) :); have q627 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 45 rfl rfl) _ _
     (@Tropic.spot_intro _ _ 1 _ 45 rfl rfl) q608 q94 _ (Tropic.Mag.plus _ _ _ _ q615 _ q626) (@Tropic.checked q9 q47 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ q627 :)
   exact Classical.byContradiction q628)



end Factory
end OAI.NumberTheory.RankCircuits.Square
