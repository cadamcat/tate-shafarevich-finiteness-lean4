-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Rebase.Approx
public import OAI.NumberTheory.RankCircuits.Rectangle.Fly

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

namespace Params
variable (z : Params)

def liftBill (s p m n) := z.sepBill s p + z.gapBill s p n m

set_option maxHeartbeats 4000000 in
theorem seat_liftBill {s p m n} (hs : z.Live s) (hp : z.Has p)
    (hm : z.Valid m) (hn : z.Valid n) : z.Seat (z.liftBill s p m n) := by
  rw [Seat,liftBill, show ((z.sepBill s p + z.gapBill s p n m : ℕˢ):ℤˢ) =
    z.sepBill s p + (z.gapBill s p n m : ℤˢ) by (suffices q0 : ∀ {x10 : Stamp}, ∀ (capture : ℕ), ∀ (x12 : StationField), ∀ {x13 : Nat.Primes}, ∀ {x14 : Gauge}, ∀ {x15 : Gauge}, @Eq ℤ (@Nat.cast ℤ _ (@HAdd.hAdd ℕ ℕ ℕ _ (@HMul.hMul ℕ ℕ ℕ _
                                                   (Nat.cast (nat_lit 2) * Stamp.m x10 capture) (@Nat.ceil ℝ _ _ _ (@HDiv.hDiv ℝ ℝ ℝ _ (@diffLog x12.K _ (sepBill._proof_1 ⟨⟨PUnit.unit, x12⟩, x13⟩) x13) (Real.log (Nat.cast x13.val)))))
                                                   (@Nat.ceil ℝ _ _ _ (@HDiv.hDiv ℝ ℝ ℝ _ (@HMul.hMul ℝ ℝ ℝ _ (@HSub.hSub ℝ ℝ ℝ _ (@HAdd.hAdd ℝ ℝ ℝ _ (@HAdd.hAdd ℝ ℝ ℝ _ (Int.cast (Nat.cast (Stamp.m x10 capture)) * Real.log
                                                   (Nat.cast x13.val) / Nat.cast capture) (@HDiv.hDiv ℝ ℝ ℝ _ (@HMul.hMul ℝ ℝ ℝ _ (@Int.cast ℝ _ (@Nat.cast ℤ _ (@HMul.hMul ℕ ℕ ℕ _ (Nat.cast (nat_lit 2) * Stamp.m x10 capture)
                                                   (@Nat.ceil ℝ _ _ _ (@HDiv.hDiv ℝ ℝ ℝ _ (@diffLog x12.K _ (sepBill._proof_1 ⟨⟨PUnit.unit, x12⟩, x13⟩) x13) (Real.log (Nat.cast x13.val))))))) (Real.log (Nat.cast x13.val)))
                                                   (Nat.cast capture))) (Int.cast x14.shift * Real.log (Nat.cast x13.val) / Nat.cast capture)) (Int.cast x15.shift * Real.log (Nat.cast x13.val) / Nat.cast capture)) (Nat.cast capture))
                                                   (Real.log (Nat.cast x13.val)))))) (@HAdd.hAdd ℤ ℤ ℤ _ (@Nat.cast ℤ _ (@HMul.hMul ℕ ℕ ℕ _ (Nat.cast (nat_lit 2) * Stamp.m x10 capture) (@Nat.ceil ℝ _ _ _ (@HDiv.hDiv ℝ ℝ ℝ _
                                                   (@diffLog x12.K _ (sepBill._proof_1 ⟨⟨PUnit.unit, x12⟩, x13⟩) x13) (Real.log (Nat.cast x13.val)))))) (@Nat.cast ℤ _ (@Nat.ceil ℝ _ _ _ (@HDiv.hDiv ℝ ℝ ℝ _ (@HMul.hMul ℝ ℝ ℝ _
                                                   (@HSub.hSub ℝ ℝ ℝ _ (@HAdd.hAdd ℝ ℝ ℝ _ (@HAdd.hAdd ℝ ℝ ℝ _ (Int.cast (Nat.cast (Stamp.m x10 capture)) * Real.log (Nat.cast x13.val) / Nat.cast capture) (@HDiv.hDiv ℝ ℝ ℝ _
                                                   (@HMul.hMul ℝ ℝ ℝ _ (@Int.cast ℝ _ (@Nat.cast ℤ _ (@HMul.hMul ℕ ℕ ℕ _ (Nat.cast (nat_lit 2) * Stamp.m x10 capture) (@Nat.ceil ℝ _ _ _ (@HDiv.hDiv ℝ ℝ ℝ _ (@diffLog x12.K _ (sepBill._proof_1
                                                   ⟨⟨PUnit.unit, x12⟩, x13⟩) x13) (Real.log (Nat.cast x13.val))))))) (Real.log (Nat.cast x13.val))) (Nat.cast capture))) (Int.cast x14.shift * Real.log (Nat.cast x13.val) / Nat.cast capture))
                                                   (Int.cast x15.shift * Real.log (Nat.cast x13.val) / Nat.cast capture)) (Nat.cast capture)) (Real.log (Nat.cast x13.val)))))) from (by
                                                    set_option backward.isDefEq.respectTransparency false in
                                                    let q6 := z.n
                                                    let q15 := sepBill z s p
                                                    let q16 := gapBill z s p n m
                                                    let q17 := q15 + q16
                                                    let q18 := Slot.m s q6
                                                    have q19 := sepBill._proof_2 z p
                                                    let q20 := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fun ρ => ⌈diffLog ρ.1.2.K ρ.2 / Real.log (Nat.cast ρ.2.val)⌉₊) (Transfer.Prog.push
                                                      ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) (fixed ℕ) q19
                                                    let q32 := fixed ℝ
                                                    let q33 := toll z s p + fare z p (Mode.shift m)
                                                    let q34 := q33 - fare z p (Mode.shift n)
                                                    have q35 := @instSubHy._proof_1 ℝ Real.instSub q33 (fare z p (Mode.shift n))
                                                    have q36 := @instAddHy._proof_1 ℝ Real.instAdd (toll z s p) (fare z p (Mode.shift m))
                                                    let q37 : (Hy ℤ) := hnatCast (ratioBill z s)
                                                    let q38 : (Hy ℤ) := hnatCast q15
                                                    have q39 := @instAddHy._proof_1 ℝ Real.instAdd (fare z p q37) (fare z p q38)
                                                    let q40 : (Hy ℝ) := hintCast q37
                                                    let q41 := HPrime.log p
                                                    let q42 := q40 * q41
                                                    let q43 : (Hy ℝ) := hnatCast q6
                                                    have q44 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q42 q43
                                                    have q45 := @hnatCast._proof_1 ℤ instNatCastInt (ratioBill z s)
                                                    have q50 := @hnatCast._proof_1 ℝ Real.instNatCast (HPrime.nat p)
                                                    let q63 : (Hy ℝ) := hintCast q38
                                                    let q64 := q63 * q41
                                                    have q65 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q64 q43
                                                    let q76 : (Hy ℝ) := hintCast (Mode.shift m)
                                                    have q77 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (q76 * q41) q43
                                                    have q78 := @hintCast._proof_1 ℝ Real.instIntCast (Mode.shift m)
                                                    let q89 : (Hy ℝ) := hintCast (Mode.shift n)
                                                    have q90 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (q89 * q41) q43
                                                    have q91 := @hintCast._proof_1 ℝ Real.instIntCast (Mode.shift n)
                                                    have q109 := @instAddHy._proof_1 ℤ Int.instAdd q38 (hnatCast q16)
                                                    have q129 := fun (q1 : ShelfModel.Stage) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1)
                                                      (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :); have q127 := (fun (q2 : ShelfModel.Sample → Stamp) (q3 : Rep q1 s q2) => have q125 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 q6 q4) =>
                                                      have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.m._proof_1 s q6) _ (@Transfer.Prog.models_push q1 _ _ _ _ q6 _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2
                                                      (@Transfer.Prog.models_empty q1) q3) q5) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q18 _ (fun i => Stamp.m (q2 i) (q4 i)) q21 q22 :);
                                                      have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 q18) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 * q18) _ (fun i =>
                                                      Nat.cast 2 * Stamp.m (q2 i) (q4 i)) (@Transfer.Prog.models_empty q1) q24 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ratioBill z s) _ (fun i => Stamp.m (q2 i)
                                                      (q4 i)) (@Transfer.Prog.models_empty q1) q22 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q37 _ (fun i => Nat.cast (Stamp.m (q2 i) (q4 i)))
                                                      (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q45 _ q46) :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast q37) _ q47 :);
                                                      have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q32 _ q40 _ (fun i => Int.cast (Nat.cast (Stamp.m (q2 i) (q4 i)))) (@Transfer.Prog.models_empty q1) q48 :);
                                                      have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q6 _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _
                                                      (@hnatCast._proof_1 ℝ Real.instNatCast q6) _ q59 :); have q123 := (fun (q7 : ShelfModel.Sample → StationField) (q8 : Rep q1 z.k q7) => have q26 := (Transfer.Prog.models_push _ (fun ρ =>
                                                      StationField) (fixed StationField) _ z.k _ q7 (@Transfer.Prog.models_empty q1) q8 :); have q121 := (fun (q9 : ShelfModel.Sample → Nat.Primes) (q10 : Rep q1 p q9) =>
                                                      have q27 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q9 q26 q10 :); have q28 := (@Transfer.Prog.rep_read q1 ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes)
                                                      (fun ρ => ℕ) (fun ρ => ⌈diffLog ρ.1.2.K ρ.2 / Real.log (Nat.cast ρ.2.val)⌉₊) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes
                                                      (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) (fixed ℕ) q19 (fun i => ⟨⟨PUnit.unit, q7 i⟩, q9 i⟩) q27 :);
                                                      have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q20 _ (fun i => ⌈diffLog (q7 i).K (q9 i) / Real.log (Nat.cast (q9 i).val)⌉₊) q25 q28 :);
                                                      have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat (2 * q18) q20) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q15 _ (fun i =>
                                                      Nat.cast 2 * Stamp.m (q2 i) (q4 i) * ⌈diffLog (q7 i).K (q9 i) / Real.log (Nat.cast (q9 i).val)⌉₊) (@Transfer.Prog.models_empty q1) q30 :); have q51 := (Transfer.Prog.models_push _
                                                      (fun ρ => Nat.Primes) hPrimes _ p _ q9 (@Transfer.Prog.models_empty q1) q10 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (HPrime.nat._proof_1 p) _ q51 :);
                                                      have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q9 i).val) (@Transfer.Prog.models_empty q1) q52 :); have q54 := (Transfer.Prog.models_push _
                                                      (fun ρ => ℝ) q32 _ (HPrime.num p) _ (fun i => Nat.cast (q9 i).val) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q50 _ q53) :);
                                                      have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (HPrime.num p)) _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q32 _ q41 _ (fun i => Real.log (Nat.cast
                                                      (q9 i).val)) q49 q55 :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q40 q41) _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ =>
                                                      ℝ) q32 _ q42 _ (fun i => Int.cast (Nat.cast (Stamp.m (q2 i) (q4 i))) * Real.log (Nat.cast (q9 i).val)) (@Transfer.Prog.models_empty q1) q57 :); have q61 := (Transfer.Prog.models_push _
                                                      (fun ρ => ℝ) q32 _ q43 _ (fun i => Nat.cast (q4 i)) q58 q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q32 _ (fare z p q37) _ (fun i => Int.cast (Nat.cast (Stamp.m (q2 i)
                                                      (q4 i))) * Real.log (Nat.cast (q9 i).val) / Nat.cast (q4 i)) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q44 _ q61) :);
                                                      have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt q15) _ q31 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q38 _ (fun i =>
                                                      Nat.cast (Nat.cast 2 * Stamp.m (q2 i) (q4 i) * ⌈diffLog (q7 i).K (q9 i) / Real.log (Nat.cast (q9 i).val)⌉₊)) (@Transfer.Prog.models_empty q1) q66 :);
                                                      have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast q38) _ q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q32 _ q63 _ (fun i => Int.cast
                                                      (Nat.cast (Nat.cast 2 * Stamp.m (q2 i) (q4 i) * ⌈diffLog (q7 i).K (q9 i) / Real.log (Nat.cast (q9 i).val)⌉₊))) (@Transfer.Prog.models_empty q1) q68 :);
                                                      have q70 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q32 _ q41 _ (fun i => Real.log (Nat.cast (q9 i).val)) q69 q55 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _
                                                      (@instMulHy._proof_1 ℝ Real.instMul q63 q41) _ q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q32 _ q64 _ (fun i => Int.cast (Nat.cast (Nat.cast 2 * Stamp.m (q2 i)
                                                      (q4 i) * ⌈diffLog (q7 i).K (q9 i) / Real.log (Nat.cast (q9 i).val)⌉₊)) * Real.log (Nat.cast (q9 i).val)) (@Transfer.Prog.models_empty q1) q71 :); have q73 := (Transfer.Prog.models_push _
                                                      (fun ρ => ℝ) q32 _ q43 _ (fun i => Nat.cast (q4 i)) q72 q60 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q32 _ (fare z p q38) _ (fun i => Int.cast (Nat.cast
                                                      (Nat.cast 2 * Stamp.m (q2 i) (q4 i) * ⌈diffLog (q7 i).K (q9 i) / Real.log (Nat.cast (q9 i).val)⌉₊)) * Real.log (Nat.cast (q9 i).val) / Nat.cast (q4 i)) q62
                                                      (Transfer.Prog.rep_read _ _ _ _ _ q65 _ q73) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q32 _ (toll z s p) _ (fun i => Int.cast (Nat.cast (Stamp.m (q2 i)
                                                      (q4 i))) * Real.log (Nat.cast (q9 i).val) / Nat.cast (q4 i) + Int.cast (Nat.cast (Nat.cast 2 * Stamp.m (q2 i) (q4 i) * ⌈diffLog (q7 i).K (q9 i) / Real.log (Nat.cast
                                                      (q9 i).val)⌉₊)) * Real.log (Nat.cast (q9 i).val) / Nat.cast (q4 i)) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q39 _ q74) :); have q119 := (fun
                                                      (q11 : ShelfModel.Sample → Gauge) (q12 : Rep q1 m q11) => have q79 := (Transfer.Prog.models_push _ (fun ρ => Gauge) (fixed Gauge) _ m _ q11 (@Transfer.Prog.models_empty q1) q12 :);
                                                      have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (Mode.shift._proof_1 m) _ q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (Mode.shift m) _ (fun i =>
                                                      (q11 i).shift) (@Transfer.Prog.models_empty q1) q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q32 _ q76 _ (fun i => Int.cast (q11 i).shift)
                                                      (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q78 _ q81) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q32 _ q41 _ (fun i => Real.log (Nat.cast
                                                      (q9 i).val)) q82 q55 :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q76 q41) _ q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q32 _
                                                      (q76 * q41) _ (fun i => Int.cast (q11 i).shift * Real.log (Nat.cast (q9 i).val)) (@Transfer.Prog.models_empty q1) q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ =>
                                                      ℝ) q32 _ q43 _ (fun i => Nat.cast (q4 i)) q85 q60 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q32 _ (fare z p (Mode.shift m)) _ (fun i => Int.cast (q11 i).shift * Real.log
                                                      (Nat.cast (q9 i).val) / Nat.cast (q4 i)) q75 (Transfer.Prog.rep_read _ _ _ _ _ q77 _ q86) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q32 _ q33 _ (fun i => Int.cast
                                                      (Nat.cast (Stamp.m (q2 i) (q4 i))) * Real.log (Nat.cast (q9 i).val) / Nat.cast (q4 i) + Int.cast (Nat.cast (Nat.cast 2 * Stamp.m (q2 i) (q4 i) * ⌈diffLog (q7 i).K (q9 i) / Real.log
                                                      (Nat.cast (q9 i).val)⌉₊)) * Real.log (Nat.cast (q9 i).val) / Nat.cast (q4 i) + Int.cast (q11 i).shift * Real.log (Nat.cast (q9 i).val) / Nat.cast (q4 i)) (@Transfer.Prog.models_empty q1)
                                                      (Transfer.Prog.rep_read _ _ _ _ _ q36 _ q87) :); have q117 := (fun (q13 : ShelfModel.Sample → Gauge) (q14 : Rep q1 n q13) => have q92 := (Transfer.Prog.models_push _ (fun ρ => Gauge)
                                                      (fixed Gauge) _ n _ q13 (@Transfer.Prog.models_empty q1) q14 :); have q93 := (Transfer.Prog.rep_read _ _ _ _ _ (Mode.shift._proof_1 n) _ q92 :); have q94 := (Transfer.Prog.models_push _
                                                      (fun ρ => ℤ) (fixed ℤ) _ (Mode.shift n) _ (fun i => (q13 i).shift) (@Transfer.Prog.models_empty q1) q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q32 _ q89 _ (fun i =>
                                                      Int.cast (q13 i).shift) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q91 _ q94) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q32 _ q41 _ (fun i =>
                                                      Real.log (Nat.cast (q9 i).val)) q95 q55 :); have q97 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q89 q41) _ q96 :); have q98 := (Transfer.Prog.models_push _
                                                      (fun ρ => ℝ) q32 _ (q89 * q41) _ (fun i => Int.cast (q13 i).shift * Real.log (Nat.cast (q9 i).val)) (@Transfer.Prog.models_empty q1) q97 :); have q99 := (Transfer.Prog.models_push _
                                                      (fun ρ => ℝ) q32 _ q43 _ (fun i => Nat.cast (q4 i)) q98 q60 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q32 _ (fare z p (Mode.shift n)) _ (fun i => Int.cast
                                                      (q13 i).shift * Real.log (Nat.cast (q9 i).val) / Nat.cast (q4 i)) q88 (Transfer.Prog.rep_read _ _ _ _ _ q90 _ q99) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q32 _ q34 _
                                                      (fun i => Int.cast (Nat.cast (Stamp.m (q2 i) (q4 i))) * Real.log (Nat.cast (q9 i).val) / Nat.cast (q4 i) + Int.cast (Nat.cast (Nat.cast 2 * Stamp.m (q2 i) (q4 i) * ⌈diffLog (q7 i).K
                                                      (q9 i) / Real.log (Nat.cast (q9 i).val)⌉₊)) * Real.log (Nat.cast (q9 i).val) / Nat.cast (q4 i) + Int.cast (q11 i).shift * Real.log (Nat.cast (q9 i).val) / Nat.cast (q4 i) - Int.cast
                                                      (q13 i).shift * Real.log (Nat.cast (q9 i).val) / Nat.cast (q4 i)) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q35 _ q100) :);
                                                      have q102 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q4 q101 q5 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q9 q102 q10 :);
                                                      have q104 := (Transfer.Prog.rep_read _ _ _ _ _ (step._proof_1 z p q34) _ q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16 _ (fun i => ⌈(Int.cast (Nat.cast
                                                      (Stamp.m (q2 i) (q4 i))) * Real.log (Nat.cast (q9 i).val) / Nat.cast (q4 i) + Int.cast (Nat.cast (Nat.cast 2 * Stamp.m (q2 i) (q4 i) * ⌈diffLog (q7 i).K (q9 i) / Real.log (Nat.cast
                                                      (q9 i).val)⌉₊)) * Real.log (Nat.cast (q9 i).val) / Nat.cast (q4 i) + Int.cast (q11 i).shift * Real.log (Nat.cast (q9 i).val) / Nat.cast (q4 i) - Int.cast (q13 i).shift * Real.log
                                                      (Nat.cast (q9 i).val) / Nat.cast (q4 i)) * Nat.cast (q4 i) / Real.log (Nat.cast (q9 i).val)⌉₊) q31 q104 :); have q106 := (Transfer.Prog.rep_read _ _ _ _ _
                                                      (@instAddHy._proof_1 ℕ instAddNat q15 q16) _ q105 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q17 _ (fun i => Nat.cast 2 * Stamp.m (q2 i) (q4 i) * ⌈diffLog
                                                      (q7 i).K (q9 i) / Real.log (Nat.cast (q9 i).val)⌉₊ + ⌈(Int.cast (Nat.cast (Stamp.m (q2 i) (q4 i))) * Real.log (Nat.cast (q9 i).val) / Nat.cast (q4 i) + Int.cast (Nat.cast
                                                      (Nat.cast 2 * Stamp.m (q2 i) (q4 i) * ⌈diffLog (q7 i).K (q9 i) / Real.log (Nat.cast (q9 i).val)⌉₊)) * Real.log (Nat.cast (q9 i).val) / Nat.cast (q4 i) + Int.cast (q11 i).shift * Real.log
                                                      (Nat.cast (q9 i).val) / Nat.cast (q4 i) - Int.cast (q13 i).shift * Real.log (Nat.cast (q9 i).val) / Nat.cast (q4 i)) * Nat.cast (q4 i) / Real.log (Nat.cast (q9 i).val)⌉₊)
                                                      (@Transfer.Prog.models_empty q1) q106 :); have q108 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt q17) _ q107 :);
                                                      have q110 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt q16) _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ q16 _ _
                                                      (@Transfer.Prog.models_empty q1) q104) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast q16) _ (fun i => Nat.cast ⌈(Int.cast (Nat.cast (Stamp.m (q2 i)
                                                      (q4 i))) * Real.log (Nat.cast (q9 i).val) / Nat.cast (q4 i) + Int.cast (Nat.cast (Nat.cast 2 * Stamp.m (q2 i) (q4 i) * ⌈diffLog (q7 i).K (q9 i) / Real.log (Nat.cast
                                                      (q9 i).val)⌉₊)) * Real.log (Nat.cast (q9 i).val) / Nat.cast (q4 i) + Int.cast (q11 i).shift * Real.log (Nat.cast (q9 i).val) / Nat.cast (q4 i) - Int.cast (q13 i).shift * Real.log
                                                      (Nat.cast (q9 i).val) / Nat.cast (q4 i)) * Nat.cast (q4 i) / Real.log (Nat.cast (q9 i).val)⌉₊) q67 q110 :); have q112 := (Transfer.tr_eq _ _ (hnatCast q17) _ _ _ q108
                                                      (Transfer.Prog.rep_read _ _ _ _ _ q109 _ q111) :); have q115 := (fun (q113 : ShelfModel.Sample) => @q0 (q2 q113) (q4 q113) (q7 q113) (q9 q113) (q11 q113) (q13 q113) :);
                                                      (Transfer.doneBase q1 _ (Transfer.finish _ _ q112 q115) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gauge) q117 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                      (@Transfer.tr_std q1 Type Gauge) q119 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q121 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
                                                      (Type 1) StationField) q123 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q125 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q127 :)
                                                    exact Transfer.doneClose _ _ q129); clear s p m n hs hp hm hn; intro s capture capture p m n); simp, z.load_add]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Hy ℤ) := hnatCast (gapBill z s p n m)
   let q3 := load z (hnatCast (sepBill z s p)) + load z q2
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Scale.v z.sharp
   have q8 := @Iff.mp _ (¬Tropic.Cmp q6 q7 (hnatCast z.T) (Tropic.Step.one q6)) (@Iff.refl _) (@And.left _ _ (@Settings.bounds _))
   have q10 := fun (q4 : (Tropic.Good q6 false false (hnatCast z.T ^ 4) :)) => have q9 := (@Iff.mp (Tropic.Good q6 false false (hnatCast z.T ^ 4) :) (Tropic.Good q6 false false (hnatCast z.T))
     (@Tropic.Step.pow_zero_link q6 _ _ 3 rfl) q4 :); (Tropic.Step.cmp_z _ _ _ _ q8 q9 :)
   let q11 : (Hy ℝ) := hnatCast z.n
   let q12 := Tropic.Op.inv q6 q11
   let q13 : (Hy ℝ) := hintCast (hnatCast (sepBill z s p))
   let q14 := HPrime.log p
   let q15 := q13 * q14
   let q16 := q15 / q11
   let q17 := q14 / q11
   let q18 := toll z s p + fare z p (Mode.shift m) - fare z p (Mode.shift n)
   let q19 := max q18 0
   let q20 := Tropic.Step.zero q6
   let q21 := Tropic.Op.sub q6 q19 q20
   let q22 : (Hy ℝ) := hintCast q2
   let q23 := q22 * q14
   let q24 := q23 / q11
   let q25 := q19 + q17
   let q26 := Tropic.Op.sub q6 q24 q25
   let q27 := q22 / q11
   have q28 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q29 := Tropic.Op.inv q6 2
   let q30 : (Hy ℝ) := hintCast (hnatCast (ratioBill z s))
   let q31 := q30 * q14
   let q32 := q31 / q11
   let q33 : (Hy ℝ) := hintCast (Mode.shift m)
   let q34 : (Hy ℝ) := hintCast (Mode.shift n)
   let q35 : (Tropic.Basis q6) := { base := 45, env := Tropic.fork q6 19 (Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => hnatCast z.T ^ 4) fun h => q11) (Tropic.fork q6 2 (fun h => Tropic.Step.one q6)
                                      (Tropic.fork q6 3 (fun h => q12) fun h => q13))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => q13 / q11) fun h => q3) (Tropic.fork q6 7 (fun h => q14) (Tropic.fork q6 8 (fun h => q15) fun h => q16))))
                                      (Tropic.fork q6 14 (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => hnatCast z.T) fun h => q17) (Tropic.fork q6 12 (fun h => q21) (Tropic.fork q6 13 (fun h => q26) fun h => q27))) (Tropic.fork q6 16
                                      (Tropic.fork q6 15 (fun h => 1 / 2) fun h => q29) (Tropic.fork q6 17 (fun h => Tropic.Op.sub q6 (1 / 2) q14) (Tropic.fork q6 18 (fun h => q32) fun h => fare z p (hnatCast (ratioBill z s)) + fare z p
                                      (hnatCast (sepBill z s p))))))) (Tropic.fork q6 29 (Tropic.fork q6 24 (Tropic.fork q6 21 (Tropic.fork q6 20 (fun h => q33 * q14 / q11) fun h => toll z s p + fare z p (Mode.shift m)) (Tropic.fork q6 22
     (fun h => q18) (Tropic.fork q6 23 (fun h => q34 * q14 / q11) fun h => Tropic.Op.sub q6 q19 q18))) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q19) fun h => q20) (Tropic.fork q6 27 (fun h => Tropic.Op.sub q6 (Slot.t s) (q30 / q11))
     (Tropic.fork q6 28 (fun h => q30 / q11) fun h => Slot.t s)))) (Tropic.fork q6 34 (Tropic.fork q6 31 (Tropic.fork q6 30 (fun h => q33) fun h => q33 / q11) (Tropic.fork q6 32 (fun h => q33 * q14) (Tropic.fork q6 33 (fun h => q34)
     fun h => q34 / q11))) (Tropic.fork q6 37 (Tropic.fork q6 35 (fun h => q34 * q14) (Tropic.fork q6 36 (fun h => q25) fun h => q24)) (Tropic.fork q6 38 (fun h => q22) (Tropic.fork q6 39 (fun h => q23) fun h =>
     Tropic.Op.sub q6 q18 q24))))) }
   have q36 := Tropic.spot_intro q6 q35 2 (Tropic.Step.one q6) 45 rfl rfl
   have q37 := Tropic.Mag.ofUnit _ _ q7 _ (Tropic.Mag.ofOne _ _ _ q36)
   have q38 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q11 (hnatCast z.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds _))
   have q39 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q6 q35 1 q11 45 rfl rfl) _ _ (Tropic.spot_intro q6 q35 3 q12 45 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q38)
   have q40 := Tropic.Mag.ofUnit _ _ q7 _ (Tropic.Mag.negUnit _ _ _ q39)
   let q42 := Tropic.Step.two q6
   have q43 := Tropic.Lin.ofZero _ _ false q3 _ (@Tropic.Lin.rzNeg q6 q35 _ (@Tropic.Lin.radd q6 q35 _ _ (@Tropic.spot_intro q6 q35 5 _ 45 rfl rfl) q27 _ (@Tropic.spot_intro q6 q35 14 q27 45 rfl rfl) q3 _
     (Tropic.spot_intro q6 q35 6 q3 45 rfl rfl) rfl))
   have q45 := @Iff.mp _ (¬Tropic.Cmp q6 q42 (Scale.v z.G) (Tropic.Step.one q6)) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
   have q46 := Tropic.Step.cmp_link q6 q7 (Scale.v z.G) (Tropic.Step.one q6) (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q45)
   let q47 := Scale.v (d z)
   have q67 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q6 (Tropic.Step.one q6) 2) (Tropic.Op.oneRow q6)
   have q68 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q35 15 (1 / 2) 45 rfl rfl) _ _ (Tropic.spot_intro q6 q35 16 q29 45 rfl rfl) _ _ q67
   have q69 := Tropic.Lin.rzPlus _ _ _ q68 _ (@Tropic.Lin.radd q6 q35 _ _ (@Tropic.spot_intro q6 q35 17 _ 45 rfl rfl) q14 _ (Tropic.spot_intro q6 q35 7 q14 45 rfl rfl) _ _ (Tropic.spot_intro q6 q35 15 (1 / 2) 45 rfl rfl)
     (@Tropic.Op.subRow q6 _ q14))
   have q71 := Tropic.spot_intro q6 q35 17 (Tropic.Op.sub q6 (1 / 2) q14) 45 rfl rfl
   have q72 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (1 / 2) q14)) (Tropic.Op.leSub q6 (1 / 2) q14) (And.left (HPrime.log_bounds p))
   have q75 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q6 2)
   have q77 := fun (q66 : ¬Tropic.Promo q6 true q29 q14) => have q70 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q35 7 q14 45 rfl rfl) q66 :); have q73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 7))) q70 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) (Tropic.Lin.ofGood _ _ _ q29 _ _ _ q71 q72) :); have q74 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q29 _ q69) _ q73 :);
     (Tropic.Lin.finish q6 q35 true q29 true (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.spot_intro q6 q35 16 q29 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 15)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 16)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 17)) (Tropic.Pack.spot (Nat.pow 45 7))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 45 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))))) q74 0 (@Tropic.checked q6 q35 _ 45 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q75) :)
   have q78 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q77)
   have q81 := fun (q79 : Tropic.Good q6 false false q29) => Tropic.Op.scalePos _ _ _ _ q75 (Tropic.Step.of_zero _ _ true q79)
   have q87 := fun (q85 : Tropic.Good q6 false false q12) => Tropic.Step.cmp_z _ _ _ _ q38 (@Iff.mp _ _ (@Tropic.Step.inv_good q6 q11 q12 rfl _ _) q85)
   have q92 := Tropic.Mag.ofUnit _ _ q7 _ (@Tropic.Mag.negUnit q6 q35 _ (@Tropic.Mag.ofPow q6 q35 _ _ (@Tropic.spot_intro q6 q35 10 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q6 q35 0 _ 45 rfl rfl) 4 rfl (@Tropic.Step.cmp_z q6 q7 _ _ q8)))
   have q93 := Tropic.Step.prod_nz q6 q14 q12 q17 (Tropic.Op.divRow q6 q14 q11) (Tropic.Step.cmp_link _ q42 _ _ q78 q81) q87
   have q94 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q35 7 q14 45 rfl rfl) _ _ (Tropic.spot_intro q6 q35 3 q12 45 rfl rfl) _ _ (Tropic.spot_intro q6 q35 11 q17 45 rfl rfl) (Tropic.Op.divRow q6 q14 q11) q93
   have q95 := Tropic.spot_intro q6 q35 10 (hnatCast z.T) 45 rfl rfl
   have q96 := Tropic.Mag.strong _ _ q7 _ _ _ q36 _ _ q95 q8 q46
   have q97 := Tropic.Mag.ofUnit _ _ q7 _ q94
   have q98 := Tropic.Mag.times _ _ _ _ q96 4
   have q99 := Tropic.Mag.plus _ _ _ _ q92 _ (Tropic.Mag.plus _ _ _ _ q97 _ q98)
   have q101 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q35 _ (@Tropic.Lin.radd q6 q35 q32 _ (@Tropic.spot_intro q6 q35 18 q32 45 rfl rfl) q16 _ (Tropic.spot_intro q6 q35 9 q16 45 rfl rfl) _ _
     (@Tropic.spot_intro q6 q35 19 _ 45 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q6 q35 _ (@Tropic.Lin.radd q6 q35 _ _ (@Tropic.spot_intro q6 q35 19 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q6 q35 20 _ 45 rfl rfl) _ _
     (@Tropic.spot_intro q6 q35 21 _ 45 rfl rfl) rfl))
   have q102 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q35 12 q21 45 rfl rfl) _ _ (Tropic.spot_intro q6 q35 26 q20 45 rfl rfl) _ _ (Tropic.spot_intro q6 q35 25 q19 45 rfl rfl) (Tropic.Op.subRow q6 q19 q20)
   have q103 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q35 _ (@Tropic.Lin.radd q6 q35 _ _ (@Tropic.spot_intro q6 q35 24 _ 45 rfl rfl) q18 _ (@Tropic.spot_intro q6 q35 22 q18 45 rfl rfl) q19 _
     (@Tropic.spot_intro q6 q35 25 q19 45 rfl rfl) (@Tropic.Op.subRow q6 q19 q18))) _ q102
   have q104 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q35 q18 _ (@Tropic.spot_intro q6 q35 22 q18 45 rfl rfl) _ _ (@Tropic.spot_intro q6 q35 23 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q6 q35 21 _ 45 rfl rfl)
     (@Tropic.Op.subRow q6 _ _)) _ q103
   have q105 := Tropic.Lin.ofZero _ _ true q16 _ (Tropic.Lin.rzPlus _ _ _ q101 _ q104)
   have q106 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q20)
   have q107 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q6 q35 26 q20 45 rfl rfl) q106
   have q110 := Tropic.spot_intro q6 q35 29 (Slot.t s) 45 rfl rfl
   have q113 := fun (q111 : ¬Tropic.Good q6 true false q12) => @Iff.mp (q11 > 0) (¬Tropic.Good q6 true true q11) (Tropic.Op.ltNot q6 q20 q11) (@And.left _ _ (@Settings.on_n _)) (@Iff.mp _ _ (@Tropic.Step.inv_good q6 q11 q12 rfl _ _)
     (@Tropic.Step.sign_cover q6 q12 q111))
   have q116 := Tropic.spot_intro q6 q35 27 (Tropic.Op.sub q6 (Slot.t s) (q30 / q11)) 45 rfl rfl
   have q117 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Slot.t s) (q30 / q11))) (@Tropic.Op.leSub q6 _ _) (@And.left _ _ (@ratioBill_load z s))
   have q118 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q116 q117
   have q122 := fun (q109 : ¬Tropic.Good q6 true false q30) => have q114 := (Tropic.Step.prod_sign _ q30 _ (q30 / q11) (Tropic.Op.divRow q6 q30 q11) true _ (Tropic.Step.sign_cover _ _ q109) (Classical.byContradiction q113) :);
     have q115 := (Tropic.Lin.ofGood _ _ _ (Slot.t s) true _ _ (@Tropic.spot_intro q6 q35 28 _ 45 rfl rfl) q114 :); have q119 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 28))) q115 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 27))) q118 :); have q120 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q35 _ _ _ (@Tropic.Lin.radd q6 q35 _ _ (@Tropic.spot_intro q6 q35 27 _ 45 rfl rfl) _ _
     (@Tropic.spot_intro q6 q35 28 _ 45 rfl rfl) _ _ q110 (@Tropic.Op.subRow q6 _ _))) _ q119 :);
     (Tropic.Lin.finish q6 q35 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 45 29)) q110 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 27)) (Tropic.Pack.spot (Nat.pow 45 28))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 45 29)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 27))))) q120 0 (@Tropic.checked q6 q35 _ 45 rfl rfl) (@Iff.mp _ _
     (@Tropic.Op.ltNot q6 q20 _) (@Slot.t_pos s)) :)
   have q125 := fun (q123 : ¬Tropic.Good q6 true false q14) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q77) (Tropic.Step.sign_cover _ _ q123)
   have q126 := Tropic.Step.prod_sign q6 q30 q14 q31 rfl false false (Classical.byContradiction q122) (Classical.byContradiction q125)
   have q127 := Tropic.Step.prod_sign q6 q31 q12 q32 (Tropic.Op.divRow q6 q31 q11) false false q126 (Classical.byContradiction q113)
   have q128 := fun (q108 : Tropic.Promo q6 false q16 q32) => Tropic.Step.promo_sign _ _ _ _ q108 q127
   have q129 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q35 18 q32 45 rfl rfl) q128
   have q130 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 26))) q107 (Tropic.Pack.spot (Nat.pow 45 18)) q129
   have q140 := Tropic.spot_intro q6 q35 32 (q33 * q14) 45 rfl rfl
   have q162 := Tropic.spot_intro q6 q35 35 (q34 * q14) 45 rfl rfl
   have q176 := Tropic.Lin.ofGood _ _ true q16 false _ _ (@Tropic.spot_intro q6 q35 24 _ 45 rfl rfl) (Tropic.Op.maxX q6 q18 q20)
   have q180 := Tropic.Step.prod_sign q6 q13 q14 q15 rfl false false (@And.left _ _ (@sepBill_le z s p)) (Classical.byContradiction q125)
   have q181 := Tropic.Step.prod_sign q6 q15 q12 q16 (Tropic.Op.divRow q6 q15 q11) false false q180 (Classical.byContradiction q113)
   have q189 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q35 _ (@Tropic.Lin.radd q6 q35 q19 _ (Tropic.spot_intro q6 q35 25 q19 45 rfl rfl) q17 _ (Tropic.spot_intro q6 q35 11 q17 45 rfl rfl) q25 _
     (@Tropic.spot_intro q6 q35 36 q25 45 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q6 q35 _ (@Tropic.Lin.radd q6 q35 q26 _ (Tropic.spot_intro q6 q35 13 q26 45 rfl rfl) q25 _ (@Tropic.spot_intro q6 q35 36 q25 45 rfl rfl) q24 _
     (@Tropic.spot_intro q6 q35 37 q24 45 rfl rfl) (@Tropic.Op.subRow q6 q24 q25)))
   have q190 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q35 _ q102) _ q189
   have q191 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q20)
   have q192 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q6 q35 26 q20 45 rfl rfl) q191
   have q193 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q21 _ q190) (Tropic.Pack.spot (Nat.pow 45 26)) q192
   have q215 := Tropic.Step.prod_sign q6 q14 q12 q17 (Tropic.Op.divRow q6 q14 q11) false false (Classical.byContradiction q125) (Classical.byContradiction q113)
   have q216 := Tropic.Lin.ofGood _ _ _ q21 false _ _ (Tropic.spot_intro q6 q35 11 q17 45 rfl rfl) q215
   have q228 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 q35 _ (@Tropic.Lin.radd q6 q35 _ _ (@Tropic.spot_intro q6 q35 40 _ 45 rfl rfl) q24 _ (Tropic.spot_intro q6 q35 37 q24 45 rfl rfl) q18 _
     (@Tropic.spot_intro q6 q35 22 q18 45 rfl rfl) (@Tropic.Op.subRow q6 q18 q24)) _ (@Tropic.Lin.radd q6 q35 _ _ (@Tropic.spot_intro q6 q35 24 _ 45 rfl rfl) q18 _ (@Tropic.spot_intro q6 q35 22 q18 45 rfl rfl) q19 _
     (Tropic.spot_intro q6 q35 25 q19 45 rfl rfl) (@Tropic.Op.subRow q6 q19 q18))) _ (@Tropic.Lin.rzPlus q6 q35 _ (@Tropic.Lin.radd q6 q35 q19 _ (Tropic.spot_intro q6 q35 25 q19 45 rfl rfl) q17 _
     (Tropic.spot_intro q6 q35 11 q17 45 rfl rfl) q25 _ (@Tropic.spot_intro q6 q35 36 q25 45 rfl rfl) rfl) _ (@Tropic.Lin.radd q6 q35 q26 _ (Tropic.spot_intro q6 q35 13 q26 45 rfl rfl) q25 _
     (@Tropic.spot_intro q6 q35 36 q25 45 rfl rfl) q24 _ (Tropic.spot_intro q6 q35 37 q24 45 rfl rfl) (@Tropic.Op.subRow q6 q24 q25)))
   let q229 := fare z p q2
   have q230 := @Iff.mp (q18 ≤ q229) (Tropic.Good q6 true true (Tropic.Op.sub q6 q18 q24)) (Tropic.Op.leSub q6 q18 q24) (@And.left _ _ (@And.right _ _ (@gapBill_fare z s p n m)))
   have q231 := Tropic.Lin.ofGood _ _ _ q26 _ _ _ (@Tropic.spot_intro q6 q35 40 _ 45 rfl rfl) q230
   have q232 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q26 _ q228) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 40))) q231
   have q241 := @Iff.mp (q229 ≤ q25) (Tropic.Good q6 true true q26) (Tropic.Op.leSub q6 q24 q25) (@And.right _ _ (@And.right _ _ (@gapBill_fare z s p n m)))
   have q250 := Tropic.spot_intro q6 q35 0 ((hnatCast z.T ^ 4 : (NSA.Obj.El (fixed ℝ))) :) 45 rfl rfl
   have q251 := Tropic.checked q6 q35 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 45 2)) 5) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 1)) (Tropic.Pack.spot (Nat.pow 45 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 4))
     (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 4)) (Tropic.Pack.spot (Nat.pow 45 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 8)) (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 9)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 45 10)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 7)) (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 11)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2)))) 4))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 45 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 45 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 13))))))))) 45 rfl rfl
   have q253 := fun (q1 : ¬Scale.Mod (d z) q3) => have q48 := (Tropic.Step.cmp_z q6 q47 q3 (Tropic.Step.one q6) q1 :); have q52 := (fun (q44 : Tropic.Cmp q6 q42 q3 q27) => have q49 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q35 14 q27 45 rfl rfl) _ _ q36 (mod_gapBill _ hs hp hn hm) (Tropic.Step.cmp_link _ _ _ _ q44 q48) (Tropic.Mag.rootMark q6 q47) :); have q50 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q35 6 q3 45 rfl rfl) _ _ (Tropic.spot_intro q6 q35 14 q27 45 rfl rfl) q44 q48 (Tropic.Mag.twoMark q6 q47) :); have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ q36 _ _
     (Tropic.spot_intro q6 q35 6 q3 45 rfl rfl) q1 q46 _ (Tropic.Mag.plus _ _ _ _ q49 _ q50) (@Tropic.checked q6 q35 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ q51 :) :); have q53 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q6 q35 14 q27 45 rfl rfl) q52 :); have q57 := (fun (q41 : ¬Tropic.Cmp q6 q42 q3 (q13 / q11)) => have q54 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q6 q35 5 _ 45 rfl rfl) q41 :);
     have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 5)) q54 (Tropic.Pack.spot (Nat.pow 45 14)) q53 :); (Tropic.Lin.finish q6 q35 false q3 false (Tropic.Pack.spot (Nat.pow 45 6)) (Tropic.spot_intro q6 q35 6 q3 45 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 5)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6))))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 45 5)) (Tropic.Pack.spot (Nat.pow 45 14)))) (Tropic.Lin.plus _ _ _ _ _ q43 _ q55) 0 (@Tropic.checked q6 q35 _ 45 rfl rfl) q48 :) :); have q58 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q57) q48 :);
     have q59 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q35 4 q13 45 rfl rfl) _ _ (Tropic.spot_intro q6 q35 3 q12 45 rfl rfl) _ _ (@Tropic.spot_intro q6 q35 5 _ 45 rfl rfl) (Tropic.Op.divRow q6 q13 q11) q58 :);
     have q60 := (Tropic.Mag.ofUnit _ _ q7 _ q59 :); have q61 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q37 5) _ (Tropic.Mag.plus _ _ _ _ q40 _ q60) :); have q62 := (Tropic.Mag.strong _ _ q7 _ _ _ q36 _ _
     (Tropic.spot_intro q6 q35 6 q3 45 rfl rfl) q1 q46 :); have q65 := (fun (q63 : Tropic.Good q6 false false q13) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q57) q48 (@Tropic.Step.prod_left q6 q13 q12 _
     (Tropic.Op.divRow q6 q13 q11) q63) :); have q82 := (Tropic.Step.prod_nz q6 q13 q14 q15 rfl q65 (Tropic.Step.cmp_link _ q42 _ _ q78 q81) :); have q83 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q35 4 q13 45 rfl rfl) _ _
     (Tropic.spot_intro q6 q35 7 q14 45 rfl rfl) _ _ (Tropic.spot_intro q6 q35 8 q15 45 rfl rfl) rfl q82 :); have q84 := (Tropic.Mag.ofUnit _ _ q7 _ (Tropic.Mag.negUnit _ _ _ q83) :); have q88 := (Tropic.Step.prod_nz _ q15 _ q16
     (Tropic.Op.divRow q6 q15 q11) q82 q87 :); have q89 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q35 8 q15 45 rfl rfl) _ _ (Tropic.spot_intro q6 q35 3 q12 45 rfl rfl) _ _ (Tropic.spot_intro q6 q35 9 q16 45 rfl rfl)
     (Tropic.Op.divRow q6 q15 q11) q88 :); have q90 := (Tropic.Mag.ofUnit _ _ q7 _ (Tropic.Mag.negUnit _ _ _ q89) :); have q91 := (Tropic.Mag.plus _ _ _ _ q62 _ (Tropic.Mag.plus _ _ _ _ q84 _ q90) :);
     have q145 := (Tropic.Mag.ofUnit _ _ q47 _ (Tropic.Mag.negUnit _ _ _ q89) :); have q151 := (fun (q131 : Tropic.Promo q6 false q16 (q33 * q14 / q11)) => have q134 := (fun (q132 : Tropic.Good q6 false false q33) =>
     Tropic.Step.cmp_link _ q42 _ _ (@Tropic.Step.promo_cmp q6 q16 _ _ q131) q88 (@Tropic.Step.prod_left q6 _ q12 _ (@Tropic.Op.divRow q6 _ q11) (@Tropic.Step.prod_left q6 q33 q14 _ rfl q132)) :);
     have q135 := (Tropic.Step.prod_nz q6 q33 q12 (q33 / q11) (Tropic.Op.divRow q6 q33 q11) q134 q87 :); have q136 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q35 30 q33 45 rfl rfl) _ _ (Tropic.spot_intro q6 q35 3 q12 45 rfl rfl) _ _
     (@Tropic.spot_intro q6 q35 31 _ 45 rfl rfl) (Tropic.Op.divRow q6 q33 q11) q135 :); have q137 := (Tropic.Mag.ofUnit _ _ q47 _ (Tropic.Mag.negUnit _ _ _ q136) :); have q138 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q6 q35 q47 _ q59) _ q137 :); have q139 := (Tropic.Mag.plus _ _ _ _ q138 _ (@Tropic.Mag.plus q6 q35 q47 _ (@Tropic.Mag.weak q6 q35 q47 q47 _ _ (@Tropic.spot_intro q6 q35 31 _ 45 rfl rfl) _ _ q36 hm q135
     (Tropic.Mag.rootMark q6 q47)) _ (@Tropic.Mag.ofUnit q6 q35 q47 _ (Tropic.Mag.negUnit _ _ _ q83))) :); have q143 := (fun (q141 : Tropic.Good q6 false false (q33 * q14)) => Tropic.Step.cmp_link _ q42 _ _
     (@Tropic.Step.promo_cmp q6 q16 _ _ q131) q88 (@Tropic.Step.prod_left q6 _ q12 _ (@Tropic.Op.divRow q6 _ q11) q141) :); have q144 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q35 30 q33 45 rfl rfl) _ _
     (Tropic.spot_intro q6 q35 7 q14 45 rfl rfl) _ _ q140 rfl q143 :); have q146 := (Tropic.Mag.ofUnit _ _ q47 _ q144 :); have q147 := (Tropic.Mag.ofUnit _ _ q47 _ (@Tropic.Mag.ofMul q6 q35 _ _ q140 q12 _
     (Tropic.spot_intro q6 q35 3 q12 45 rfl rfl) _ _ (@Tropic.spot_intro q6 q35 20 _ 45 rfl rfl) (@Tropic.Op.divRow q6 _ q11) (@Tropic.Step.cmp_link q6 q42 q16 _ (@Tropic.Step.promo_cmp q6 q16 _ _ q131) q88)) :);
     have q148 := (Tropic.Mag.plus _ _ _ _ q147 _ (@Tropic.Mag.plus q6 q35 q47 _ (@Tropic.Mag.weak q6 q35 q47 q42 q3 _ (Tropic.spot_intro q6 q35 6 q3 45 rfl rfl) _ _ (@Tropic.spot_intro q6 q35 5 _ 45 rfl rfl)
     (Classical.byContradiction q57) q48 (Tropic.Mag.twoMark q6 q47)) _ (@Tropic.Mag.weak q6 q35 q47 q42 q16 _ (Tropic.spot_intro q6 q35 9 q16 45 rfl rfl) _ _ (@Tropic.spot_intro q6 q35 20 _ 45 rfl rfl)
     (@Tropic.Step.promo_cmp q6 q16 _ _ q131) q88 (Tropic.Mag.twoMark q6 q47))) :); have q149 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q145 _ q146) _ q148 :); have q150 := (Tropic.Mag.forceOut _ _ _ _ _ _ q36 _ _
     (Tropic.spot_intro q6 q35 6 q3 45 rfl rfl) q1 q46 _ (Tropic.Mag.plus _ _ _ _ q139 _ q149) (@Tropic.checked q6 q35 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ q150 :) :); have q152 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (@Tropic.spot_intro q6 q35 20 _ 45 rfl rfl) q151 :); have q172 := (fun (q153 : Tropic.Promo q6 true q16 (q34 * q14 / q11)) => have q156 := (fun (q154 : Tropic.Good q6 false false q34) => Tropic.Step.cmp_link _ q42 _ _
     (@Tropic.Step.promo_cmp q6 q16 _ _ q153) q88 (@Tropic.Step.prod_left q6 _ q12 _ (@Tropic.Op.divRow q6 _ q11) (@Tropic.Step.prod_left q6 q34 q14 _ rfl q154)) :); have q157 := (Tropic.Step.prod_nz q6 q34 q12 (q34 / q11)
     (Tropic.Op.divRow q6 q34 q11) q156 q87 :); have q158 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q35 33 q34 45 rfl rfl) _ _ (Tropic.spot_intro q6 q35 3 q12 45 rfl rfl) _ _ (@Tropic.spot_intro q6 q35 34 _ 45 rfl rfl)
     (Tropic.Op.divRow q6 q34 q11) q157 :); have q159 := (Tropic.Mag.ofUnit _ _ q47 _ (Tropic.Mag.negUnit _ _ _ q158) :); have q160 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q35 q47 _ q59) _ q159 :);
     have q161 := (Tropic.Mag.plus _ _ _ _ q160 _ (@Tropic.Mag.plus q6 q35 q47 _ (@Tropic.Mag.weak q6 q35 q47 q47 _ _ (@Tropic.spot_intro q6 q35 34 _ 45 rfl rfl) _ _ q36 hn q157 (Tropic.Mag.rootMark q6 q47)) _
     (@Tropic.Mag.ofUnit q6 q35 q47 _ (Tropic.Mag.negUnit _ _ _ q83))) :); have q165 := (fun (q163 : Tropic.Good q6 false false (q34 * q14)) => Tropic.Step.cmp_link _ q42 _ _ (@Tropic.Step.promo_cmp q6 q16 _ _ q153) q88
     (@Tropic.Step.prod_left q6 _ q12 _ (@Tropic.Op.divRow q6 _ q11) q163) :); have q166 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q35 33 q34 45 rfl rfl) _ _ (Tropic.spot_intro q6 q35 7 q14 45 rfl rfl) _ _ q162 rfl q165 :);
     have q167 := (Tropic.Mag.ofUnit _ _ q47 _ q166 :); have q168 := (Tropic.Mag.ofUnit _ _ q47 _ (@Tropic.Mag.ofMul q6 q35 _ _ q162 q12 _ (Tropic.spot_intro q6 q35 3 q12 45 rfl rfl) _ _ (@Tropic.spot_intro q6 q35 23 _ 45 rfl rfl)
     (@Tropic.Op.divRow q6 _ q11) (@Tropic.Step.cmp_link q6 q42 q16 _ (@Tropic.Step.promo_cmp q6 q16 _ _ q153) q88)) :); have q169 := (Tropic.Mag.plus _ _ _ _ q168 _ (@Tropic.Mag.plus q6 q35 q47 _ (@Tropic.Mag.weak q6 q35 q47 q42 q3 _
     (Tropic.spot_intro q6 q35 6 q3 45 rfl rfl) _ _ (@Tropic.spot_intro q6 q35 5 _ 45 rfl rfl) (Classical.byContradiction q57) q48 (Tropic.Mag.twoMark q6 q47)) _ (@Tropic.Mag.weak q6 q35 q47 q42 q16 _
     (Tropic.spot_intro q6 q35 9 q16 45 rfl rfl) _ _ (@Tropic.spot_intro q6 q35 23 _ 45 rfl rfl) (@Tropic.Step.promo_cmp q6 q16 _ _ q153) q88 (Tropic.Mag.twoMark q6 q47))) :); have q170 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q145 _ q167) _ q169 :); have q171 := (Tropic.Mag.forceOut _ _ _ _ _ _ q36 _ _ (Tropic.spot_intro q6 q35 6 q3 45 rfl rfl) q1 q46 _ (Tropic.Mag.plus _ _ _ _ q161 _ q170) (@Tropic.checked q6 q35 _ 45 rfl rfl) :);
     (Tropic.Mag.finish _ _ q171 :) :); have q173 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q6 q35 23 _ 45 rfl rfl) q172 :); have q174 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 20)) q152 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 23))) q173 :); have q183 := (fun (q179 : Tropic.Good q6 true true q16) => Tropic.Step.prod_nz _ q15 _ _ (Tropic.Op.divRow q6 q15 q11) q82 q87 (Tropic.Step.sign_zero _ _ q181 q179) :); have q185 := (fun
     (q100 : ¬Tropic.Cmp q6 q42 q16 q21) => have q175 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q35 12 q21 45 rfl rfl) q100 :); have q177 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 24)) q176
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12))) q175 :); have q178 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q105 _ q130) _ (Tropic.Lin.plus _ _ _ _ _ q174 _ q177) :); (Tropic.Lin.finish q6 q35 true q16 true
     (Tropic.Pack.spot (Nat.pow 45 9)) (Tropic.spot_intro q6 q35 9 q16 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 19))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 19)) (Tropic.Pack.spot (Nat.pow 45 20)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 22)) (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 21)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 24)) (Tropic.Pack.spot (Nat.pow 45 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 12)) (Tropic.Pack.spot (Nat.pow 45 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 26)))
     (Tropic.Pack.spot (Nat.pow 45 18)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 24)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 12)))))) q178 0 (@Tropic.checked q6 q35 _ 45 rfl rfl) q183 :) :); have q186 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q35 9 q16 45 rfl rfl) _ _ (Tropic.spot_intro q6 q35 12 q21 45 rfl rfl)
     (Classical.byContradiction q185) q88 (Tropic.Mag.twoMark q6 q7) :); have q187 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q35 q7 q42 q3 _ (Tropic.spot_intro q6 q35 6 q3 45 rfl rfl) _ _ (@Tropic.spot_intro q6 q35 5 _ 45 rfl rfl)
     (Classical.byContradiction q57) q48 (@Tropic.Mag.twoMark q6 q7)) _ q186 :); have q196 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q185) q88 :); have q213 := (fun (q194 : Tropic.Cmp q6 q42 q21 q24) => have q198 := (fun
     (q195 : Tropic.Good q6 false false q22) => have q197 := (Tropic.Step.prod_left q6 q23 q12 q24 (Tropic.Op.divRow q6 q23 q11) (Tropic.Step.prod_left q6 q22 q14 q23 rfl q195) :); (Tropic.Step.cmp_link _ _ _ _ q194 q196 q197 :) :);
     have q199 := (Tropic.Step.prod_nz q6 q22 q12 q27 (Tropic.Op.divRow q6 q22 q11) q198 q87 :); have q200 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q35 38 q22 45 rfl rfl) _ _ (Tropic.spot_intro q6 q35 3 q12 45 rfl rfl) _ _
     (Tropic.spot_intro q6 q35 14 q27 45 rfl rfl) (Tropic.Op.divRow q6 q22 q11) q199 :); have q201 := (Tropic.Mag.ofUnit _ _ q47 _ (Tropic.Mag.negUnit _ _ _ q200) :); have q202 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q6 q35 q47 _ q59) _ q201 :); have q203 := (Tropic.Mag.plus _ _ _ _ q202 _ (@Tropic.Mag.plus q6 q35 q47 _ (@Tropic.Mag.weak q6 q35 q47 q47 q27 _ (Tropic.spot_intro q6 q35 14 q27 45 rfl rfl) _ _ q36
     (mod_gapBill _ hs hp hn hm) q199 (Tropic.Mag.rootMark q6 q47)) _ (@Tropic.Mag.plus q6 q35 q47 _ (@Tropic.Mag.ofUnit q6 q35 q47 _ (Tropic.Mag.negUnit _ _ _ q83)) _ q145)) :); have q206 := (fun (q204 : Tropic.Good q6 false false q23) =>
     have q205 := (Tropic.Step.prod_left q6 q23 q12 q24 (Tropic.Op.divRow q6 q23 q11) q204 :); (Tropic.Step.cmp_link _ _ _ _ q194 q196 q205 :) :); have q207 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q35 38 q22 45 rfl rfl) _ _
     (Tropic.spot_intro q6 q35 7 q14 45 rfl rfl) _ _ (Tropic.spot_intro q6 q35 39 q23 45 rfl rfl) rfl q206 :); have q208 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q35 39 q23 45 rfl rfl) _ _
     (Tropic.spot_intro q6 q35 3 q12 45 rfl rfl) _ _ (Tropic.spot_intro q6 q35 37 q24 45 rfl rfl) (Tropic.Op.divRow q6 q23 q11) (Tropic.Step.cmp_link _ _ _ _ q194 q196) :); have q209 := (Tropic.Mag.ofUnit _ _ q47 _ q207 :);
     have q210 := (Tropic.Mag.ofUnit _ _ q47 _ q208 :); have q211 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q209 _ q210) _ (@Tropic.Mag.plus q6 q35 q47 _ (@Tropic.Mag.weak q6 q35 q47 q42 q3 _
     (Tropic.spot_intro q6 q35 6 q3 45 rfl rfl) _ _ (@Tropic.spot_intro q6 q35 5 _ 45 rfl rfl) (Classical.byContradiction q57) q48 (Tropic.Mag.twoMark q6 q47)) _ (@Tropic.Mag.plus q6 q35 q47 _ (@Tropic.Mag.weak q6 q35 q47 q42 q16 _
     (Tropic.spot_intro q6 q35 9 q16 45 rfl rfl) q21 _ (Tropic.spot_intro q6 q35 12 q21 45 rfl rfl) (Classical.byContradiction q185) q88 (Tropic.Mag.twoMark q6 q47)) _ (@Tropic.Mag.weak q6 q35 q47 q42 q21 _
     (Tropic.spot_intro q6 q35 12 q21 45 rfl rfl) q24 _ (Tropic.spot_intro q6 q35 37 q24 45 rfl rfl) q194 q196 (Tropic.Mag.twoMark q6 q47)))) :); have q212 := (Tropic.Mag.forceOut _ _ _ _ _ _ q36 _ _
     (Tropic.spot_intro q6 q35 6 q3 45 rfl rfl) q1 q46 _ (Tropic.Mag.plus _ _ _ _ q203 _ q211) (@Tropic.checked q6 q35 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ q212 :) :); have q214 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q6 q35 37 q24 45 rfl rfl) q213 :); have q223 := (fun (q220 : Tropic.Good q6 true true q21) => have q221 := (Tropic.Step.sign_zero _ q21 (Tropic.Op.maxY q6 q18 q20) q220 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q185) q88 q221 :) :); have q225 := (fun (q188 : ¬Tropic.Cmp q6 q42 q21 q26) => have q217 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q6 q35 13 q26 45 rfl rfl) q188 :);
     have q218 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 11)) q216 (Tropic.Pack.spot (Nat.pow 45 13)) q217 :); have q219 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 37))) q214 _ q218 :);
     (Tropic.Lin.finish q6 q35 true q21 true (Tropic.Pack.spot (Nat.pow 45 12)) (Tropic.spot_intro q6 q35 12 q21 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 12)) (Tropic.Pack.spot (Nat.pow 45 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 25))
     (Tropic.Pack.spot (Nat.pow 45 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 36))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 36))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 37))))))) (Tropic.Pack.spot (Nat.pow 45 26))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 37))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 11)) (Tropic.Pack.spot
     (Nat.pow 45 13))))) (Tropic.Lin.plus _ _ _ _ _ q193 _ q219) 0 (@Tropic.checked q6 q35 _ 45 rfl rfl) q223 :) :); have q226 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q35 12 q21 45 rfl rfl) _ _
     (Tropic.spot_intro q6 q35 13 q26 45 rfl rfl) (Classical.byContradiction q225) q196 (Tropic.Mag.twoMark q6 q7) :); have q235 := (fun (q233 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q19 q18)) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q185) q88 (Tropic.Op.maxComp q6 q18 q20 q233) :); have q236 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q235) :); have q237 := (Tropic.Lin.ofGood _ _ _ q26 _ _ _
     (@Tropic.spot_intro q6 q35 24 _ 45 rfl rfl) q236 :); have q243 := (fun (q240 : Tropic.Good q6 true false q26) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q225) q196 (Tropic.Step.sign_zero _ _ q240 q241) :);
     have q245 := (fun (q227 : ¬Tropic.Cmp q6 q42 q26 q17) => have q238 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q35 11 q17 45 rfl rfl) q227 :); have q239 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 24))) q237 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 11))) q238 :); (Tropic.Lin.finish q6 q35 true q26 false (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.spot_intro q6 q35 13 q26 45 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 40)) (Tropic.Pack.spot (Nat.pow 45 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 24)) (Tropic.Pack.spot (Nat.pow 45 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 45 25)) (Tropic.Pack.spot (Nat.pow 45 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 36)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 36))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 37)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 40)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 11)))))
     (Tropic.Lin.plus _ _ _ _ _ q232 _ q239) 0 (@Tropic.checked q6 q35 _ 45 rfl rfl) q243 :) :); have q246 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q225) q196 :); have q247 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q35 13 q26 45 rfl rfl) _ _ (Tropic.spot_intro q6 q35 11 q17 45 rfl rfl) (Classical.byContradiction q245) q246 (Tropic.Mag.twoMark q6 q7) :); have q248 := (Tropic.Mag.plus _ _ _ _ q187 _
     (Tropic.Mag.plus _ _ _ _ q226 _ q247) :); have q249 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q61 _ q91) _ (Tropic.Mag.plus _ _ _ _ q99 _ q248) :); have q252 := (Tropic.Mag.forceOut _ _ _ _ _ _ q250 _ _
     (Tropic.spot_intro q6 q35 1 q11 45 rfl rfl) q38 q10 _ q249 q251 :); (Tropic.Mag.finish _ _ q252 :)
   exact Classical.byContradiction q253)

end Params

namespace Plates
variable (z : Plates true) [Rooted z]

/-- Criterion upstairs: canonical flight preserving double-bar bindings. -/
structure Sky (s p a) : Prop where
  flies : z.Flies s p .canon .canon a
  keeps {U} (u : Sync z U) :
    (z.air.fly₂ s p a).image (z.knot₂ U s p) ≤ z.knot₂ U s p

variable {s p} (hs : z.Live s) (hp : z.Has p)
include hs hp

theorem sky_cleared {a} (h : z.OkLocal a) :
    z.Sky s p (z.vertical p (z.powMat p (z.sepBill s p)) * a) :=
  ⟨z.flies_cleared h s, fun u => u.cleared hs hp h⟩

theorem sky_pow (e : ℕˢ) : z.Sky s p (z.vertical p (z.powMat p e)) :=
  ⟨z.flies_pow .., fun u => by
    rw [z.air_power hs hp]
    exact u.ver₂ hs hp (z.ok_powMat ..)⟩

theorem sky_res {a} (h : z.Sky s p a) {t} (ht : t ≤ s) : z.Sky t p a := by
  refine ⟨z.flies_res hs ht h.flies, fun u => ?_⟩
  rw [← u.res₂ hs hp ht,← Hom.image_comp,
    ← z.breeze.fly₂_res hs hp ht h.flies,Hom.image_comp]
  exact Hom.image_mono _ (h.keeps u)

theorem climb {m n a} (h : z.Flies s p m n a) :
    let e := z.liftBill s p m n; z.Sky s p (z.vertical p (z.powMat p e) * a) := by
  let g := z.gapBill s p n m
  unfold Params.liftBill
  dsimp only
  rw [show ((z.sepBill s p+g:ℕˢ):ℤˢ) = z.sepBill s p + (g:ℤˢ) by (suffices q0 : ∀ {x12 : Stamp}, ∀ (capture : ℕ), ∀ (x14 : StationField), ∀ {x15 : Nat.Primes}, ∀ {x16 : Gauge}, ∀ {x17 : Gauge}, @Eq ℤ (@Nat.cast ℤ _ (@HAdd.hAdd ℕ ℕ ℕ _
                                                                    (@HMul.hMul ℕ ℕ ℕ _ (Nat.cast (nat_lit 2) * Stamp.m x12 capture) (@Nat.ceil ℝ _ _ _ (@HDiv.hDiv ℝ ℝ ℝ _ (@diffLog x14.K _ (Params.sepBill._proof_1
                                                                    ⟨⟨PUnit.unit, x14⟩, x15⟩) x15) (Real.log (Nat.cast x15.val))))) (@Nat.ceil ℝ _ _ _ (@HDiv.hDiv ℝ ℝ ℝ _ (@HMul.hMul ℝ ℝ ℝ _ (@HSub.hSub ℝ ℝ ℝ _ (@HAdd.hAdd ℝ ℝ ℝ _
                                                                    (@HAdd.hAdd ℝ ℝ ℝ _ (Int.cast (Nat.cast (Stamp.m x12 capture)) * Real.log (Nat.cast x15.val) / Nat.cast capture) (@HDiv.hDiv ℝ ℝ ℝ _ (@HMul.hMul ℝ ℝ ℝ _ (@Int.cast ℝ _
                                                                    (@Nat.cast ℤ _ (@HMul.hMul ℕ ℕ ℕ _ (Nat.cast (nat_lit 2) * Stamp.m x12 capture) (@Nat.ceil ℝ _ _ _ (@HDiv.hDiv ℝ ℝ ℝ _ (@diffLog x14.K _ (Params.sepBill._proof_1
                                                                    ⟨⟨PUnit.unit, x14⟩, x15⟩) x15) (Real.log (Nat.cast x15.val))))))) (Real.log (Nat.cast x15.val))) (Nat.cast capture))) (Int.cast x16.shift * Real.log
                                                                    (Nat.cast x15.val) / Nat.cast capture)) (Int.cast x17.shift * Real.log (Nat.cast x15.val) / Nat.cast capture)) (Nat.cast capture)) (Real.log (Nat.cast x15.val))))))
                                                                    (@HAdd.hAdd ℤ ℤ ℤ _ (@Nat.cast ℤ _ (@HMul.hMul ℕ ℕ ℕ _ (Nat.cast (nat_lit 2) * Stamp.m x12 capture) (@Nat.ceil ℝ _ _ _ (@HDiv.hDiv ℝ ℝ ℝ _ (@diffLog x14.K _
                                                                    (Params.sepBill._proof_1 ⟨⟨PUnit.unit, x14⟩, x15⟩) x15) (Real.log (Nat.cast x15.val)))))) (@Nat.cast ℤ _ (@Nat.ceil ℝ _ _ _ (@HDiv.hDiv ℝ ℝ ℝ _ (@HMul.hMul ℝ ℝ ℝ _
                                                                    (@HSub.hSub ℝ ℝ ℝ _ (@HAdd.hAdd ℝ ℝ ℝ _ (@HAdd.hAdd ℝ ℝ ℝ _ (Int.cast (Nat.cast (Stamp.m x12 capture)) * Real.log (Nat.cast x15.val) / Nat.cast capture) (@HDiv.hDiv ℝ ℝ ℝ _
                                                                    (@HMul.hMul ℝ ℝ ℝ _ (@Int.cast ℝ _ (@Nat.cast ℤ _ (@HMul.hMul ℕ ℕ ℕ _ (Nat.cast (nat_lit 2) * Stamp.m x12 capture) (@Nat.ceil ℝ _ _ _ (@HDiv.hDiv ℝ ℝ ℝ _ (@diffLog x14.K _
                                                                    (Params.sepBill._proof_1 ⟨⟨PUnit.unit, x14⟩, x15⟩) x15) (Real.log (Nat.cast x15.val))))))) (Real.log (Nat.cast x15.val))) (Nat.cast capture)))
                                                                    (Int.cast x16.shift * Real.log (Nat.cast x15.val) / Nat.cast capture)) (Int.cast x17.shift * Real.log (Nat.cast x15.val) / Nat.cast capture)) (Nat.cast capture)) (Real.log
                                                                    (Nat.cast x15.val)))))) from (by
                                                                     set_option backward.isDefEq.respectTransparency false in
                                                                     let q6 := z.toParams
                                                                     let q7 := q6.n
                                                                     let q16 := Params.sepBill q6 s p
                                                                     let q17 := q16 + g
                                                                     let q18 := Slot.m s q7
                                                                     let q19 := 2 * q18
                                                                     have q20 := Params.sepBill._proof_2 q6 p
                                                                     let q21 := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fun ρ => ⌈diffLog ρ.1.2.K ρ.2 / Real.log (Nat.cast ρ.2.val)⌉₊)
                                                                       (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
                                                                       (fixed StationField) Transfer.Prog.empty q6.k) p) (fixed ℕ) q20
                                                                     let q33 := fixed ℝ
                                                                     let q34 := Params.toll q6 s p
                                                                     let q35 := Params.fare q6 p (Mode.shift m)
                                                                     let q36 := q34 + q35
                                                                     let q37 := Params.fare q6 p (Mode.shift n)
                                                                     let q38 := q36 - q37
                                                                     let q39 := Params.ratioBill q6 s
                                                                     let q40 : (Hy ℤ) := hnatCast q39
                                                                     let q41 := Params.fare q6 p q40
                                                                     let q42 : (Hy ℤ) := hnatCast q16
                                                                     let q43 := Params.fare q6 p q42
                                                                     let q44 : (Hy ℝ) := hintCast q40
                                                                     let q45 := HPrime.log p
                                                                     let q46 := q44 * q45
                                                                     let q47 : (Hy ℝ) := hnatCast q7
                                                                     have q48 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q46 q47
                                                                     have q54 := @hnatCast._proof_1 ℝ Real.instNatCast (HPrime.nat p)
                                                                     let q67 : (Hy ℝ) := hintCast q42
                                                                     let q68 := q67 * q45
                                                                     have q69 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q68 q47
                                                                     let q81 : (Hy ℝ) := hintCast (Mode.shift m)
                                                                     have q82 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (q81 * q45) q47
                                                                     have q83 := @hintCast._proof_1 ℝ Real.instIntCast (Mode.shift m)
                                                                     let q95 : (Hy ℝ) := hintCast (Mode.shift n)
                                                                     have q96 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (q95 * q45) q47
                                                                     have q97 := @hintCast._proof_1 ℝ Real.instIntCast (Mode.shift n)
                                                                     have q116 := @instAddHy._proof_1 ℤ Int.instAdd q42 (hnatCast g)
                                                                     have q136 := fun (q1 : ShelfModel.Stage) => have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1)
                                                                       (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :); have q134 := (fun (q2 : ShelfModel.Sample → Stamp) (q3 : Rep q1 s q2) => have q132 := (fun (q4 : ShelfModel.Sample → ℕ)
                                                                       (q5 : Rep q1 q7 q4) => have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.m._proof_1 s q7) _ (@Transfer.Prog.models_push q1 _ _ _ _ q7 _ q4
                                                                       (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3) q5) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                       (fixed ℕ) _ q18 _ (fun i => Stamp.m (q2 i) (q4 i)) q22 q23 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 q18) _ q24 :);
                                                                       have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q19 _ (fun i => Nat.cast 2 * Stamp.m (q2 i) (q4 i)) (@Transfer.Prog.models_empty q1) q25 :);
                                                                       have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q39 _ (fun i => Stamp.m (q2 i) (q4 i)) (@Transfer.Prog.models_empty q1) q23 :);
                                                                       have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt q39) _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q40 _
                                                                       (fun i => Nat.cast (Stamp.m (q2 i) (q4 i))) (@Transfer.Prog.models_empty q1) q50 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                       (@hintCast._proof_1 ℝ Real.instIntCast q40) _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q33 _ q44 _ (fun i => Int.cast (Nat.cast (Stamp.m (q2 i)
                                                                       (q4 i)))) (@Transfer.Prog.models_empty q1) q52 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ q4 (@Transfer.Prog.models_empty q1) q5 :);
                                                                       have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q7) _ q63 :); have q130 := (fun (q8 : ShelfModel.Sample → StationField)
                                                                       (q9 : Rep q1 q6.k q8) => have q27 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q6.k _ q8 (@Transfer.Prog.models_empty q1) q9 :);
                                                                       have q128 := (fun (q10 : ShelfModel.Sample → Nat.Primes) (q11 : Rep q1 p q10) => have q28 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                       Nat.Primes) hPrimes _ p _ q10 q27 q11 :); have q29 := (@Transfer.Prog.rep_read q1 ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fun ρ =>
                                                                       ⌈diffLog ρ.1.2.K ρ.2 / Real.log (Nat.cast ρ.2.val)⌉₊) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes
                                                                       (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty q6.k) p) (fixed ℕ) q20 (fun i => ⟨⟨PUnit.unit, q8 i⟩, q10 i⟩) q28 :);
                                                                       have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q21 _ (fun i => ⌈diffLog (q8 i).K (q10 i) / Real.log (Nat.cast (q10 i).val)⌉₊) q26 q29 :);
                                                                       have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat q19 q21) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                       (fixed ℕ) _ q16 _ (fun i => Nat.cast 2 * Stamp.m (q2 i) (q4 i) * ⌈diffLog (q8 i).K (q10 i) / Real.log (Nat.cast (q10 i).val)⌉₊) (@Transfer.Prog.models_empty q1) q31 :);
                                                                       have q55 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q10 (@Transfer.Prog.models_empty q1) q11 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                       (HPrime.nat._proof_1 p) _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q10 i).val)
                                                                       (@Transfer.Prog.models_empty q1) q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q33 _ (HPrime.num p) _ (fun i => Nat.cast (q10 i).val)
                                                                       (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q54 _ q57) :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (HPrime.num p)) _ q58 :);
                                                                       have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q33 _ q45 _ (fun i => Real.log (Nat.cast (q10 i).val)) q53 q59 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                       (@instMulHy._proof_1 ℝ Real.instMul q44 q45) _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q33 _ q46 _ (fun i => Int.cast (Nat.cast (Stamp.m (q2 i)
                                                                       (q4 i))) * Real.log (Nat.cast (q10 i).val)) (@Transfer.Prog.models_empty q1) q61 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q33 _ q47 _ (fun i => Nat.cast
                                                                       (q4 i)) q62 q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q33 _ q41 _ (fun i => Int.cast (Nat.cast (Stamp.m (q2 i) (q4 i))) * Real.log (Nat.cast
                                                                       (q10 i).val) / Nat.cast (q4 i)) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q48 _ q65) :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                       (@hnatCast._proof_1 ℤ instNatCastInt q16) _ q32 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q42 _ (fun i => Nat.cast (Nat.cast 2 * Stamp.m
                                                                       (q2 i) (q4 i) * ⌈diffLog (q8 i).K (q10 i) / Real.log (Nat.cast (q10 i).val)⌉₊)) (@Transfer.Prog.models_empty q1) q70 :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                       (@hintCast._proof_1 ℝ Real.instIntCast q42) _ q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q33 _ q67 _ (fun i => Int.cast (Nat.cast
                                                                       (Nat.cast 2 * Stamp.m (q2 i) (q4 i) * ⌈diffLog (q8 i).K (q10 i) / Real.log (Nat.cast (q10 i).val)⌉₊))) (@Transfer.Prog.models_empty q1) q72 :);
                                                                       have q74 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q33 _ q45 _ (fun i => Real.log (Nat.cast (q10 i).val)) q73 q59 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                       (@instMulHy._proof_1 ℝ Real.instMul q67 q45) _ q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q33 _ q68 _ (fun i => Int.cast (Nat.cast
                                                                       (Nat.cast 2 * Stamp.m (q2 i) (q4 i) * ⌈diffLog (q8 i).K (q10 i) / Real.log (Nat.cast (q10 i).val)⌉₊)) * Real.log (Nat.cast (q10 i).val))
                                                                       (@Transfer.Prog.models_empty q1) q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q33 _ q47 _ (fun i => Nat.cast (q4 i)) q76 q64 :);
                                                                       have q78 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q33 _ q43 _ (fun i => Int.cast (Nat.cast (Nat.cast 2 * Stamp.m (q2 i) (q4 i) * ⌈diffLog (q8 i).K (q10 i) / Real.log
                                                                       (Nat.cast (q10 i).val)⌉₊)) * Real.log (Nat.cast (q10 i).val) / Nat.cast (q4 i)) q66 (Transfer.Prog.rep_read _ _ _ _ _ q69 _ q77) :);
                                                                       have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q41 q43) _ q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q33 _ q34 _
                                                                       (fun i => Int.cast (Nat.cast (Stamp.m (q2 i) (q4 i))) * Real.log (Nat.cast (q10 i).val) / Nat.cast (q4 i) + Int.cast (Nat.cast (Nat.cast 2 * Stamp.m (q2 i)
                                                                       (q4 i) * ⌈diffLog (q8 i).K (q10 i) / Real.log (Nat.cast (q10 i).val)⌉₊)) * Real.log (Nat.cast (q10 i).val) / Nat.cast (q4 i)) (@Transfer.Prog.models_empty q1) q79 :);
                                                                       have q126 := (fun (q12 : ShelfModel.Sample → Gauge) (q13 : Rep q1 m q12) => have q84 := (Transfer.Prog.models_push _ (fun ρ => Gauge) (fixed Gauge) _ m _ q12
                                                                       (@Transfer.Prog.models_empty q1) q13 :); have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (Mode.shift._proof_1 m) _ q84 :); have q86 := (Transfer.Prog.models_push _
                                                                       (fun ρ => ℤ) (fixed ℤ) _ (Mode.shift m) _ (fun i => (q12 i).shift) (@Transfer.Prog.models_empty q1) q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                       ℝ) q33 _ q81 _ (fun i => Int.cast (q12 i).shift) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q83 _ q86) :);
                                                                       have q88 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q33 _ q45 _ (fun i => Real.log (Nat.cast (q10 i).val)) q87 q59 :); have q89 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                       (@instMulHy._proof_1 ℝ Real.instMul q81 q45) _ q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q33 _ (q81 * q45) _ (fun i => Int.cast
                                                                       (q12 i).shift * Real.log (Nat.cast (q10 i).val)) (@Transfer.Prog.models_empty q1) q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q33 _ q47 _ (fun i =>
                                                                       Nat.cast (q4 i)) q90 q64 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q33 _ q35 _ (fun i => Int.cast (q12 i).shift * Real.log (Nat.cast
                                                                       (q10 i).val) / Nat.cast (q4 i)) q80 (Transfer.Prog.rep_read _ _ _ _ _ q82 _ q91) :); have q93 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                       (@instAddHy._proof_1 ℝ Real.instAdd q34 q35) _ q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q33 _ q36 _ (fun i => Int.cast (Nat.cast (Stamp.m (q2 i)
                                                                       (q4 i))) * Real.log (Nat.cast (q10 i).val) / Nat.cast (q4 i) + Int.cast (Nat.cast (Nat.cast 2 * Stamp.m (q2 i) (q4 i) * ⌈diffLog (q8 i).K (q10 i) / Real.log (Nat.cast
                                                                       (q10 i).val)⌉₊)) * Real.log (Nat.cast (q10 i).val) / Nat.cast (q4 i) + Int.cast (q12 i).shift * Real.log (Nat.cast (q10 i).val) / Nat.cast (q4 i))
                                                                       (@Transfer.Prog.models_empty q1) q93 :); have q124 := (fun (q14 : ShelfModel.Sample → Gauge) (q15 : Rep q1 n q14) => have q98 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                       Gauge) (fixed Gauge) _ n _ q14 (@Transfer.Prog.models_empty q1) q15 :); have q99 := (Transfer.Prog.rep_read _ _ _ _ _ (Mode.shift._proof_1 n) _ q98 :);
                                                                       have q100 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (Mode.shift n) _ (fun i => (q14 i).shift) (@Transfer.Prog.models_empty q1) q99 :);
                                                                       have q101 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q33 _ q95 _ (fun i => Int.cast (q14 i).shift) (@Transfer.Prog.models_empty q1)
                                                                       (Transfer.Prog.rep_read _ _ _ _ _ q97 _ q100) :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q33 _ q45 _ (fun i => Real.log (Nat.cast
                                                                       (q10 i).val)) q101 q59 :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q95 q45) _ q102 :);
                                                                       have q104 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q33 _ (q95 * q45) _ (fun i => Int.cast (q14 i).shift * Real.log (Nat.cast (q10 i).val))
                                                                       (@Transfer.Prog.models_empty q1) q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q33 _ q47 _ (fun i => Nat.cast (q4 i)) q104 q64 :);
                                                                       have q106 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q33 _ q37 _ (fun i => Int.cast (q14 i).shift * Real.log (Nat.cast (q10 i).val) / Nat.cast (q4 i)) q94
                                                                       (Transfer.Prog.rep_read _ _ _ _ _ q96 _ q105) :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub q36 q37) _ q106 :);
                                                                       have q108 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q33 _ q38 _ (fun i => Int.cast (Nat.cast (Stamp.m (q2 i) (q4 i))) * Real.log (Nat.cast (q10 i).val) / Nat.cast
                                                                       (q4 i) + Int.cast (Nat.cast (Nat.cast 2 * Stamp.m (q2 i) (q4 i) * ⌈diffLog (q8 i).K (q10 i) / Real.log (Nat.cast (q10 i).val)⌉₊)) * Real.log (Nat.cast
                                                                       (q10 i).val) / Nat.cast (q4 i) + Int.cast (q12 i).shift * Real.log (Nat.cast (q10 i).val) / Nat.cast (q4 i) - Int.cast (q14 i).shift * Real.log (Nat.cast
                                                                       (q10 i).val) / Nat.cast (q4 i)) (@Transfer.Prog.models_empty q1) q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q6.n _ q4 q108 q5 :);
                                                                       have q110 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q10 q109 q11 :); have q111 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                       (Params.step._proof_1 q6 p q38) _ q110 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g _ (fun i => ⌈(Int.cast (Nat.cast (Stamp.m (q2 i)
                                                                       (q4 i))) * Real.log (Nat.cast (q10 i).val) / Nat.cast (q4 i) + Int.cast (Nat.cast (Nat.cast 2 * Stamp.m (q2 i) (q4 i) * ⌈diffLog (q8 i).K (q10 i) / Real.log (Nat.cast
                                                                       (q10 i).val)⌉₊)) * Real.log (Nat.cast (q10 i).val) / Nat.cast (q4 i) + Int.cast (q12 i).shift * Real.log (Nat.cast (q10 i).val) / Nat.cast (q4 i) - Int.cast
                                                                       (q14 i).shift * Real.log (Nat.cast (q10 i).val) / Nat.cast (q4 i)) * Nat.cast (q4 i) / Real.log (Nat.cast (q10 i).val)⌉₊) q32 q111 :);
                                                                       have q113 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q16 g) _ q112 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                       (fixed ℕ) _ q17 _ (fun i => Nat.cast 2 * Stamp.m (q2 i) (q4 i) * ⌈diffLog (q8 i).K (q10 i) / Real.log (Nat.cast (q10 i).val)⌉₊ + ⌈(Int.cast (Nat.cast (Stamp.m (q2 i)
                                                                       (q4 i))) * Real.log (Nat.cast (q10 i).val) / Nat.cast (q4 i) + Int.cast (Nat.cast (Nat.cast 2 * Stamp.m (q2 i) (q4 i) * ⌈diffLog (q8 i).K (q10 i) / Real.log (Nat.cast
                                                                       (q10 i).val)⌉₊)) * Real.log (Nat.cast (q10 i).val) / Nat.cast (q4 i) + Int.cast (q12 i).shift * Real.log (Nat.cast (q10 i).val) / Nat.cast (q4 i) - Int.cast
                                                                       (q14 i).shift * Real.log (Nat.cast (q10 i).val) / Nat.cast (q4 i)) * Nat.cast (q4 i) / Real.log (Nat.cast (q10 i).val)⌉₊) (@Transfer.Prog.models_empty q1) q113 :);
                                                                       have q115 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt q17) _ q114 :); have q117 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                       (@hnatCast._proof_1 ℤ instNatCastInt g) _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ g _ _ (@Transfer.Prog.models_empty q1) q111) :);
                                                                       have q118 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast g) _ (fun i => Nat.cast ⌈(Int.cast (Nat.cast (Stamp.m (q2 i) (q4 i))) * Real.log (Nat.cast
                                                                       (q10 i).val) / Nat.cast (q4 i) + Int.cast (Nat.cast (Nat.cast 2 * Stamp.m (q2 i) (q4 i) * ⌈diffLog (q8 i).K (q10 i) / Real.log (Nat.cast (q10 i).val)⌉₊)) * Real.log
                                                                       (Nat.cast (q10 i).val) / Nat.cast (q4 i) + Int.cast (q12 i).shift * Real.log (Nat.cast (q10 i).val) / Nat.cast (q4 i) - Int.cast (q14 i).shift * Real.log (Nat.cast
                                                                       (q10 i).val) / Nat.cast (q4 i)) * Nat.cast (q4 i) / Real.log (Nat.cast (q10 i).val)⌉₊) q71 q117 :); have q119 := (Transfer.tr_eq _ _ (hnatCast q17) _ _ _ q115
                                                                       (Transfer.Prog.rep_read _ _ _ _ _ q116 _ q118) :); have q122 := (fun (q120 : ShelfModel.Sample) => @q0 (q2 q120) (q4 q120) (q8 q120) (q10 q120) (q12 q120) (q14 q120) :);
                                                                       (Transfer.doneBase q1 _ (Transfer.finish _ _ q119 q122) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gauge) q124 :) :);
                                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gauge) q126 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q128 :) :);
                                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q130 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q132 :) :);
                                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q134 :)
                                                                     exact Transfer.doneClose _ _ q136); clear s p hs hp climb m n a h g; intro s capture capture p m n); simp,
    z.powMat_add,z.vertical_mul,z.mul_assocL]
  apply z.sky_cleared hs hp
  have ok := z.flies_ok (z.flies_to_sub (z.sub_gapBill ..)
    (z.flies_mul (z.flies_twist s p n g) h))
  rwa [sub_self,z.powMat_zero,z.vertical_one,z.one_mulL] at ok

end Plates

open OAI.NumberTheory.RankCircuits.HX.Obj

namespace Sync
variable {z : Plates true} [Rooted z] {U} (u : Sync z U)
variable {s p} (hs : z.Live s) (hp : z.Has p)
include u hs hp

theorem fly_sky {m n a} (hm : z.Valid m) (hn : z.Valid n) (h : z.Flies s p m n a)
    (k : z.Sky s p a) :
    (z.fly s p m n a).image (z.knot U s p m) ≤ z.knot U s p n :=
  (z.breeze.pour_fly hs hp z.zero_seat hm hn k.flies h).drip_le (k.keeps u)

theorem twist_pow {m} {e : ℕˢ} (hm : z.Valid m) (hn : z.Valid (m.twist e)) :
    (z.verY s p m (m.twist e) (z.powMat p e)).image (z.knot U s p m) =
      z.knot U s p (m.twist e) := by
  apply Sub.eq_of_le_of_dim_ge (u.fly_sky hs hp hm hn (z.flies_twist ..) (z.sky_pow hs hp e))
  rw [(z.verY_twist hs hp hm hn).1.dim_image,
    (u.free_knot hs hp _).dim,(u.free_knot hs hp _).dim]

/-- Local covariance on single-bar slot bindings in the various modes. -/
theorem fly {m n a} (hm : z.Valid m) (hn : z.Valid n) (h : z.Flies s p m n a) :
    (z.fly s p m n a).image (z.knot U s p m) ≤ z.knot U s p n := by
  have k := z.climb hs hp h
  have hv := hn.twist (z.seat_liftBill hs hp hm hn)
  let e := z.liftBill s p m n
  rw [← (z.verY_twist hs hp hn hv).1.preimage_image (z.knot U s p n),
    u.twist_pow hs hp hn hv, ← Hom.image_le, ← Hom.image_comp]
  have f := u.fly_sky hs hp hm hv (z.flies_mul (z.flies_twist ..) h) k
  rwa [z.fly_mul hs hp hm hn hv (z.flies_twist ..) h] at f

end Sync

end OAI.NumberTheory.RankCircuits.Square
