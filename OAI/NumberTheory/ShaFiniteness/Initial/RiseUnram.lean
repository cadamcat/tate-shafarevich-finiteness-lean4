-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
import OAI.NumberTheory.RankCircuits.Place.API
import OAI.NumberTheory.ShaFiniteness.Initial.Send
public import OAI.NumberTheory.ShaFiniteness.Initial.Play

/-!
# Only standard primes can ramify
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init.Play
open Filter OAI.NumberTheory.RankCircuits NSA Growth Square HX

set_option synthInstance.maxSize 4096

variable (u : Play)

theorem escape (q : HPrime) : (∃ p : Nat.Primes, ¬ Unram u.d.K p ∧ q = std p) ∨
    ¬ u.z.k.Ram q := by
  by_cases h : u.z.k.Ram q
  · left
    obtain ⟨p,rfl⟩ := Setup.standard_of_mem (cofinite_unram u.d.K) (x := q)
      (by (suffices qqq0 : ∀ (x4 : Nat.Primes), (@Dvd.dvd ℤ _ (Nat.cast x4.val) (@NumberField.discr ((field u.d).K) ((field u.d).field) (NF.Ram._proof_1 ⟨⟨PUnit.unit, x4⟩, field u.d⟩))) → x4 ∈ {x | (fun p => Unram u.d.K p) x}ᶜ from (by
              set_option backward.isDefEq.respectTransparency false in
              have qq12 := Script.numberField u.d
              have qq18 := fun (qq1 : ShelfModel.Stage) => have qq16 := (fun (qq2 : ShelfModel.Sample → Nat.Primes) (qq3 : Rep qq1 q qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ q _ qq2
                (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ ((z u).k) _ (fun i => field u.d) qq4 (@Transfer.tr_std qq1 StationField (field u.d)) :);
                have qq6 := (Transfer.Prog.tr_readProp _ (fun ρ => Nat.cast ρ.1.2.val ∣ NumberField.discr ρ.2.K) _ _ qq5 :); have qq15 := (fun (qq7 : Reidx qq1) (qq8 : ∀ (i : ShelfModel.Sample), Nat.cast (qq2
                (qq7.run i)).val ∣ NumberField.discr (field u.d).K) => have qq10 := (fun (qq9 : ShelfModel.Sample) => qqq0 _ (qq8 qq9) :); have qq11 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ q _ (fun i =>
                qq2 (qq7.run i)) (@Transfer.Prog.models_empty qq7.stage) (Rep.reidx qq3 qq7) :); have qq13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ {x | Unram u.d.K x}ᶜ) _ _ qq11 :); (Transfer.doneBase qq7.stage _
                (Transfer.finish _ _ qq13 qq10) :) :); (Transfer.dischargeProof _ _ _ h _ qq6 qq15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type Nat.Primes) qq16 :)
              exact Transfer.doneClose _ _ qq18); clear q h; intro q h); exact fun k => k h)
    refine ⟨p, fun k => ?_, rfl⟩
    (suffices q0 : (@Dvd.dvd ℤ _ (Nat.cast p.val) (@NumberField.discr ((field u.d).K) ((field u.d).field) (NF.Ram._proof_1 ⟨⟨PUnit.unit, p⟩, field u.d⟩))) → False from (by
        set_option backward.isDefEq.respectTransparency false in
        have q7 := NF.Ram._proof_1 (⟨⟨PUnit.unit, p⟩, field u.d⟩)
        have q11 := fun (q1 : ShelfModel.Stage) => have q2 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ (std p) _ (fun i => p) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Nat.Primes p) :);
          have q3 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ ((z u).k) _ (fun i => field u.d) q2 (@Transfer.tr_std q1 StationField (field u.d)) :); have q4 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          Nat.cast ρ.1.2.val ∣ NumberField.discr ρ.2.K) _ _ q3 :); have q10 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Nat.cast p.val ∣ NumberField.discr (field u.d).K) => have q9 := (Transfer.finish _ _
          (@Transfer.tr_const q5.stage False) (fun (q8 : ShelfModel.Sample) => q0 (q6 q8)) :); (Transfer.doneBase q5.stage _ q9 :) :); (Transfer.dischargeProof _ _ _ h _ q4 q10 :)
        exact Transfer.doneClose _ _ q11); clear h; intro h); exact k h
  · right; exact h

theorem fade (s : Slot) (q : HPrime) (h : ¬ u.z.k.Ram q) :
    u.z.Sub s q .sep .canon := by
  have e : u.z.sepBill s q = 0 := by
    (suffices qqq0 : ∀ (x5 : Nat.Primes), (@Not (@Dvd.dvd ℤ _ (Nat.cast x5.val) (@NumberField.discr ((field u.d).K) ((field u.d).field) (NF.Ram._proof_1 ⟨⟨PUnit.unit, x5⟩, field u.d⟩)))) → ∀ (x7 : Stamp), ∀ (capture : ℕ), @Eq ℕ
       (@HMul.hMul ℕ ℕ ℕ _ (Nat.cast (nat_lit 2) * Stamp.m x7 capture) (@Nat.ceil ℝ _ _ _ (@HDiv.hDiv ℝ ℝ ℝ _ (@diffLog ((field u.d).K) ((field u.d).field) (Params.sepBill._proof_1 ⟨⟨PUnit.unit, field u.d⟩, x5⟩) x5) (Real.log
       (Nat.cast x5.val))))) (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) from (by
        set_option backward.isDefEq.respectTransparency false in
        let qq5 := (z u).toParams
        let qq15 := qq5.n
        let qq16 := Slot.m s qq15
        let qq17 := 2 * qq16
        have qq18 := Params.sepBill._proof_2 qq5 q
        let qq19 := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fun ρ => ⌈diffLog ρ.1.2.K ρ.2 / Real.log (Nat.cast ρ.2.val)⌉₊) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ =>
          Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty qq5.k) q) (fixed ℕ) qq18
        have qq36 := Script.numberField u.d
        have qq41 := fun (qq1 : ShelfModel.Stage) => have qq39 := (fun (qq2 : ShelfModel.Sample → Nat.Primes) (qq3 : Rep qq1 q qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ q _ qq2
          (@Transfer.Prog.models_empty qq1) qq3 :); have qq6 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ qq5.k _ (fun i => field u.d) qq4 (@Transfer.tr_std qq1 StationField (field u.d)) :);
          have qq7 := (Transfer.Prog.tr_readProp _ (fun ρ => Nat.cast ρ.1.2.val ∣ NumberField.discr ρ.2.K) _ _ qq6 :);
          have qq37 : (∀ (qq8 : Reidx qq1), (∀ (i : ShelfModel.Sample), ¬Nat.cast (qq2 (qq8.run i)).val ∣ NumberField.discr (field u.d).K) → Transfer.Need qq8.stage (Transfer.charge (Transfer.charge ShelfModel.Stage.first (std ℕ) u.d.n)
            (std Stamp) s) (Params.sepBill qq5 s q = std 0)) := (fun (qq8 : Reidx qq1) (qq9 : ∀ (i : ShelfModel.Sample), ¬Nat.cast (qq2 (qq8.run i)).val ∣ NumberField.discr (field u.d).K) => let qq10 := (qq8.stage :);
          have qq20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty qq10) (@Transfer.tr_std qq10 ℕ (Nat.cast 2)) :); have qq25 := (Transfer.Prog.rep_read _ _ _ _ _ qq18 _
          (@Transfer.Prog.models_push qq10 _ _ _ _ q _ _ (@Transfer.Prog.models_push qq10 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq10) (@Transfer.tr_std qq10 _ _)) (@Rep.reidx qq1 _ _ q qq2 qq3 qq8)) :); have qq34 := (fun
          (qq11 : ShelfModel.Sample → Stamp) (qq12 : Rep qq10 s qq11) => have qq32 := (fun (qq13 : ShelfModel.Sample → ℕ) (qq14 : Rep qq10 u.d.n qq13) => have qq21 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.m._proof_1 s qq15) _
          (@Transfer.Prog.models_push qq10 _ _ _ _ qq15 _ qq13 (@Transfer.Prog.models_push qq10 (PUnit.{1}) _ _ _ s _ qq11 (@Transfer.Prog.models_empty qq10) qq12) qq14) :); have qq22 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ qq16 _ (fun i => Stamp.m (qq11 i) (qq13 i)) qq20 qq21 :); have qq23 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 qq16) _ qq22 :); have qq24 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ qq17 _ (fun i => Nat.cast 2 * Stamp.m (qq11 i) (qq13 i)) (@Transfer.Prog.models_empty qq10) qq23 :); have qq26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq19 _ (fun i => ⌈diffLog (field u.d).K (qq2
          (qq8.run i)) / Real.log (Nat.cast (qq2 (qq8.run i)).val)⌉₊) qq24 qq25 :); have qq27 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat qq17 qq19) _ qq26 :); have qq28 := (Transfer.tr_eq _ _
          (Params.sepBill qq5 s q) _ _ _ qq27 (@Transfer.tr_std qq10 ℕ 0) :); have qq30 := (fun (qq29 : ShelfModel.Sample) => qqq0 _ (qq9 qq29) (qq11 qq29) (qq13 qq29) :); (Transfer.doneBase qq10 _ (Transfer.finish _ _ qq28 qq30) :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq10 Type ℕ) qq32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq10 Type Stamp) qq34 :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_not
          (NF.Ram qq5.k q) _ qq7) qq37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type Nat.Primes) qq39 :)
        exact Transfer.doneClose _ _ qq41); clear s q h; intro q h s capture)
    rw [Unram.diffLog_eq h]
    simp
  have a := u.z.sub_sep s q
  rwa [e, show ((0 : ℕˢ) : ℤˢ) = 0 by (suffices qqq0 : @Eq ℤ (@Nat.cast ℤ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0)) (@OfNat.ofNat ℤ (nat_lit 0) Zero.toOfNat0) from (by
                                          set_option backward.isDefEq.respectTransparency false in
                                          have qq1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                          have qq2 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) qq1 (@Transfer.tr_std ShelfModel.Stage.first ℕ 0)
                                          have qq3 := Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt 0) _ qq2
                                          have qq4 := Transfer.tr_eq _ _ (hnatCast 0) _ _ _ qq3 (@Transfer.tr_std ShelfModel.Stage.first ℤ 0)
                                          exact Transfer.finish _ _ qq4 (fun (qq5 : ShelfModel.Sample) => qqq0))); simp, Mode.twist_zero] at a

end OAI.NumberTheory.ShaFiniteness.Init.Play
